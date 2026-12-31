//! An explicit-state reference interpreter for Pudding, for very small scopes.
//!
//! It enumerates concrete worlds and every step the semantics (`docs/semantics.md`, part A and B4)
//! allows between them, and reads goals off the result. It exists to check the verifier, so it is
//! written from the semantics alone and prefers directness to speed. All answers are relative to
//! [`Bounds`]: a counterexample or witness is definite, the absence of one is not.
//!
//! - [`check`] explores histories and tests all goals and the feasibility of all methods.
//! - [`audit`] tests snapshot goals on every completion of an observation file.
//! - [`steps`] lists the committed steps from the admitted starts.
//!
//! # Interpretations
//!
//! Where the documents leave room, this crate reads them as follows.
//!
//! 1. *Unknown descendants* get objects of their own only below abstract types. Those of a
//!    concrete type obey its whole contract, so its direct instances stand for them. An abstract
//!    attribute that they realize is free storage (`layout.rs`, `Layout::new`). Where such a
//!    descendant lies somewhere else than beside its parent, the model has a type for it (D94). At
//!    most one object of all these types is there at a time, however large the scope is.
//! 2. *Formulas without a value* are three-valued: `false and ?` is false (`eval.rs`). A guarantee
//!    without a value excludes nothing, and a goal that fails beside one is undefined rather than
//!    refuted (`exec.rs`, `Engine::successes`).
//! 3. *At the start* `new`, `enters`, `leaves` are false. A goal that needs `old` is not tested
//!    there (`eval.rs`, `explore.rs`).
//! 4. *Outer calls* of declared methods need a caller: external actors must be admitted. Unknown
//!    methods act by themselves (`explore.rs`, `Search::operations`). One operation from outside may
//!    be a sequence of invocations and direct actions, each allowed in the world in which it begins
//!    (`exec.rs`, `Engine::enumerate`). A step variable stands for one such invocation, from its own
//!    entry to its own exit, not for the whole operation (`behavior.rs`, `Part`).
//! 5. *Nested successes* count for method goals whatever the enclosing calls do later (D51), and
//!    for `A invokes B` if none of them refuses. Attempts count always. The caller may be at any point of its work, also where no committed
//!    world ever is (`exec.rs`, `Engine::survives`).
//! 6. *An attempt* changes nothing, so `before e` and `after e` show the same world (`eval.rs`).
//! 7. *A backup* starts in the very world in which the primary refused (`exec.rs`,
//!    `Engine::required`).
//! 8. *A guard on a binding* reads the entry world, also for a newcomer that was not live then
//!    (`exec.rs`, `Engine::guarded`).
//! 9. *`new(result)`* allows one introduction, by the method or below it. A path that ends in
//!    refusal may have none (`exec.rs`, `Engine::direct`, `Engine::refusal`).
//! 10. *Outcomes.* A method that owes no success may refuse wherever no required call is outstanding that
//!     a guard waits for or that could force a refusal; a call that can never be made is not waited for.
//!     Guards are read together, at the entry and after each answer. A refusal that is forced after a
//!     success is owed leaves no outcome (`exec.rs`, `Engine::owes`, `Engine::may_decline`).
//! 11. *Order.* For safety every order of independent obligations is tried. For feasibility the
//!     method chooses the order and its optional work; callees choose their outcomes. A method that
//!     owes no success still has to be able to handle what each plain required call answers, if it can
//!     make the call (`feasible.rs`).
//! 12. *A stuck input* has no continuation although the scope offers a newcomer of each type that
//!     may be introduced (`feasible.rs`, `Continuation`).
//! 13. *Fixed identities* in `reachable` and its like keep the stable facts that mention only
//!     them; the rest of the other history is free (`behavior.rs`).
//! 14. *Nesting.* `depth` counts optional calls below the outer one, or below the outside caller who
//!     combines several. Required calls are always
//!     made (`exec.rs`, `Engine::run`).
//! 15. *Observations* under complete coverage settle the rows of unobserved objects too, and
//!     partial populations have room for one more object at least (`observe.rs`, [`audit`]).

mod act;
mod behavior;
mod eval;
mod exec;
mod explore;
mod feasible;
mod layout;
mod observe;
mod report;

use act::{Invocation, Policies};
use behavior::Place;
use eval::{At, System};
use exec::{Engine, GoalKind};
use explore::{Constraints, Search, Watch};
use feasible::Continuation;
use layout::Layout;
use observe::{Facts, Observation};
use pudding_sema::authority::{Actor, Authority, Options};
use pudding_sema::core::*;
use pudding_util::Json;
use report::Printer;
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Debug)]
pub struct Config {
    /// Objects per exact type.
    pub scope: usize,
    /// Other numbers for some types, by path.
    pub scopes: Vec<(String, usize)>,
    /// Greatest population per type at the start; the rest of the scope is for newcomers.
    pub start_scope: Option<usize>,
    /// Length of histories.
    pub steps: usize,
    /// Optional child calls per invocation (K).
    pub children: usize,
    /// Nesting of optional child calls (D).
    pub depth: usize,
    /// Points visited inside operations before giving up.
    pub work: u64,
    /// Committed worlds kept.
    pub worlds: usize,
    pub feasibility: bool,
    /// Clauses, claims, policies, inventories and seals to leave out, by id.
    pub without: Vec<String>,
    pub no_assumptions: bool,
    pub open_inventories: bool,
    /// Observations about the first world.
    pub start: Option<Json>,
    /// Relations for which to look for a boundary where they hold.
    pub reach: Vec<String>,
}

impl Default for Config {
    fn default() -> Config {
        Config {
            scope: 2,
            scopes: vec![],
            start_scope: None,
            steps: 2,
            children: 2,
            depth: 2,
            work: 20_000_000,
            worlds: 20_000,
            feasibility: true,
            without: vec![],
            no_assumptions: false,
            open_inventories: false,
            start: None,
            reach: vec![],
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Bounds {
    /// Objects per exact type. Unknown descendants of an abstract type are listed as `T?`.
    pub scope: Vec<(String, usize)>,
    pub steps: usize,
    pub children: usize,
    pub depth: usize,
    /// Everything within these bounds was enumerated.
    pub complete: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct History {
    pub start: Vec<String>,
    pub steps: Vec<StepRecord>,
    /// Values of the claim's variables, in the names of the last world.
    pub values: Vec<(String, String)>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct StepRecord {
    pub action: String,
    pub refused: bool,
    pub result: Option<String>,
    /// Direct actions and calls in order, indented by depth.
    pub events: Vec<String>,
    /// Facts of the committed world after the step.
    pub world: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum RefResult {
    /// No failure within the bounds.
    Holds,
    Counterexample(History),
    /// A `reachable` or `for some` goal, met by this history.
    Witness(History),
    /// A `reachable` or `for some` goal that nothing within the bounds meets.
    NoWitness,
    /// No failure, but somewhere the goal has no value.
    Undefined(String),
    /// Nothing to test: there is no admitted start.
    NoStart,
}

#[derive(Clone, Debug, PartialEq)]
pub struct RefClaim {
    pub id: String,
    pub result: RefResult,
}

#[derive(Clone, Debug, PartialEq)]
pub struct MethodReport {
    pub method: String,
    /// Some explored world and input allow a success that can be committed.
    pub succeeds: bool,
    /// A reachable world and input without a legal continuation.
    pub stuck: Option<History>,
    /// Some input has no continuation in this scope, but more objects might give one.
    pub scope_too_small: bool,
    /// The work bound left some input undecided.
    pub undecided: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct RefOutcome {
    pub claims: Vec<RefClaim>,
    /// Requested relations with a history to a boundary where each holds.
    pub reach: Vec<(String, Option<History>)>,
    pub feasibility: Vec<MethodReport>,
    pub starts: usize,
    /// All reachable committed worlds, up to renaming, as lists of facts.
    pub worlds: Vec<Vec<String>>,
    /// Clauses that decide what an operation does but had no value somewhere, with the reason.
    pub undefined: Vec<(String, String)>,
    pub bounds: Bounds,
}

impl RefOutcome {
    pub fn claim(&self, id: &str) -> Option<&RefResult> {
        self.claims.iter().find(|c| c.id == id).map(|c| &c.result)
    }
    pub fn method(&self, path: &str) -> Option<&MethodReport> {
        self.feasibility.iter().find(|m| m.method == path)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum AuditResult {
    True,
    /// False in every completion. Holds one.
    False(Vec<String>),
    /// Holds a completion where it is true and one where it is false.
    Mixed(Vec<String>, Vec<String>),
    /// About a start, a step or a history.
    NotApplicable,
    Undefined(String),
}

#[derive(Clone, Debug, PartialEq)]
pub struct AuditOutcome {
    pub claims: Vec<(String, AuditResult)>,
    /// Completions that meet the guarantees. With none, the observations contradict them.
    pub completions: usize,
    pub bounds: Bounds,
}

/// The model without some of its clauses.
fn reduced(m: &Model, c: &Config) -> Model {
    let mut m = m.clone();
    let without = |id: &str| c.without.iter().any(|w| w == id);
    let trusted = |a: &Option<String>| c.no_assumptions && a.is_some();
    m.claims.retain(|x| {
        !(without(&x.id) || without(&x.declaration)) && !(x.kind == ClaimKind::Ensures && trusted(&x.assumption))
    });
    for x in &mut m.methods {
        let k = &mut x.contract;
        k.accepts.retain(|c| !without(&c.id));
        k.rejects.retain(|c| !without(&c.id));
        k.ensures.retain(|c| !without(&c.id) && !trusted(&c.assumption));
        k.requires.retain(|c| !without(&c.id));
        k.frames.retain(|c| !without(&c.id));
        k.bounds.retain(|c| !without(&c.id));
        k.restrictions.retain(|c| !without(&c.id));
    }
    if c.open_inventories {
        // Seals no longer close families. Selections still do, and Core does not say which of
        // them did, so ask the authority engine.
        let a = Authority::with(&m, Options { open_inventories: true, ..Options::default() });
        let open: Vec<bool> = m.types.iter().map(|t| a.has_unknown_descendants(t.id)).collect();
        for (t, open) in m.types.iter_mut().zip(open) {
            if let TypeKind::Entity(e) = &mut t.kind {
                e.unknown_descendants |= open;
            }
        }
    }
    m
}

fn bounds(l: &Layout, c: &Config, complete: bool) -> Bounds {
    let name = |g: &layout::Group| format!("{}{}", l.m.ty(g.ty).path, if g.unknown { "?" } else { "" });
    Bounds {
        scope: l.groups.iter().map(|g| (name(g), g.capacity)).collect(),
        steps: c.steps,
        children: c.children,
        depth: c.depth,
        complete,
    }
}

fn capacity(m: &Model, c: &Config, t: TypeId) -> usize {
    c.scopes.iter().find(|s| s.0 == m.ty(t).path).map_or(c.scope, |s| s.1)
}

/// The formula asks for the existence of a history or occurrence.
fn seeks(m: &Model, e: &Expr, positive: bool) -> bool {
    let some = |q: &Quantifier| *q == Quantifier::Some;
    match &e.kind {
        ExprKind::Temporal(Temporal::Reachable, _) => positive,
        ExprKind::Temporal(..) => !positive,
        ExprKind::ForStep { quantifier, .. } | ExprKind::ForEvent { quantifier, .. } => some(quantifier) == positive,
        ExprKind::Invokes(..) => !positive,
        ExprKind::Not(x) => seeks(m, x, !positive),
        ExprKind::And(x) | ExprKind::Or(x) => x.iter().any(|x| seeks(m, x, positive)),
        ExprKind::Implies(p, q) => seeks(m, p, !positive) || seeks(m, q, positive),
        ExprKind::Quantified(_, _, x) | ExprKind::ForMethod { body: x, .. } => seeks(m, x, positive),
        ExprKind::Read(r, _) if m.relation(*r).behavioral => match &m.relation(*r).definition {
            Definition::Derived(cases) => cases.iter().any(|c| seeks(m, &c.body, positive)),
            Definition::Abstract => {
                m.types.iter().map(|t| m.realization(*r, t.id)).any(|x| match &m.relation(x).definition {
                    Definition::Derived(cases) => cases.iter().any(|c| seeks(m, &c.body, positive)),
                    _ => false,
                })
            }
            Definition::Primitive(_) => false,
        },
        _ => false,
    }
}

/// Set up a search with its admitted starts and hand it on.
fn with_search<T>(model: &Model, c: &Config, then: impl FnOnce(&mut Search, &Setup) -> T) -> Result<T, String> {
    let m = reduced(model, c);
    let observed = c.start.as_ref().map(|j| Observation::parse(&m, j)).transpose()?;
    let l = Layout::new(&m, |t, unknown| {
        let named = observed.as_ref().filter(|_| !unknown).map_or(0, |o| o.population(t).0);
        capacity(&m, c, t).max(named)
    })?;
    let facts = match &observed {
        Some(o) => o.facts(&l)?,
        None => Facts {
            populations: l.groups.iter().map(|g| (0, g.capacity)).collect(),
            known: 0,
            values: 0,
            names: HashMap::new(),
        },
    };
    let mut facts = facts;
    for p in &mut facts.populations {
        p.1 = p.1.min(c.start_scope.unwrap_or(usize::MAX)).max(p.0);
    }
    let wanted = c
        .reach
        .iter()
        .map(|r| m.relations.iter().find(|x| x.path == *r).ok_or(format!("unknown attribute or state `{r}`")));
    let wanted = wanted.collect::<Result<Vec<_>, _>>()?;

    // Goals about every attempt are tested on the spot; other formulas about occurrences need
    // them recorded.
    let mut goals: Vec<GoalKind> = vec![];
    let ids: BTreeSet<&str> = m.methods.iter().flat_map(|x| &x.contract.requires).map(|g| g.id.as_str()).collect();
    goals.extend(ids.iter().map(|id| GoalKind::Method(id.to_string())));
    let mut watch = Watch::default();
    for (i, k) in m.claims.iter().enumerate() {
        let direct = match (&k.scope, &k.formula.kind) {
            (ClaimScope::Effect(_), _) => !k.formula.flags.behavioral,
            (_, ExprKind::ForEvent { quantifier: Quantifier::All, body, .. }) => {
                k.binders.is_empty() && !body.flags.search && !body.flags.two_state
            }
            _ => false,
        };
        if direct && k.kind == ClaimKind::Requires {
            goals.push(GoalKind::Attempt(i));
        } else {
            watch.add(&m, &k.formula);
        }
    }
    for x in &m.methods {
        x.contract.ensures.iter().for_each(|c| watch.add(&m, &c.body));
        x.contract.requires.iter().for_each(|c| watch.add(&m, &c.body));
    }
    wanted.iter().for_each(|r| watch.relation(&m, r.id));

    let mut promises = Watch::default();
    m.methods.iter().flat_map(|x| &x.contract.ensures).for_each(|c| promises.add(&m, &c.body));
    let mask = |of: &[pudding_sema::core::EffectId]| {
        let all = l.payloads.iter().enumerate();
        all.filter(|(_, p)| of.contains(&p.0)).fold(0, |s, (i, _)| s | 1u128 << i)
    };
    let (watched, promised) = (mask(&watch.generated), mask(&promises.generated));
    let mut local = vec![];
    for (i, p) in l.payloads.iter().enumerate() {
        let on = |a: u8| watch.local.iter().any(|(e, t)| *e == p.0 && l.members[t.index()] >> a & 1 == 1);
        local.extend((0..l.slots as u8).filter(|a| on(*a)).map(|a| (i, a)));
    }
    if l.payloads.len() + local.len() > 128 {
        return Err("the scope needs too many kinds of deliveries".into());
    }
    let s = System { m: &m, l, watched, promised, local };
    let options = Options {
        open_inventories: c.open_inventories,
        without: c.without.iter().cloned().collect(),
        ..Options::default()
    };
    let p = Policies::new(Authority::with(&m, options));
    let mut e = Engine::new(&s, &p, exec::Bounds { children: c.children, depth: c.depth, work: c.work });
    e.goals = goals;
    e.watch_attempts = watch.attempts;
    e.watch_calls = watch.calls;
    let mut search = Search::new(e, c.worlds);
    search.e.watch_parts = watch.steps.clone();
    search.watch_steps = watch.steps;
    search.starts(&facts);
    Ok(then(&mut search, &Setup { names: facts.names, reach: wanted.iter().map(|r| r.id).collect() }))
}

struct Setup {
    names: HashMap<layout::Atom, String>,
    reach: Vec<RelId>,
}

/// Every step that can be committed from an admitted start, with its record. Each combination of
/// actor, inputs, outcome, result, exit world and observed occurrence is listed once.
pub fn steps(model: &Model, c: &Config) -> Result<Vec<StepRecord>, String> {
    with_search(model, c, |search, setup| {
        let taken = search.all_steps();
        let printer = Printer { s: search.e.s, x: &search.x, names: &setup.names, goals: &search.e.goals };
        taken.iter().map(|t| printer.step(t)).collect()
    })
}

/// Explore histories from every admitted start and test everything the model claims.
pub fn check(model: &Model, c: &Config) -> Result<RefOutcome, String> {
    with_search(model, c, |search, setup| report(search, setup, c))
}

fn report(search: &mut Search, setup: &Setup, c: &Config) -> RefOutcome {
    let s = search.e.s;
    let m = s.m;
    let starts = search.x.nodes.len();
    search.explore(c.steps);
    search.behavior();

    let printer = Printer { s, x: &search.x, names: &setup.names, goals: &search.e.goals };
    let mut claims = vec![];
    for (i, k) in m.claims.iter().enumerate().filter(|(_, k)| k.kind == ClaimKind::Requires) {
        let goal = search.e.goals.iter().position(|g| matches!(g, GoalKind::Attempt(a) if *a == i));
        let found = goal.map_or_else(|| &search.claims[&i], |g| &search.goals[g]);
        let sought = goal.is_none() && k.timing == Timing::Behavior && seeks(m, &k.formula, true);
        claims.push(RefClaim { id: k.id.clone(), result: verdict(&printer, s, found, sought, starts) });
    }
    for (g, found) in search.e.goals.iter().zip(&search.goals) {
        if let GoalKind::Method(id) = g {
            claims.push(RefClaim { id: id.clone(), result: verdict(&printer, s, found, false, starts) });
        }
    }
    claims.sort_by(|a, b| a.id.cmp(&b.id));
    let reach = setup.reach.iter().map(|r| {
        let r = m.relation(*r);
        let found = search.reach(r).map(|(place, args)| {
            let named = args.iter().enumerate().map(|(i, v)| (format!("{i}"), *v)).collect::<Vec<_>>();
            printer.history(place, &named)
        });
        (r.path.clone(), found)
    });
    let reach = reach.collect();
    let worlds = search.x.nodes.iter().map(|n| printer.world(&n.world, None)).collect();
    let explored_all = search.complete;

    let feasibility = if c.feasibility { feasibility(search, c) } else { vec![] };
    let undefined = search.e.undefined.iter().map(|(id, u)| (id.clone(), s.undef_text(*u))).collect();
    RefOutcome { claims, reach, feasibility, starts, worlds, undefined, bounds: bounds(&s.l, c, explored_all) }
}

fn verdict(p: &Printer, s: &System, f: &explore::Finding, sought: bool, starts: usize) -> RefResult {
    match (&f.failed, &f.undefined, f.witness) {
        _ if starts == 0 => RefResult::NoStart,
        (Some(_), ..) if sought => RefResult::NoWitness,
        (Some((place, env)), ..) => {
            let named: Vec<_> = env.0.iter().map(|(v, x)| (s.m.var(*v).name.clone(), *x)).collect();
            RefResult::Counterexample(p.history(*place, &named))
        }
        (None, Some((_, u)), _) => RefResult::Undefined(s.undef_text(*u)),
        (None, None, Some(place)) if sought => RefResult::Witness(p.history(place, &[])),
        _ => RefResult::Holds,
    }
}

fn feasibility(search: &mut Search, c: &Config) -> Vec<MethodReport> {
    let (s, p) = (search.e.s, search.e.p);
    let m = s.m;
    let worlds: Vec<_> = search.x.nodes.iter().map(|n| n.world).collect();
    // The search for goals may have used up the work bound.
    search.e.work = 0;
    let mut out: Vec<MethodReport> = vec![];
    let mut stuck: Vec<Option<(usize, Invocation)>> = vec![];
    let runnable = p.a.actors().into_iter().filter_map(|a| if let Actor::Method(id) = a { Some(id) } else { None });
    for id in runnable {
        let x = m.method(id);
        if m.is_of_undeclared(x) {
            continue;
        }
        let mut r = MethodReport {
            method: x.path.clone(),
            succeeds: search.succeeded.contains(&id),
            stuck: None,
            scope_too_small: false,
            undecided: false,
        };
        let mut first = None;
        for (n, w) in worlds.iter().enumerate() {
            let all = search.e.invocations(w);
            for i in all.iter().filter(|i| i.actor == Actor::Method(id)) {
                let constraints = &mut search.constraints;
                match search.e.continuation(i, *w, c.depth, &mut |a, b, d| constraints.step(a, b, d)) {
                    Continuation::Exists => {}
                    Continuation::None => first = first.or(Some((n, i.clone()))),
                    Continuation::ScopeTooSmall => r.scope_too_small = true,
                    Continuation::GaveUp => r.undecided = true,
                }
                if !r.succeeds && !search.e.exhausted() {
                    search.e.record = false;
                    let limits = search.e.no_limits();
                    let run = search.e.run(i, *w, limits, c.depth);
                    search.e.record = true;
                    r.succeeds =
                        run.outcomes.iter().any(|o| !o.refused && search.constraints.step(*w, o.world, o.delivered));
                }
            }
        }
        stuck.push(first);
        out.push(r);
    }
    let names = HashMap::new();
    let printer = Printer { s, x: &search.x, names: &names, goals: &search.e.goals };
    for (r, first) in out.iter_mut().zip(stuck) {
        r.stuck = first.map(|(n, i)| {
            let named: Vec<_> = act::own_env(m, &i).0.iter().map(|(v, x)| (m.var(*v).name.clone(), *x)).collect();
            printer.history(Place::Node(n), &named)
        });
    }
    out
}

/// Test snapshot goals on every completion of a world file.
pub fn audit(model: &Model, world: &Json, c: &Config) -> Result<AuditOutcome, String> {
    let m = reduced(model, c);
    let o = Observation::parse(&m, world)?;
    let l = Layout::new(&m, |t, unknown| match (unknown, o.population(t)) {
        (false, (named, true)) => named,
        // Room for at least one object that nobody has observed.
        (false, (named, false)) => capacity(&m, c, t).max(named + 1),
        (true, _) => capacity(&m, c, t),
    })?;
    let facts = o.facts(&l)?;
    let s = System { m: &m, l, watched: 0, promised: 0, local: vec![] };
    let mut constraints = Constraints::new(&s);
    let goals: Vec<_> = m.claims.iter().filter(|k| k.kind == ClaimKind::Requires).collect();
    let mut seen: Vec<(Option<layout::World>, Option<layout::World>, Option<eval::Undef>)> =
        vec![(None, None, None); goals.len()];
    let (mut completions, mut tried) = (0, 0u64);
    let complete = explore::worlds(&s.l, &facts, |w| {
        tried += 1;
        if constraints.snapshot(w) {
            completions += 1;
            for (k, seen) in
                goals.iter().zip(&mut seen).filter(|(k, _)| matches!(k.timing, Timing::Stable | Timing::World))
            {
                match s.claim(k, &At::world(w)) {
                    Ok(None) => seen.0 = seen.0.or(Some(w)),
                    Ok(Some(_)) => seen.1 = seen.1.or(Some(w)),
                    Err(u) => seen.2 = seen.2.or(Some(u)),
                }
            }
        }
        tried < c.work
    });
    let x = behavior::Explored::default();
    let printer = Printer { s: &s, x: &x, names: &facts.names, goals: &[] };
    let show = |w: &layout::World| printer.world(w, None);
    let result = |k: &Claim, seen: &(Option<layout::World>, Option<layout::World>, Option<eval::Undef>)| match seen {
        _ if !matches!(k.timing, Timing::Stable | Timing::World) => AuditResult::NotApplicable,
        (Some(t), Some(f), _) => AuditResult::Mixed(show(t), show(f)),
        (_, _, Some(u)) => AuditResult::Undefined(s.undef_text(*u)),
        (None, Some(f), None) => AuditResult::False(show(f)),
        _ => AuditResult::True,
    };
    let claims = goals.iter().zip(&seen).map(|(k, seen)| (k.id.clone(), result(k, seen))).collect();
    Ok(AuditOutcome { claims, completions, bounds: bounds(&s.l, c, complete) })
}

/// A world, reachable or not, that meets the guarantees about single worlds and in which a claim
/// holds for all its receivers, or an attribute or state for some arguments. The world must have
/// some receiver to speak of.
pub fn witness_snapshot(model: &Model, path: &str, c: &Config) -> Result<Option<Vec<String>>, String> {
    let m = reduced(model, c);
    let l = Layout::new(&m, |t, _| capacity(&m, c, t))?;
    let claim = m.claims_named(path).next();
    let relation = m.relations.iter().find(|r| r.path == path);
    if claim.is_none() && relation.is_none() {
        return Err(format!("unknown claim, attribute or state `{path}`"));
    }
    let facts = Facts {
        populations: l.groups.iter().map(|g| (0, g.capacity)).collect(),
        known: 0,
        values: 0,
        names: HashMap::new(),
    };
    let s = System { m: &m, l, watched: 0, promised: 0, local: vec![] };
    let mut constraints = Constraints::new(&s);
    let mut found = None;
    explore::worlds(&s.l, &facts, |w| {
        let at = At::world(w);
        let holds = |k: &Claim| !s.instances(&k.binders, &k.covers, &w).is_empty() && s.claim(k, &at) == Ok(None);
        let related = |r: &Relation| s.instances_of(r, &w).iter().any(|a| s.read(r.id, a, &at) == Ok(true));
        if constraints.snapshot(w) && claim.map_or_else(|| related(relation.expect("one of them")), holds) {
            found = Some(w);
        }
        found.is_none()
    });
    let x = behavior::Explored::default();
    Ok(found.map(|w| Printer { s: &s, x: &x, names: &facts.names, goals: &[] }.world(&w, None)))
}
