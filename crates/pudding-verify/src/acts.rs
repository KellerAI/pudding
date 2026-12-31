//! Actions as terms: when policy and frames let an actor act, and what a contract says about one
//! invocation. Both encodings use this.
//!
//! A [`Decision`] is a condition on an action and on the world just before it. Not every part of
//! it can always be expressed: a selector of the acting method is fixed when that method enters,
//! which a proof about an arbitrary instant does not know. [`Reading`] says on which side to err.

use crate::encode::*;
use crate::layout::Class;
use crate::translate::{entity_type, Binding, Env, NoOccurrences, Occurrences, Past, Translator, Val};
use pudding_sema::authority::{Actor, Authority, Cond, Decision, Match, Part, Pin, Place, PlaceKind, Target, Test};
use pudding_sema::core::*;
use pudding_smt::{Quantifier as Q, Term};
use std::collections::HashMap;

/// What a condition that cannot be expressed counts as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reading {
    /// Not met: what is allowed is certainly allowed. For histories.
    Certain,
    /// Met: what is excluded is certainly excluded. For proofs.
    Possible,
}

impl Reading {
    pub(crate) fn flip(self) -> Reading {
        match self {
            Reading::Certain => Reading::Possible,
            Reading::Possible => Reading::Certain,
        }
    }
}

/// One running invocation as an actor.
#[derive(Clone, Debug, Default)]
pub struct Agent {
    /// Undefined or absent for static methods and external actors.
    pub object: Option<Obj>,
    pub args: Vec<Val>,
    /// Its entry world, if known.
    pub entry: Option<World>,
}

/// The surroundings of an action.
#[derive(Clone, Copy)]
pub struct Site<'a> {
    pub givens: &'a HashMap<GivenId, Binding>,
    /// Immediately before the action.
    pub now: World,
    pub reading: Reading,
    /// Treat every condition on the state as one that cannot be expressed.
    pub any_state: bool,
    /// For an introduction: the world with the newcomer and its first facts.
    pub grown: Option<World>,
}

/// Whether the decision lets `agent` act on `args`.
pub fn allowed(tr: &Translator, d: &Decision, agent: &Agent, args: &[Val], site: Site) -> Term {
    match d {
        Decision::Always => Term::tru(),
        Decision::Never => Term::fals(),
        Decision::When(c) => condition(tr, c, agent, args, site, site.reading),
    }
}

fn condition(tr: &Translator, c: &Cond, agent: &Agent, args: &[Val], site: Site, reading: Reading) -> Term {
    match c {
        Cond::All(items) => {
            Term::and(items.iter().map(|c| condition(tr, c, agent, args, site, reading)).collect::<Vec<_>>())
        }
        Cond::Any(items) => {
            Term::or(items.iter().map(|c| condition(tr, c, agent, args, site, reading)).collect::<Vec<_>>())
        }
        Cond::Not(c) => Term::not(condition(tr, c, agent, args, site, reading.flip())),
        Cond::Match(m) => matching(tr, m, agent, args, site, reading),
    }
}

/// Every `only while` of `by`, running as `agent`, that selects this attempt by `doer` holds at `site.now`,
/// each with its id. What cannot be told counts for `site.reading`.
#[allow(clippy::too_many_arguments)]
pub fn in_time(
    tr: &Translator,
    auth: &Authority,
    by: MethodId,
    agent: &Agent,
    doer: Actor,
    verb: Verb,
    target: Target,
    args: &[Val],
    site: Site,
) -> Vec<(String, Term)> {
    let entry = agent.entry.unwrap_or(site.now);
    let mut env = Env::new(site.now, Past::Step(entry), site.givens);
    bind(Some(tr.enc.layout().m.method(by)), agent, &mut env);
    let unclear = Term::bool(matches!(site.reading, Reading::Possible));
    let all = auth.restrictions(by, doer, verb, target).into_iter().map(|(c, d)| {
        let selects = allowed(tr, &d, agent, args, Site { reading: site.reading.flip(), ..site });
        let holds = tr.formula(&c.body.condition, &env).unwrap_or(unclear.clone());
        (c.id.clone(), Term::implies(selects, holds))
    });
    all.collect()
}

/// What a decision about an introduction says of the newcomer alone, whoever acts. Conditions of which
/// `settled` is not certain count as unknown, and so does all that is about the actor.
pub(crate) fn newcomer(tr: &Translator, d: &Decision, x: &Obj, site: Site, settled: &dyn Fn(&Expr) -> bool) -> Term {
    fn about_target(tests: &[Test], settled: &dyn Fn(&Expr) -> bool) -> bool {
        tests.iter().all(|t| match t {
            Test::Is(p, _) | Test::HasType(p, _) => matches!(p, Part::Arg(_)),
            Test::Not(inner) => about_target(inner, settled),
            Test::Holds(e) => settled(e),
            Test::During(_) => false,
        })
    }
    fn go(tr: &Translator, c: &Cond, x: &Obj, site: Site, reading: Reading, settled: &dyn Fn(&Expr) -> bool) -> Term {
        let all = |items: &[Cond]| items.iter().map(|c| go(tr, c, x, site, reading, settled)).collect::<Vec<_>>();
        match c {
            Cond::All(items) => Term::and(all(items)),
            Cond::Any(items) => Term::or(all(items)),
            Cond::Not(c) => Term::not(go(tr, c, x, site, reading.flip(), settled)),
            Cond::Match(m) => {
                let known = m.newborn
                    && m.free.is_empty()
                    && m.bindings.iter().all(|b| matches!(b.1, Part::Arg(_)))
                    && about_target(&m.tests, settled);
                match known {
                    true => matching(tr, m, &Agent::default(), &[Val::Obj(x.clone())], site, reading),
                    false => Term::bool(reading == Reading::Possible),
                }
            }
        }
    }
    match d {
        Decision::Always => Term::tru(),
        Decision::Never => Term::fals(),
        Decision::When(c) => go(tr, c, x, site, site.reading, settled),
    }
}

/// The value changes with the world.
pub(crate) fn reads_state(e: &Expr) -> bool {
    let mut found = e.flags.state;
    e.walk(&mut |e| {
        found |= matches!(
            e.kind,
            ExprKind::Read(..) | ExprKind::Given(..) | ExprKind::Quantified(..) | ExprKind::Collect { .. }
        )
    });
    found
}

fn matching(tr: &Translator, x: &Match, agent: &Agent, args: &[Val], site: Site, reading: Reading) -> Term {
    let m = tr.enc.layout().m;
    let part = |p: Part, ty: Option<&Ty>| -> Val {
        let found = match p {
            Part::Actor => agent.object.clone().map(Val::Obj),
            Part::ActorArg(i) => agent.args.get(i).cloned(),
            Part::Arg(i) => args.get(i).cloned(),
        };
        found.unwrap_or_else(|| Val::Obj(tr.enc.nothing(ty.unwrap_or(&Ty::Bool))))
    };
    let absent = |p: Part| match p {
        Part::Actor => agent.object.is_none(),
        Part::ActorArg(i) => i >= agent.args.len(),
        Part::Arg(i) => i >= args.len(),
    };
    // Where arguments of the acting method's own rules are evaluated.
    let at = if x.at_entry { agent.entry } else { Some(site.now) };
    let mut env = Env::new(at.unwrap_or(site.now), Past::None, site.givens);
    for (v, p) in &x.bindings {
        env.vars.insert(*v, part(*p, Some(&m.var(*v).ty)));
    }
    fn go(
        tr: &Translator,
        x: &Match,
        free: &[VarId],
        env: &Env,
        tests: &dyn Fn(&[Test], &Env, Reading) -> Term,
        reading: Reading,
    ) -> Term {
        let Some((v, rest)) = free.split_first() else { return tests(&x.tests, env, reading) };
        let domain = Domain::Type(tr.enc.layout().m.var(*v).ty.clone());
        tr.enc
            .each(Q::Exists, &domain, env.world, &mut |o| Ok(go(tr, x, rest, &env.with_obj(*v, o), tests, reading)))
            .expect("infallible body")
    }
    let unknown = |r: Reading| Term::bool(r == Reading::Possible);
    let one = |t: &Test, env: &Env, r: Reading| -> Term {
        match t {
            Test::Is(p, e) => {
                if absent(*p) {
                    return Term::fals();
                }
                if (at.is_none() || site.any_state) && reads_state(e) {
                    return unknown(r);
                }
                match (part(*p, None), tr.value(e, env)) {
                    (_, Err(_)) => unknown(r),
                    (Val::Obj(a), Ok(Val::Obj(b))) => tr.enc.same(&a, &b),
                    (Val::Set(a), Ok(Val::Set(b))) => tr.enc.same_set(&a, &b),
                    (Val::Bool(a), Ok(Val::Bool(b))) => Term::iff(a, b),
                    _ => Term::fals(),
                }
            }
            Test::HasType(p, t) => match part(*p, None) {
                Val::Obj(o) if !absent(*p) => tr.enc.in_classes(&o, &tr.enc.layout().classes(*t)),
                _ => Term::fals(),
            },
            Test::Holds(e) => {
                let now = if x.newborn { site.grown } else { Some(site.now) };
                let Some(now) = now.filter(|_| !site.any_state) else { return unknown(r) };
                tr.formula(e, &env.alone(now)).unwrap_or_else(|_| unknown(r))
            }
            // Which invocation surrounds the action is not tracked.
            Test::During(_) => unknown(r),
            Test::Not(_) => unreachable!("handled by the caller"),
        }
    };
    fn all(tests: &[Test], env: &Env, r: Reading, one: &dyn Fn(&Test, &Env, Reading) -> Term) -> Term {
        let each = tests.iter().map(|t| match t {
            Test::Not(inner) => Term::not(all(inner, env, r.flip(), one)),
            t => one(t, env, r),
        });
        Term::and(each.collect::<Vec<_>>())
    }
    // The population at entry is not the present one.
    if at.is_none() && !x.free.is_empty() {
        return unknown(reading);
    }
    let tests = |ts: &[Test], env: &Env, r: Reading| all(ts, env, r, &one);
    go(tr, x, &x.free, &env, &tests, reading)
}

/// The kinds of things that an introduction of `t` can produce.
pub fn born_classes(enc: &dyn Encoding, t: TypeId) -> Vec<Class> {
    let layout = enc.layout();
    layout.classes(t).into_iter().filter(|c| c.ty() == t).collect()
}

/// A frame of one invocation, with its arguments evaluated at entry.
#[derive(Clone, Debug)]
pub struct Bounds {
    pub rows: std::collections::BTreeMap<RelId, Rows>,
    pub born: Vec<(TypeId, Option<Obj>)>,
}

/// Evaluate the pins of places. A pin that cannot be evaluated fits everything under
/// [`Reading::Possible`] and nothing otherwise.
pub fn pinned(
    tr: &Translator,
    places: &[Place],
    method: Option<&Method>,
    agent: &Agent,
    result: Option<&Val>,
    site: Site,
) -> Bounds {
    let m = tr.enc.layout().m;
    let mut env = Env::new(agent.entry.unwrap_or(site.now), Past::None, site.givens);
    bind(method, agent, &mut env);
    let mut out = Bounds { rows: Default::default(), born: vec![] };
    for p in places {
        let types: Vec<Ty> = match p.kind {
            PlaceKind::Relation(r) => m.relation(r).params.clone(),
            PlaceKind::New(t) => vec![Ty::Named(t)],
            PlaceKind::Effect(_) => continue,
        };
        let vague = |ty: &Ty| (site.reading == Reading::Certain).then(|| tr.enc.nothing(ty));
        let row = p.args.iter().zip(&types).map(|(pin, ty)| match pin {
            Pin::Any => None,
            Pin::Receiver => agent.object.clone().or_else(|| Some(tr.enc.nothing(ty))),
            Pin::Result => match result {
                Some(Val::Obj(x)) => Some(x.clone()),
                _ => vague(ty),
            },
            Pin::Is(e) if agent.entry.is_none() && reads_state(e) => vague(ty),
            Pin::Is(e) => tr.object(e, &env).map_or_else(|_| vague(ty), Some),
        });
        let row: Vec<Option<Obj>> = row.collect();
        match p.kind {
            PlaceKind::Relation(r) => out.rows.entry(r).or_default().push(row),
            PlaceKind::New(t) => out.born.push((t, row.into_iter().next().flatten())),
            PlaceKind::Effect(_) => {}
        }
    }
    out
}

/// Give the method's receiver and parameters their values.
pub fn bind(method: Option<&Method>, agent: &Agent, env: &mut Env) {
    let Some(x) = method else { return };
    if let (Receiver::Instance(v), Some(o)) = (x.receiver, &agent.object) {
        env.vars.insert(v, Val::Obj(o.clone()));
    }
    env.vars.extend(x.params.iter().copied().zip(agent.args.iter().cloned()));
}

/// The results of required calls that a formula mentions.
pub fn bindings_in(m: &Model, e: &Expr) -> Vec<VarId> {
    let mut found = vec![];
    e.walk(&mut |e| {
        if let ExprKind::Var(v) = &e.kind {
            if m.var(*v).role == VarRole::Binding && !found.contains(v) {
                found.push(*v);
            }
        }
    });
    found
}

/// Two values of the same type are equal.
pub fn same_value(enc: &dyn Encoding, a: &Val, b: &Val) -> Term {
    match (a, b) {
        (Val::Obj(a), Val::Obj(b)) => enc.same(a, b),
        (Val::Set(a), Val::Set(b)) => enc.same_set(a, b),
        (Val::Bool(a), Val::Bool(b)) => Term::iff(a.clone(), b.clone()),
        _ => Term::fals(),
    }
}

/// Values of the results of required calls.
pub type Answers = HashMap<VarId, Val>;

/// Classes of objects on which a method entry runs.
pub fn receiver_classes(enc: &dyn Encoding, x: &Method) -> Option<(TypeId, Vec<Class>)> {
    let (Receiver::Instance(_), Some(t)) = (x.receiver, x.ty) else { return None };
    Some((t, born_classes(enc, t)))
}

/// One clause of a contract about a successful invocation, as a condition on its entry, exit and
/// result, with the ids it needs.
pub struct Term1 {
    pub ids: Vec<String>,
    pub term: Term,
}

/// What a contract says about one invocation.
pub struct Summary {
    /// Each acceptance on the entry; the invocation refuses only if none holds (D82).
    pub accepts: Vec<Term1>,
    /// Acceptances that also read results of calls, with these. The same goes for them.
    pub late_accepts: Vec<(Term1, Vec<VarId>)>,
    /// Each guard on the entry; the invocation succeeds only if none holds.
    pub guards: Vec<Term1>,
    /// Guards that also read results of calls, with these. The same goes for them.
    pub late: Vec<(Term1, Vec<VarId>)>,
    /// Exit guarantees and result cases.
    pub ensures: Vec<Term1>,
    /// Ids of clauses that could not be expressed. Leaving them out keeps proofs valid.
    pub omitted: Vec<String>,
}

/// [`summary_at`] where nothing is known about deliveries. Promises about them are left out.
#[allow(clippy::too_many_arguments)]
pub fn summary(
    tr: &Translator,
    x: &Method,
    agent: &Agent,
    result: Option<&Val>,
    bound: &Answers,
    entry: World,
    exit: World,
    givens: &HashMap<GivenId, Binding>,
    off: &dyn Fn(&str) -> bool,
) -> Summary {
    summary_at(tr, x, agent, result, bound, entry, exit, givens, off, &NoOccurrences)
}

/// Translate the guards, guarantees and result cases of `x`. `exit` compares with `entry`. Clauses
/// that read the result of a call are left out unless `bound` has a value for it. `delivered` says
/// what the invocation has delivered at its return.
#[allow(clippy::too_many_arguments)]
pub fn summary_at(
    tr: &Translator,
    x: &Method,
    agent: &Agent,
    result: Option<&Val>,
    bound: &Answers,
    entry: World,
    exit: World,
    givens: &HashMap<GivenId, Binding>,
    off: &dyn Fn(&str) -> bool,
    delivered: &dyn Occurrences,
) -> Summary {
    let m = tr.enc.layout().m;
    let mut at_entry = Env::new(entry, Past::None, givens);
    bind(Some(x), agent, &mut at_entry);
    at_entry.vars.extend(bound.iter().map(|(v, x)| (*v, x.clone())));
    let mut at_exit = Env { world: exit, past: Past::Step(entry), occurrences: delivered, ..at_entry.clone() };
    if let (Some(v), Some(value)) = (x.result, result) {
        at_exit.vars.insert(v, value.clone());
    }
    let mut out = Summary {
        accepts: vec![],
        late_accepts: vec![],
        guards: vec![],
        late: vec![],
        ensures: vec![],
        omitted: vec![],
    };
    let usable = |e: &Expr| bindings_in(m, e).iter().all(|v| bound.contains_key(v));
    for (clauses, early, late) in [
        (&x.contract.accepts, &mut out.accepts, &mut out.late_accepts),
        (&x.contract.rejects, &mut out.guards, &mut out.late),
    ] {
        for c in clauses.iter().filter(|c| !off(&c.id)) {
            match usable(&c.body).then(|| tr.formula(&c.body, &at_entry)) {
                Some(Ok(term)) => {
                    let (one, needs) = (Term1 { ids: vec![c.id.clone()], term }, bindings_in(m, &c.body));
                    if needs.is_empty() {
                        early.push(one)
                    } else {
                        late.push((one, needs))
                    }
                }
                _ => out.omitted.push(c.id.clone()),
            }
        }
    }
    // Without its result nothing can be said about the exit.
    if x.result.is_some() && result.is_none() {
        return out;
    }
    for c in x.contract.ensures.iter().filter(|c| !off(&c.id)) {
        match usable(&c.body).then(|| tr.formula(&c.body, &at_exit)) {
            Some(Ok(term)) => out.ensures.push(Term1 { ids: vec![c.id.clone()], term }),
            _ => out.omitted.push(c.id.clone()),
        }
    }
    let cases: Vec<&Clause<ReturnCase>> = x.contract.returns.iter().collect();
    let mut applies = vec![];
    for c in &cases {
        let when = match &c.body.condition {
            None => Some(Term::tru()),
            Some(e) if !usable(e) => None,
            Some(e) => tr.formula(e, &at_entry).ok(),
        };
        if let Some(t) = &when {
            applies.push(t.clone());
        }
        if off(&c.id) {
            continue;
        }
        let domain = Domain::Type(m.var(c.body.element).ty.clone());
        let holds = match (result, usable(&c.body.filter)) {
            (Some(Val::Obj(r)), true) if !c.body.all => {
                tr.formula(&c.body.filter, &at_exit.with_obj(c.body.element, r.clone())).ok()
            }
            (Some(Val::Set(s)), true) if c.body.all => {
                let set = tr
                    .enc
                    .collect(&domain, exit, &mut |o| tr.formula(&c.body.filter, &at_exit.with_obj(c.body.element, o)));
                set.ok().map(|t| tr.enc.same_set(s, &t))
            }
            _ => None,
        };
        match when.zip(holds) {
            Some((when, holds)) => {
                out.ensures.push(Term1 { ids: vec![c.id.clone()], term: Term::implies(when, holds) })
            }
            None => out.omitted.push(c.id.clone()),
        }
    }
    // Some case applies to every success.
    if !cases.is_empty() && applies.len() == cases.len() && !cases.iter().any(|c| off(&c.id)) {
        out.ensures.push(Term1 { ids: cases.iter().map(|c| c.id.clone()).collect(), term: Term::or(applies) });
    }
    out
}

/// What the synchronous tree of an actor may change: its reach, less what nobody in the tree could
/// do whatever the frame says.
pub fn tree_reach(auth: &Authority, a: Actor) -> Vec<Place> {
    let tree = auth.tree(a);
    auth.reach(a).into_iter().filter(|p| tree.iter().any(|q| q.kind == p.kind)).collect()
}

pub fn target_actor(t: Target) -> Option<Actor> {
    match t {
        Target::Method(id) => Some(Actor::Method(id)),
        Target::Unknown(o) => Some(Actor::Unknown(o)),
        _ => None,
    }
}

/// The type of objects on which an unknown method may run.
pub fn unknown_receiver(m: &Model, o: OwnerId) -> Option<TypeId> {
    match m.owner(o).kind {
        OwnerKind::Entity(t) => Some(t),
        _ => None,
    }
}

/// The method has an ordinary or finite result, a set of them, or none; anything else is not
/// analyzed.
pub fn is_plain(m: &Model, ty: &Ty) -> bool {
    match ty {
        Ty::Named(_) => true,
        Ty::Set(inner) => is_plain(m, inner) && !matches!(**inner, Ty::Set(_)),
        _ => false,
    }
}

/// The formula speaks of an ordinary type through its variables' types.
pub fn ordinary(m: &Model, ty: &Ty) -> Option<TypeId> {
    entity_type(m, ty).filter(|t| m.entity(*t).is_some_and(|e| !e.is_finite))
}
