//! Everything one operation can do.
//!
//! [`Engine::run`] enumerates the outcomes of one invocation from one world: every order of direct
//! writes, introductions, attempts and child calls that the contract, the policies and all
//! enclosing limits allow. Outcomes that no formula can tell apart are kept once.
//!
//! # Occurrences
//!
//! Formulas about attempts and nested calls speak of one occurrence at a time. A run therefore
//! remembers at most one of them, a [`Fact`], and is enumerated both with and without it. Every
//! occurrence of every legal run is remembered in some branch, and sets of them never multiply.
//! Facts already seen in a committed step are not collected again.

use crate::act::*;
use crate::eval::*;
use crate::layout::*;
use pudding_sema::authority::Actor;
use pudding_sema::core::*;
use std::collections::{HashMap, VecDeque};
use std::rc::Rc;

/// Something remembered about a run.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Fact {
    /// A goal of a method or an attempt failed, or had no value.
    Goal {
        goal: usize,
        undefined: Option<Undef>,
    },
    /// An attempt, for formulas that need the attempts themselves.
    Attempt {
        payload: usize,
        world: World,
    },
    Success {
        invocation: Invocation,
        entry: World,
        children: Vec<Invocation>,
    },
    /// A success of an invocation that the outside caller made among others in one operation.
    Part {
        invocation: Invocation,
        entry: World,
        exit: World,
        delivered: u128,
    },
}

/// What happened, latest first.
pub type Trace = Option<Rc<Link>>;
#[derive(Debug)]
pub struct Link {
    pub before: Trace,
    pub item: Event,
}
#[derive(Clone, Debug)]
pub enum Event {
    Write {
        cell: usize,
        value: bool,
    },
    Create {
        slot: Atom,
        world: World,
    },
    /// With the goal that fails at this very attempt, if that is what the run remembers.
    Attempt {
        payload: usize,
        broken: Option<(usize, Env)>,
    },
    Call {
        invocation: Invocation,
        refused: bool,
        result: Option<Val>,
        inside: Trace,
    },
    /// A goal of the method failed at this exit, with the values of its variables.
    Broken {
        goal: usize,
        env: Env,
    },
}

pub fn then(before: &Trace, item: Event) -> Trace {
    Some(Rc::new(Link { before: before.clone(), item }))
}

#[derive(Clone, Debug)]
pub struct Outcome {
    pub refused: bool,
    /// The entry world after a refusal.
    pub world: World,
    pub result: Option<Val>,
    pub delivered: u128,
    pub fact: Option<u32>,
    pub trace: Trace,
}

pub struct Run {
    pub outcomes: Vec<Outcome>,
    /// Groups whose growth failed only because the scope has no more objects.
    pub hit_scope: u64,
}

/// What the enclosing invocations leave room for.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Limits {
    pub cells: u128,
    /// Groups that may grow freely.
    grows: u64,
    /// Groups that may grow if the newcomer is returned: `new(result)`.
    returns: u64,
    payloads: u128,
    /// Methods with `blocks tree` rules.
    trees: Vec<Active>,
    /// Methods with conditions on every attempt beneath them.
    watching: Vec<Active>,
    /// Enclosing invocations, kept only if some policy asks about them.
    stack: Vec<Active>,
    /// Declared methods that run already, which nobody can enter again (D61).
    running: Vec<Running>,
}

/// The first method with the same declaration. The object too if only a contract is declared: two
/// objects of undeclared types can have two methods.
type Running = (MethodId, Option<Atom>);

/// A point inside an invocation.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct State {
    pub world: World,
    /// Values of call bindings.
    pub bound: Vec<(VarId, Val)>,
    pub called: u32,
    pub emitted: u32,
    delivered: u128,
    /// Successful direct children that some formula may ask about.
    children: Vec<Invocation>,
    fact: Option<u32>,
}

/// What follows a required call.
pub enum Next {
    Continue(State, Trace),
    /// The caller refuses.
    Refuse(State, Trace),
    /// A refusal nobody handles: the contract is broken.
    Broken,
}

pub enum GoalKind {
    /// Clause of a method, by id.
    Method(String),
    /// Index into [`Model::claims`]: holds for every attempt of an effect.
    Attempt(usize),
}

pub struct Bounds {
    /// Optional child calls of one invocation.
    pub children: usize,
    /// How deep optional calls nest.
    pub depth: usize,
    /// Points visited inside operations before the analysis gives up.
    pub work: u64,
}

pub struct Engine<'a, 'm> {
    pub s: &'a System<'m>,
    pub p: &'a Policies<'m>,
    pub bounds: Bounds,
    pub goals: Vec<GoalKind>,
    /// Effects whose attempts are recorded.
    pub watch_attempts: Vec<EffectId>,
    /// Patterns `(A, B)` of the formulas `A invokes B`.
    pub watch_calls: Vec<(&'a Pattern, &'a Pattern)>,
    /// Patterns of step variables. An operation of the outside caller can have several such parts.
    pub watch_parts: Vec<&'a Pattern>,
    /// False while testing feasibility, where occurrences do not matter.
    pub record: bool,
    pub facts: Vec<Fact>,
    fact_ids: HashMap<Fact, u32>,
    /// Facts seen in committed steps.
    pub known: Vec<bool>,
    limits: Vec<Limits>,
    limit_ids: HashMap<Limits, u32>,
    runs: HashMap<(Invocation, World, u32, usize, bool), Rc<Run>>,
    /// Outcomes held in `runs`.
    kept: usize,
    stable: HashMap<World, bool>,
    asks_stack: bool,
    /// Unknown methods whose receiver can be observed.
    receivers: HashMap<OwnerId, bool>,
    calls: HashMap<u64, Rc<Vec<Invocation>>>,
    hit_scope: u64,
    pub work: u64,
    /// Formulas without a value that decided what an operation does.
    pub undefined: Vec<(String, Undef)>,
}

impl<'a, 'm> Engine<'a, 'm> {
    pub fn new(s: &'a System<'m>, p: &'a Policies<'m>, bounds: Bounds) -> Engine<'a, 'm> {
        // Policies in methods that mention parameters may ask about an enclosing invocation.
        let mentions = |p: &Pattern| {
            let mut found = matches!(p.kind, PatternKind::Receiver(v) if s.m.var(v).role == VarRole::Param);
            p.for_each_expr(&mut |e| {
                found |= crate::behavior::mentioned(e).iter().any(|v| s.m.var(*v).role == VarRole::Param)
            });
            found
        };
        let asks = |p: &Policy| {
            let subject =
                matches!(&p.subject, Subject::Selector(x) if mentions(&x.pattern) || x.except.iter().any(mentions));
            subject || mentions(&p.target.pattern) || p.target.except.iter().any(mentions)
        };
        let asks_stack = s.m.methods.iter().any(|x| x.contract.policies.iter().any(asks));
        Engine {
            s,
            p,
            bounds,
            goals: vec![],
            watch_attempts: vec![],
            watch_calls: vec![],
            watch_parts: vec![],
            record: true,
            facts: vec![],
            fact_ids: HashMap::new(),
            known: vec![],
            limits: vec![],
            limit_ids: HashMap::new(),
            runs: HashMap::new(),
            kept: 0,
            stable: HashMap::new(),
            asks_stack,
            receivers: HashMap::new(),
            calls: HashMap::new(),
            hit_scope: 0,
            work: 0,
            undefined: vec![],
        }
    }

    pub fn exhausted(&self) -> bool {
        self.work > self.bounds.work
    }

    fn limit_id(&mut self, l: Limits) -> u32 {
        if let Some(i) = self.limit_ids.get(&l) {
            return *i;
        }
        self.limits.push(l.clone());
        self.limit_ids.insert(l, self.limits.len() as u32 - 1);
        self.limits.len() as u32 - 1
    }

    /// Limits of an outer invocation: none.
    pub fn no_limits(&mut self) -> u32 {
        let all = low(self.s.l.groups.len()) as u64;
        self.limit_id(Limits {
            cells: u128::MAX,
            grows: all,
            returns: all,
            payloads: u128::MAX,
            trees: vec![],
            watching: vec![],
            stack: vec![],
            running: vec![],
        })
    }

    /// Remember a fact, unless it is known already.
    fn fact(&mut self, f: Fact) -> Option<u32> {
        let id = match self.fact_ids.get(&f) {
            Some(i) => *i,
            None => {
                self.facts.push(f.clone());
                self.known.push(false);
                self.fact_ids.insert(f, self.known.len() as u32 - 1);
                self.known.len() as u32 - 1
            }
        };
        (!self.known[id as usize]).then_some(id)
    }

    /// Attempts stay observable after a refusal, and what an invocation owed when it returned, it
    /// owed whatever its caller does afterwards (D51, D53). Formulas about successes do not see the rest.
    fn survives(&self, f: u32) -> bool {
        !matches!(&self.facts[f as usize], Fact::Success { .. } | Fact::Part { .. })
    }

    fn note(&mut self, what: &str, u: Undef) {
        if !self.undefined.iter().any(|x| x.0 == what && x.1 == u) {
            self.undefined.push((what.to_string(), u));
        }
    }

    // ---- Limits ----

    /// Limits for everything inside an invocation, itself included.
    pub(crate) fn inside(&mut self, i: &Active, outer: u32) -> u32 {
        let s = self.s;
        let mut out = self.limits[outer as usize].clone();
        if self.asks_stack {
            out.stack.push(i.clone());
        }
        let Actor::Method(id) = i.invocation.actor else { return self.limit_id(out) };
        let x = s.m.method(id);
        if let Some(r) = self.entered(&i.invocation) {
            if let Err(at) = out.running.binary_search(&r) {
                out.running.insert(at, r);
            }
        }
        let mut env = own_env(s.m, &i.invocation);
        let at = At::world(i.entry);
        for f in &x.contract.frames {
            let (mut cells, mut grows, mut returns) = (0u128, 0u64, 0u64);
            for place in &f.body {
                match place {
                    Location::Relation { relation, args } => {
                        for (c, cell) in s.l.cells.iter().enumerate() {
                            let fits = |env: &mut Env| {
                                args.iter().zip(&cell.args).all(|(a, v)| match a {
                                    Arg::Any => true,
                                    Arg::Is(e) => s.eval(e, &at, env) == Ok(*v),
                                })
                            };
                            if s.denotes(*relation, cell.relation, &cell.args) && fits(&mut env) {
                                cells |= 1 << c;
                            }
                        }
                    }
                    Location::New(t) => grows |= self.groups_of(*t),
                    Location::NewResult => {
                        if let Some(Ty::Named(t)) = x.result.map(|r| &s.m.var(r).ty) {
                            returns |= self.groups_of(*t);
                        }
                    }
                }
            }
            out.cells &= cells;
            out.grows &= grows;
            out.returns &= grows | returns;
        }
        for b in &x.contract.bounds {
            let mut selected = |list: &[Pattern]| {
                let one = |(i, (e, args)): (usize, &(EffectId, Vec<Val>)), env: &mut Env| {
                    list.iter().any(|p| s.matches_effect(p, *e, args, &at, env)).then_some(1u128 << i)
                };
                s.l.payloads.iter().enumerate().filter_map(|x| one(x, &mut env)).fold(0, |a, b| a | b)
            };
            match &b.body {
                Bound::Only { verb: ContractVerb::Generates, allowed, among } => {
                    let outside = if among.is_empty() { 0 } else { !selected(among) };
                    out.payloads &= selected(allowed) | outside;
                }
                Bound::Never { verb: ContractVerb::Generates, patterns } => out.payloads &= !selected(patterns),
                _ => {}
            }
        }
        if x.contract.policies.iter().any(|p| matches!(p.subject, Subject::Tree) && !p.dormant) {
            out.trees.push(i.clone());
        }
        if x.contract.restrictions.iter().any(|r| r.body.verb == ContractVerb::Generates) {
            out.watching.push(i.clone());
        }
        self.limit_id(out)
    }

    /// What an invocation occupies while it runs. An unknown method occupies nothing that anybody can tell.
    fn entered(&self, i: &Invocation) -> Option<Running> {
        let m = self.s.m;
        let Actor::Method(id) = i.actor else { return None };
        let x = m.method(id);
        let first = m.methods.iter().find(|y| y.declaration == x.declaration)?.id;
        Some((first, i.receiver.filter(|_| x.is_abstract)))
    }

    /// Whether a call would enter a method that runs already in the chain that makes it.
    fn is_running(&self, child: &Invocation, limits: u32) -> bool {
        self.entered(child).is_some_and(|r| self.limits[limits as usize].running.binary_search(&r).is_ok())
    }

    fn groups_of(&self, t: TypeId) -> u64 {
        let all = self.s.l.groups.iter().enumerate();
        all.filter(|(_, g)| self.s.m.is_subtype(g.ty, t)).fold(0, |s, (i, _)| s | 1 << i)
    }

    /// Authority, inventories, own bounds and `blocks tree` rules of enclosing methods.
    fn allows(&self, by: &Active, action: &Action, now: &World, limits: u32) -> bool {
        self.allows_birth(by, action, now, None, limits)
    }

    /// The same, for an introduction into the world `grown`.
    fn allows_birth(&self, by: &Active, action: &Action, now: &World, grown: Option<&World>, limits: u32) -> bool {
        let l = &self.limits[limits as usize];
        let blocked = |t: &Active| {
            let Actor::Method(id) = t.invocation.actor else { return false };
            let rules = self
                .s
                .m
                .method(id)
                .contract
                .policies
                .iter()
                .filter(|p| matches!(p.subject, Subject::Tree) && !p.dormant);
            let mut env = own_env(self.s.m, &t.invocation);
            rules
                .filter(|p| p.verb == verb_of(action))
                .any(|p| self.s.selects(&p.target, action, &At::world(t.entry), &mut env))
        };
        self.p.allows(self.s, by, action, now, grown, &l.stack)
            && !l.trees.iter().any(blocked)
            && match action {
                Action::Invoke(_) => self.in_time(by, ContractVerb::Invokes, action, now),
                Action::Generate(..) => {
                    l.watching.iter().all(|t| self.in_time(t, ContractVerb::Generates, action, now))
                }
                _ => true,
            }
    }

    /// Every `only while` of `t` that selects this attempt is true at this moment. One without a value
    /// does not let it happen, like a condition of a required call.
    fn in_time(&self, t: &Active, verb: ContractVerb, action: &Action, now: &World) -> bool {
        let Actor::Method(id) = t.invocation.actor else { return true };
        let mut env = own_env(self.s.m, &t.invocation);
        let all = self.s.m.method(id).contract.restrictions.iter().filter(|r| r.body.verb == verb);
        all.map(|r| &r.body).all(|r| {
            !self.s.pattern_selects(&r.pattern, action, &At::world(t.entry), &mut env)
                || self.s.holds(&r.condition, &At::pair(t.entry, *now), &mut env) == Ok(true)
        })
    }

    /// Guarantees about stable facts hold in every world, committed or not.
    pub fn stable_ok(&mut self, w: World) -> bool {
        let s = self.s;
        *self.stable.entry(w).or_insert_with(|| {
            let mut stable = s.m.claims.iter().filter(|c| c.kind == ClaimKind::Ensures && c.timing == Timing::Stable);
            stable.all(|c| !matches!(s.claim(c, &At::world(w)), Ok(Some(_))))
        })
    }

    // ---- Direct actions ----

    /// Objects added since `entry`.
    fn newcomers(entry: &World, now: &World) -> impl Iterator<Item = usize> {
        bits((now.live & !entry.live) as u128)
    }

    /// Whether a newcomer that must be returned exists already.
    fn has_reserved(&self, entry: &World, now: &World, limits: u32) -> bool {
        let l = &self.limits[limits as usize];
        Self::newcomers(entry, now).any(|a| l.grows >> self.group_index(a as Atom) & 1 == 0)
    }

    fn group_index(&self, a: Atom) -> usize {
        match self.s.l.atoms[a as usize].0 {
            AtomKind::Slot(g) => g,
            _ => unreachable!("only objects have groups"),
        }
    }

    /// States one direct action away.
    pub fn direct(&mut self, by: &Active, st: &State, limits: u32) -> Vec<(State, Event)> {
        let s = self.s;
        let l = self.limits[limits as usize].clone();
        let mut out = vec![];
        // Same-value writes change nothing that a formula can see.
        for (c, cell) in s.l.cells.iter().enumerate() {
            // Only an implementation has tuples, and those of undeclared types have none that show.
            let shown = !matches!(s.m.relation(cell.relation).definition, Definition::Abstract);
            let possible = shown && cell.mutable && l.cells >> c & 1 == 1 && cell.slots & !st.world.live == 0;
            if possible && self.allows(by, &Action::Change(cell.relation, &cell.args), &st.world, limits) {
                let world = World { cells: st.world.cells ^ 1 << c, ..st.world };
                out.push((State { world, ..st.clone() }, Event::Write { cell: c, value: world.cells >> c & 1 == 1 }));
            }
        }
        let reserved = self.has_reserved(&by.entry, &st.world, limits);
        for (i, g) in s.l.groups.iter().enumerate() {
            // A frame `new(result)` leaves room for one newcomer.
            if l.grows >> i & 1 == 0 && (l.returns >> i & 1 == 0 || reserved) {
                continue;
            }
            let slot = (g.first..g.first + g.capacity)
                .find(|x| st.world.live >> x & 1 == 0)
                .filter(|_| !g.undeclared || st.world.live & s.l.undeclared() == 0);
            let example = slot.unwrap_or(g.first);
            if g.capacity > 0 && !self.allows(by, &Action::Create(example as Atom), &st.world, limits) {
                continue;
            }
            let Some(slot) = slot else {
                self.hit_scope |= 1 << i;
                continue;
            };
            let live = st.world.live | 1 << slot;
            // Rows of the newcomer, and stable rows that mention it, are open. A mutable row of
            // an older receiver, or without a receiver, stays false until written.
            let open = |c: &Cell| {
                c.slots >> slot & 1 == 1 && c.slots & !live == 0 && (!c.mutable || c.receiver == Some(slot as Atom))
            };
            let rows = s.l.cells.iter().enumerate().filter(|(_, c)| open(c)).fold(0u128, |m, (i, _)| m | 1 << i);
            for values in subsets(rows) {
                let world = World { live, cells: st.world.cells | values };
                let action = Action::Create(slot as Atom);
                if self.stable_ok(world) && self.allows_birth(by, &action, &st.world, Some(&world), limits) {
                    out.push((State { world, ..st.clone() }, Event::Create { slot: slot as Atom, world }));
                }
            }
        }
        if self.record || s.promised != 0 {
            for (p, (e, args)) in s.l.payloads.iter().enumerate() {
                if l.payloads >> p & 1 == 1
                    && self.is_watched(p)
                    && args.iter().all(|v| s.l.is_live(*v, &st.world))
                    && self.allows(by, &Action::Generate(*e, args), &st.world, limits)
                {
                    out.extend(
                        self.attempt(st, p).into_iter().map(|(st, broken)| (st, Event::Attempt { payload: p, broken })),
                    );
                }
            }
        }
        out
    }

    fn is_watched(&self, payload: usize) -> bool {
        if self.s.promised >> payload & 1 == 1 {
            return true;
        }
        if !self.record {
            return false;
        }
        let e = self.s.l.payloads[payload].0;
        self.s.watched >> payload & 1 == 1 || self.watch_attempts.contains(&e) || self.attempt_goals(e).next().is_some()
    }

    /// Goals about every attempt of an effect, with the claims that state them.
    fn attempt_goals(&self, e: EffectId) -> impl Iterator<Item = (usize, usize)> + '_ {
        let of = move |c: &usize| match (&self.s.m.claims[*c].scope, &self.s.m.claims[*c].formula.kind) {
            (ClaimScope::Effect(x), _) => *x == e,
            (_, ExprKind::ForEvent { effect, .. }) => *effect == e,
            _ => false,
        };
        let all = self.goals.iter().enumerate();
        all.filter_map(|(i, g)| if let GoalKind::Attempt(c) = g { Some((i, *c)) } else { None })
            .filter(move |x| of(&x.1))
    }

    /// The state after an attempt that will be delivered, with each fact it can give.
    fn attempt(&mut self, st: &State, payload: usize) -> Vec<(State, Option<(usize, Env)>)> {
        let s = self.s;
        let (effect, args) = &s.l.payloads[payload];
        let st = State { delivered: st.delivered | (s.watched & 1 << payload), ..st.clone() };
        let mut out = vec![(st.clone(), None)];
        if !self.record || st.fact.is_some() {
            return out;
        }
        if self.watch_attempts.contains(effect) {
            let fact = self.fact(Fact::Attempt { payload, world: st.world });
            out.extend(fact.map(|f| (State { fact: Some(f), ..st.clone() }, None)));
        }
        for (goal, c) in self.attempt_goals(*effect).collect::<Vec<_>>() {
            let c = &s.m.claims[c];
            let at = At { event: Some(st.world), ..At::world(st.world) };
            let (mut env, formula) = match &c.formula.kind {
                ExprKind::ForEvent { event, payload, body, .. } if !matches!(c.scope, ClaimScope::Effect(_)) => {
                    let values = payload.iter().copied().zip(args.iter().copied());
                    (Env(std::iter::once((*event, Val::Event(CURRENT_EVENT))).chain(values).collect()), &**body)
                }
                _ => (Env(c.binders.iter().copied().zip(args.iter().copied()).collect()), &c.formula),
            };
            let undefined = match s.holds(formula, &at, &mut env) {
                Ok(true) => continue,
                Ok(false) => None,
                Err(u) => Some(u),
            };
            let fact = self.fact(Fact::Goal { goal, undefined });
            out.extend(fact.map(|f| (State { fact: Some(f), ..st.clone() }, Some((goal, env)))));
        }
        out
    }

    // ---- Calls ----

    /// Every invocation with live inputs.
    pub fn invocations(&mut self, w: &World) -> Rc<Vec<Invocation>> {
        if let Some(c) = self.calls.get(&w.live) {
            return c.clone();
        }
        let s = self.s;
        let mut out = vec![];
        let actors = self.p.a.actors();
        for actor in actors {
            match actor {
                Actor::Method(id) => {
                    let x = s.m.method(id);
                    let receivers: Vec<Option<Atom>> = match x.receiver {
                        Receiver::Instance(_) => self.objects(x.ty.expect("instance actions have a type"), w, true),
                        _ => vec![None],
                    };
                    let mut args = vec![vec![]];
                    for p in &x.params {
                        let d = s.l.live_domain(&s.m.var(*p).ty, w);
                        args = args
                            .iter()
                            .flat_map(|a: &Vec<Val>| d.iter().map(move |v| [&a[..], &[*v]].concat()))
                            .collect();
                    }
                    for r in receivers {
                        out.extend(args.iter().map(|a| Invocation { actor, receiver: r, args: a.clone() }));
                    }
                }
                Actor::Unknown(o) => {
                    let mut receivers = vec![None];
                    if let OwnerKind::Entity(t) = s.m.owner(o).kind {
                        if self.observes_receiver(o, t) {
                            receivers.extend(self.objects(t, w, false));
                        }
                    }
                    out.extend(receivers.into_iter().map(|receiver| Invocation { actor, receiver, args: vec![] }));
                }
                Actor::External => {}
            }
        }
        let out = Rc::new(out);
        self.calls.insert(w.live, out.clone());
        out
    }

    fn objects(&self, t: TypeId, w: &World, exact: bool) -> Vec<Option<Atom>> {
        let all = self.s.l.live_domain(&Ty::Named(t), w).into_iter();
        let atoms = all.map(|v| if let Val::Atom(a) = v { a } else { unreachable!("objects are atoms") });
        atoms.filter(|a| !exact || self.s.l.type_of(*a) == t).map(Some).collect()
    }

    /// Unknown methods on different objects are tried apart only if something can tell.
    fn observes_receiver(&mut self, o: OwnerId, t: TypeId) -> bool {
        let s = self.s;
        let watched =
            !self.watch_calls.is_empty() || s.local.iter().any(|(_, r)| s.l.fits(Val::Atom(*r), &Ty::Named(t)));
        let p = self.p;
        watched || *self.receivers.entry(o).or_insert_with(|| p.receiver_matters(o))
    }

    /// Limits for a child of an invocation at some point.
    fn for_child(&mut self, by: &Active, now: &World, limits: u32) -> u32 {
        if !self.has_reserved(&by.entry, now, limits) {
            return limits;
        }
        let mut l = self.limits[limits as usize].clone();
        l.returns = l.grows;
        self.limit_id(l)
    }

    /// The caller's state after a child, or `None` if it carries a second fact.
    pub(crate) fn absorb(&self, st: &State, child: &Invocation, o: &Outcome) -> Option<State> {
        let mut st = st.clone();
        match (st.fact, o.fact) {
            (_, Some(f)) if self.known[f as usize] => return None,
            (Some(_), Some(_)) => return None,
            (None, f) => st.fact = f,
            _ => {}
        }
        if !o.refused {
            st.world = o.world;
            // Only the payload part: receivers are added where an invocation on them ends.
            st.delivered |= o.delivered;
            if self.record && self.watch_calls.iter().any(|(_, b)| self.s.may_match(b, child)) {
                if let Err(i) = st.children.binary_search(child) {
                    st.children.insert(i, child.clone());
                }
            }
        }
        Some(st)
    }

    /// The method that runs for a call on an object, or statically.
    fn dispatch(&self, call: &Call, receiver: Option<Atom>) -> Option<MethodId> {
        let all = self.p.a.dispatch(call);
        let of = |id: &MethodId| self.s.m.method(*id);
        match receiver {
            Some(a) => all.iter().copied().find(|id| of(id).ty == Some(self.s.l.type_of(a))),
            None => all.iter().copied().find(|id| !of(id).is_abstract).or(all.first().copied()),
        }
    }

    /// Run a call of the contract at this point. `None` if it cannot be made here.
    fn make(
        &mut self,
        by: &Active,
        call: &Call,
        st: &State,
        limits: u32,
        depth: usize,
    ) -> Option<(Invocation, Rc<Run>)> {
        let s = self.s;
        let at = At::pair(by.entry, st.world);
        let mut env = self.env(by, st);
        let atom = |v: Val| if let Val::Atom(a) = v { a } else { unreachable!("receivers are objects") };
        let receiver = match &call.receiver {
            Some(e) => Some(atom(s.eval(e, &at, &mut env).ok()?)),
            None => None,
        };
        let args = call.args.iter().map(|a| s.eval(a, &at, &mut env)).collect::<Result<Vec<_>, _>>().ok()?;
        if call.condition.as_ref().is_some_and(|c| s.holds(c, &at, &mut env) != Ok(true)) {
            return None;
        }
        let child = Invocation { actor: Actor::Method(self.dispatch(call, receiver)?), receiver, args };
        if self.is_running(&child, limits) || !self.allows(by, &Action::Invoke(&child), &st.world, limits) {
            return None;
        }
        let inner = self.for_child(by, &st.world, limits);
        let run = self.run(&child, st.world, inner, depth);
        Some((child, run))
    }

    fn env(&self, by: &Active, st: &State) -> Env {
        let mut env = own_env(self.s.m, &by.invocation);
        env.0.extend(st.bound.iter().copied());
        env
    }

    /// Everything that can follow required call `i` made at this point; `None` if it cannot be
    /// made here.
    pub fn required(
        &mut self,
        by: &Active,
        x: &'m Method,
        i: usize,
        st: &(State, Trace),
        limits: u32,
        depth: usize,
    ) -> Option<Vec<Next>> {
        let call = &x.contract.calls[i].body;
        let (st, trace) = st;
        if !call.needs.iter().all(|v| st.bound.iter().any(|b| b.0 == *v)) {
            return None;
        }
        let (child, run) = self.make(by, &call.primary, st, limits, depth)?;
        let mut out = vec![];
        for o in &run.outcomes {
            let Some(next) = self.absorb(st, &child, o) else { continue };
            let trace = then(trace, called(&child, o));
            if !o.refused {
                out.push(self.accepted(by, x, i, next, trace, o.result));
                continue;
            }
            match &call.backup {
                None if call.fallible => out.push(self.passed_on(by, x, next, trace)),
                None => out.push(Next::Broken),
                Some(b) => {
                    let Some((child, run)) = self.make(by, b, &next, limits, depth) else {
                        out.push(Next::Broken);
                        continue;
                    };
                    for o in &run.outcomes {
                        let Some(last) = self.absorb(&next, &child, o) else { continue };
                        let trace = then(&trace, called(&child, o));
                        out.push(match (o.refused, call.fallible) {
                            (false, _) => self.accepted(by, x, i, last, trace, o.result),
                            (true, true) => self.passed_on(by, x, last, trace),
                            (true, false) => Next::Broken,
                        });
                    }
                }
            }
        }
        Some(out)
    }

    /// Bind the result, then test guards that waited for it: against the entry world plus bound
    /// values.
    fn accepted(
        &mut self,
        by: &Active,
        x: &'m Method,
        i: usize,
        mut st: State,
        trace: Trace,
        result: Option<Val>,
    ) -> Next {
        st.called |= 1 << i;
        if let (Some(v), Some(r)) = (x.contract.calls[i].body.binding, result) {
            st.bound.push((v, r));
            st.bound.sort();
            match self.owes(by, x, &st) {
                (true, true) => return Next::Broken,
                (false, true) => return Next::Refuse(st, trace),
                _ => {}
            }
        }
        Next::Continue(st, trace)
    }

    /// A refusal that nothing handles ends this invocation, unless it owes a success by now.
    fn passed_on(&mut self, by: &Active, x: &'m Method, st: State, trace: Trace) -> Next {
        if self.owes(by, x, &st).0 {
            Next::Broken
        } else {
            Next::Refuse(st, trace)
        }
    }

    /// Whether a success and whether a refusal is owed, as far as the guards can be decided here. They read
    /// the entry world plus bound values.
    pub fn owes(&mut self, by: &Active, x: &'m Method, st: &State) -> (bool, bool) {
        let mut env = self.env(by, st);
        let mut some = |guards: &'m [Clause<Expr>]| {
            let mut out = false;
            for g in guards {
                match self.s.holds(&g.body, &At::world(by.entry), &mut env) {
                    Ok(b) => out |= b,
                    Err(Undef::Unbound(_)) => {}
                    Err(u) => self.note(&g.id, u),
                }
            }
            out
        };
        (some(&x.contract.accepts), some(&x.contract.rejects))
    }

    /// Required calls that have to be answered before the method may refuse for no reason: those whose
    /// results a guard reads, with what they need, and those whose refusal it passes on.
    pub fn awaited(&self, x: &Method) -> u32 {
        let calls = &x.contract.calls;
        let binds = |v: &VarId| calls.iter().position(|c| c.body.binding == Some(*v));
        let mut open: Vec<usize> = (0..calls.len()).filter(|i| calls[*i].body.fallible).collect();
        for g in x.contract.accepts.iter().chain(&x.contract.rejects) {
            g.body.walk(&mut |e| {
                if let ExprKind::Var(v) = &e.kind {
                    open.extend(binds(v));
                }
            });
        }
        let mut out = 0u32;
        while let Some(i) = open.pop() {
            if out >> i & 1 == 0 {
                out |= 1 << i;
                open.extend(calls[i].body.needs.iter().filter_map(binds));
            }
        }
        out
    }

    /// Nothing keeps the method from refusing here, though nothing asks for it either.
    pub fn may_decline(&mut self, by: &Active, x: &'m Method, st: &State) -> bool {
        self.awaited(x) & !st.called == 0 && self.owes(by, x, st) == (false, false)
    }

    /// States after required emission `i` at this point.
    pub fn emit(
        &mut self,
        by: &Active,
        x: &'m Method,
        i: usize,
        st: &(State, Trace),
        limits: u32,
    ) -> Vec<(State, Trace)> {
        let s = self.s;
        let e = &x.contract.emissions[i].body;
        let (st, trace) = st;
        let at = At::pair(by.entry, st.world);
        let mut env = self.env(by, st);
        let Ok(args) = e.args.iter().map(|a| s.eval(a, &at, &mut env)).collect::<Result<Vec<_>, _>>() else {
            return vec![];
        };
        if e.condition.as_ref().is_some_and(|c| s.holds(c, &at, &mut env) != Ok(true)) {
            return vec![];
        }
        let Some(p) = s.l.payload(e.effect, &args) else { return vec![] };
        if self.limits[limits as usize].payloads >> p & 1 == 0
            || !self.allows(by, &Action::Generate(e.effect, &args), &st.world, limits)
        {
            return vec![];
        }
        let next = self.attempt(st, p).into_iter();
        next.map(|(mut st, broken)| {
            st.emitted |= 1 << i;
            (st, then(trace, Event::Attempt { payload: p, broken }))
        })
        .collect()
    }

    // ---- Exits ----

    pub fn start(by: &Active) -> State {
        State { world: by.entry, bound: vec![], called: 0, emitted: 0, delivered: 0, children: vec![], fact: None }
    }

    /// What the method owes before it does anything.
    pub fn owes_at_entry(&mut self, by: &Active, x: &'m Method) -> (bool, bool) {
        self.owes(by, x, &Self::start(by))
    }

    /// A refusal from this point, if the frames tolerate what is undone.
    pub fn refusal(&self, by: &Active, st: &State, trace: &Trace, limits: u32) -> Option<Outcome> {
        // `new(result)` allows nothing on a path without a result.
        if self.has_reserved(&by.entry, &st.world, limits) {
            return None;
        }
        let fact = st.fact.filter(|f| self.survives(*f));
        Some(Outcome { refused: true, world: by.entry, result: None, delivered: 0, fact, trace: trace.clone() })
    }

    /// The successes that can end here.
    pub fn successes(&mut self, by: &Active, st: &State, trace: &Trace) -> Vec<Outcome> {
        let s = self.s;
        // Deliveries beneath an invocation count for its receiver.
        let mut delivered = st.delivered;
        if let Some(r) = by.invocation.receiver {
            for p in bits(st.delivered & low(s.l.payloads.len())) {
                delivered |= s.delivery(p, Some(r));
            }
        }
        let Actor::Method(id) = by.invocation.actor else {
            let o = Outcome {
                refused: false,
                world: st.world,
                result: None,
                delivered,
                fact: st.fact,
                trace: trace.clone(),
            };
            return self.with_success(by, st, o);
        };
        let x = s.m.method(id);
        if st.called.count_ones() as usize != x.contract.calls.len()
            || st.emitted.count_ones() as usize != x.contract.emissions.len()
        {
            return vec![];
        }
        let mut out = vec![];
        let env = self.env(by, st);
        for result in self.results(by, x, st, &env) {
            let mut env = env.clone();
            env.0.extend(x.result.zip(result));
            // Its clauses see what it delivered itself and through calls that succeeded, whatever a caller
            // does afterwards.
            let at = At { delivered, ..At::pair(by.entry, st.world) };
            if !self.returns_newcomer(by, x, st, result) {
                continue;
            }
            // A guarantee without a value excludes nothing, but no goal can be judged by it.
            let (mut meets, mut unclear) = (true, None);
            for c in &x.contract.ensures {
                match s.holds(&c.body, &at, &mut env) {
                    Ok(b) => meets &= b,
                    Err(u) => {
                        self.note(&c.id, u);
                        unclear = Some(u);
                    }
                }
            }
            if !meets {
                continue;
            }
            let o = Outcome { refused: false, world: st.world, result, delivered, fact: st.fact, trace: trace.clone() };
            if self.record && st.fact.is_none() {
                for g in &x.contract.requires {
                    let undefined = match s.holds(&g.body, &at, &mut env) {
                        Ok(true) => continue,
                        Ok(false) => unclear,
                        Err(u) => Some(u),
                    };
                    let goal = self
                        .goals
                        .iter()
                        .position(|k| matches!(k, GoalKind::Method(id) if *id == g.id))
                        .expect("every goal is listed");
                    if let Some(f) = self.fact(Fact::Goal { goal, undefined }) {
                        let trace = then(trace, Event::Broken { goal, env: env.clone() });
                        out.push(Outcome { fact: Some(f), trace, ..o.clone() });
                    }
                }
            }
            out.extend(self.with_success(by, st, o));
        }
        out
    }

    /// The outcome, and again with the invocation itself as the fact.
    fn with_success(&mut self, by: &Active, st: &State, o: Outcome) -> Vec<Outcome> {
        let mut out = vec![];
        if self.record && o.fact.is_none() && self.watch_calls.iter().any(|(a, _)| self.s.may_match(a, &by.invocation))
        {
            let f = Fact::Success { invocation: by.invocation.clone(), entry: by.entry, children: st.children.clone() };
            out.extend(self.fact(f).map(|f| Outcome { fact: Some(f), ..o.clone() }));
        }
        out.push(o);
        out
    }

    /// A newcomer that some frame of this method admits only as its result is the result.
    fn returns_newcomer(&self, by: &Active, x: &Method, st: &State, result: Option<Val>) -> bool {
        x.contract.frames.iter().all(|f| {
            let grows = f.body.iter().fold(0, |s, p| if let Location::New(t) = p { s | self.groups_of(*t) } else { s });
            Self::newcomers(&by.entry, &st.world)
                .all(|a| grows >> self.group_index(a as Atom) & 1 == 1 || result == Some(Val::Atom(a as Atom)))
        })
    }

    /// Results that the `returns` cases allow. A method without a result has the one result `None`.
    fn results(&mut self, by: &Active, x: &'m Method, st: &State, env: &Env) -> Vec<Option<Val>> {
        let s = self.s;
        let Some(result) = x.result else { return vec![None] };
        let mut cases = vec![];
        for c in &x.contract.returns {
            let applies = match &c.body.condition {
                None => Ok(true),
                Some(e) => s.holds(e, &At::world(by.entry), &mut env.clone()),
            };
            match applies {
                Ok(true) => cases.push(&c.body),
                Ok(false) => {}
                Err(u) => self.note(&c.id, u),
            }
        }
        if cases.is_empty() && !x.contract.returns.is_empty() {
            return vec![];
        }
        let at = At::pair(by.entry, st.world);
        let matches =
            |c: &ReturnCase, v: Val| env.clone().with(c.element, v, |env| s.holds(&c.filter, &at, env)) == Ok(true);
        let allowed = |r: &Val| {
            cases.iter().all(|c| match (c.all, *r) {
                (false, r) => matches(c, r),
                (true, Val::Set(set)) => {
                    let all = s.l.live_domain(&s.m.var(c.element).ty, &st.world).into_iter();
                    set == all
                        .filter(|v| matches(c, *v))
                        .fold(0, |set, v| if let Val::Atom(a) = v { set | 1 << a } else { set })
                }
                other => unreachable!("checked types: {other:?}"),
            })
        };
        s.l.live_domain(&s.m.var(result).ty, &st.world).into_iter().filter(allowed).map(Some).collect()
    }

    // ---- Whole invocations ----

    /// Optional calls could change something or be seen.
    fn calls_matter(&self, limits: u32) -> bool {
        let l = &self.limits[limits as usize];
        let writes = self.s.l.cells.iter().enumerate().any(|(i, c)| c.mutable && l.cells >> i & 1 == 1);
        let attempts = (0..self.s.l.payloads.len()).any(|p| l.payloads >> p & 1 == 1 && self.is_watched(p));
        // Goals of methods that only insiders can call are met on nested runs alone.
        let goals = self.record && self.goals.iter().any(|g| matches!(g, GoalKind::Method(_)));
        writes || l.returns != 0 || attempts || goals || (self.record && !self.watch_calls.is_empty())
    }

    /// Optional children at this point with their outcomes.
    pub fn optional(&mut self, by: &Active, st: &State, limits: u32, depth: usize) -> Vec<(Invocation, Rc<Run>)> {
        if !self.calls_matter(limits) {
            return vec![];
        }
        self.askable(by, st, limits, depth)
    }

    /// Optional children, also those that only their answer makes worth calling.
    pub fn askable(&mut self, by: &Active, st: &State, limits: u32, depth: usize) -> Vec<(Invocation, Rc<Run>)> {
        if depth == 0 {
            return vec![];
        }
        let all = self.invocations(&st.world);
        let inner = self.for_child(by, &st.world, limits);
        let mut out = vec![];
        for child in all.iter() {
            // An unknown method gains nothing by calling itself.
            let same =
                matches!(child.actor, Actor::Unknown(_)) && *child == by.invocation && self.watch_calls.is_empty();
            if !same && !self.is_running(child, limits) && self.allows(by, &Action::Invoke(child), &st.world, limits) {
                out.push((child.clone(), self.run(child, st.world, inner, depth - 1)));
            }
        }
        out
    }

    /// All outcomes of an invocation. `depth` is how deep optional calls may still nest; required
    /// calls are always made.
    pub fn run(&mut self, i: &Invocation, entry: World, outer: u32, depth: usize) -> Rc<Run> {
        let key = (i.clone(), entry, outer, depth, self.record);
        if let Some(r) = self.runs.get(&key) {
            self.hit_scope |= r.hit_scope;
            return r.clone();
        }
        let before = std::mem::replace(&mut self.hit_scope, 0);
        let outcomes = self.enumerate(&Active { invocation: i.clone(), entry }, outer, depth);
        let run = Rc::new(Run { outcomes, hit_scope: self.hit_scope });
        self.hit_scope |= before;
        // Results are kept only to save time.
        self.kept += run.outcomes.len();
        if self.kept > MAX_KEPT {
            self.runs.clear();
            self.kept = 0;
        }
        self.runs.insert(key, run.clone());
        run
    }

    fn enumerate(&mut self, by: &Active, outer: u32, depth: usize) -> Vec<Outcome> {
        let mut found = Found::default();
        let method = match by.invocation.actor {
            Actor::Method(id) => Some(self.s.m.method(id)),
            _ => None,
        };
        let start = Self::start(by);
        let limits = self.inside(by, outer);
        // Someone outside does one thing after another, with a commit at the end: whatever they are
        // allowed at the moment, invocations included (D57). Doing nothing is no operation.
        let outside = by.invocation.actor == Actor::External;
        let owed = method.map_or((false, false), |x| self.owes_at_entry(by, x));
        if owed.1 {
            // Guards that contradict each other leave no outcome.
            let all = if owed.0 { None } else { self.refusal(by, &start, &None, limits) };
            found.0.extend(all.map(|o| (Found::key(&o), o)));
            return found.finish();
        }
        let first = start.clone();
        let mut made = 0u32;
        // One queue per number of optional calls made, so each state is first met with the fewest.
        let mut queues: Vec<VecDeque<(State, Trace)>> = (0..=self.bounds.children).map(|_| VecDeque::new()).collect();
        let mut seen: std::collections::HashSet<State> = std::collections::HashSet::new();
        queues[0].push_back((start, None));
        for used in 0..=self.bounds.children {
            while let Some(here) = queues[used].pop_front() {
                // Back where it began, but not idle.
                let idle = outside && here.1.is_none();
                if self.exhausted() || !idle && !seen.insert(here.0.clone()) {
                    continue;
                }
                self.work += 1;
                let (st, trace) = &here;
                if !idle {
                    for o in self.successes(by, st, trace) {
                        found.add(o);
                    }
                }
                // An unknown method may also give up. Only its attempts can then be seen.
                if method.is_none() && st.fact.is_some_and(|f| self.survives(f)) {
                    self.refusal(by, st, trace, limits).into_iter().for_each(|o| found.add(o));
                }
                for (next, item) in self.direct(by, st, limits) {
                    queues[used].push_back((next, then(trace, item)));
                }
                if let Some(x) = method {
                    if self.may_decline(by, x, st) {
                        self.refusal(by, st, trace, limits).into_iter().for_each(|o| found.add(o));
                    }
                    for i in (0..x.contract.emissions.len()).filter(|i| st.emitted >> i & 1 == 0) {
                        queues[used].extend(self.emit(by, x, i, &here, limits));
                    }
                    for i in (0..x.contract.calls.len()).filter(|i| st.called >> i & 1 == 0) {
                        let all = self.required(by, x, i, &here, limits, depth.saturating_sub(1));
                        made |= (all.is_some() as u32) << i;
                        for next in all.into_iter().flatten() {
                            match next {
                                Next::Continue(st, trace) => queues[used].push_back((st, trace)),
                                Next::Refuse(st, trace) => {
                                    self.refusal(by, &st, &trace, limits).into_iter().for_each(|o| found.add(o))
                                }
                                Next::Broken => {}
                            }
                        }
                    }
                }
                if used < self.bounds.children {
                    for (child, run) in self.optional(by, st, limits, depth) {
                        for o in &run.outcomes {
                            self.work += 1;
                            if let Some(next) = self.absorb(st, &child, o) {
                                let trace = then(trace, called(&child, o));
                                let parts = &self.watch_parts;
                                if outside
                                    && self.record
                                    && !o.refused
                                    && next.fact.is_none()
                                    && parts.iter().any(|p| self.s.may_match(p, &child))
                                {
                                    // Deliveries beneath it only, not those of earlier parts.
                                    let part = Fact::Part {
                                        invocation: child.clone(),
                                        entry: st.world,
                                        exit: o.world,
                                        delivered: o.delivered,
                                    };
                                    if let Some(f) = self.fact(part) {
                                        let next = State { fact: Some(f), ..next.clone() };
                                        queues[used + 1].push_back((next, trace.clone()));
                                    }
                                }
                                if !seen.contains(&next) {
                                    queues[used + 1].push_back((next, trace));
                                }
                            }
                        }
                    }
                }
            }
        }
        // A call that can never be made is no reason to wait.
        if let Some(x) = method.filter(|_| !owed.0 && !self.exhausted()) {
            if self.awaited(x) & !made != 0 {
                self.refusal(by, &first, &None, limits).into_iter().for_each(|o| found.add(o));
            }
        }
        found.finish()
    }

    /// Run something and tell which groups ran out of objects.
    pub fn watching_scope<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (T, u64) {
        let before = std::mem::replace(&mut self.hit_scope, 0);
        let out = f(self);
        let hit = std::mem::replace(&mut self.hit_scope, before);
        (out, hit)
    }
}

pub fn called(i: &Invocation, o: &Outcome) -> Event {
    Event::Call { invocation: i.clone(), refused: o.refused, result: o.result, inside: o.trace.clone() }
}

const MAX_KEPT: usize = 3_000_000;

type Key = (bool, World, Option<Val>, u128, Option<u32>);

/// Outcomes in order of discovery, each kind once.
#[derive(Default)]
struct Found(Vec<(Key, Outcome)>, std::collections::HashSet<Key>);

impl Found {
    fn key(o: &Outcome) -> Key {
        (o.refused, o.world, o.result, o.delivered, o.fact)
    }
    fn add(&mut self, o: Outcome) {
        let k = Self::key(&o);
        if self.1.insert(k) {
            self.0.push((k, o));
        }
    }
    fn finish(self) -> Vec<Outcome> {
        self.0.into_iter().map(|x| x.1).collect()
    }
}
