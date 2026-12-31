//! Single actions: which are permitted in a world, and which a pattern matches.
//!
//! Policy itself comes from [`Authority`], whose symbolic answers are evaluated here on the actual
//! actor, arguments and world.

use crate::eval::*;
use crate::layout::*;
use pudding_sema::authority::{Actor, Authority, Cond, Decision, Match, Part, Target, Test};
use pudding_sema::core::*;
use std::cell::RefCell;
use std::collections::HashMap;

/// Someone acting: a method with its inputs, an unknown method, or the outside.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Invocation {
    pub actor: Actor,
    /// The object it runs on. An unknown method of an entity may be static and have none.
    pub receiver: Option<Atom>,
    pub args: Vec<Val>,
}

/// What a direct action does.
#[derive(Clone, Debug)]
pub enum Action<'a> {
    Change(RelId, &'a [Val]),
    /// The newcomer, not live yet.
    Create(Atom),
    Invoke(&'a Invocation),
    Generate(EffectId, &'a [Val]),
}

/// An invocation in progress, with the world in which it began.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Active {
    pub invocation: Invocation,
    pub entry: World,
}

pub struct Policies<'m> {
    pub a: Authority<'m>,
    cache: RefCell<HashMap<(Actor, u8, Target), Decision>>,
}

/// Values of the method's receiver and parameters.
pub fn own_env(m: &Model, i: &Invocation) -> Env {
    let Actor::Method(id) = i.actor else { return Env::default() };
    let x = m.method(id);
    let receiver = match (x.receiver, i.receiver) {
        (Receiver::Instance(v), Some(a)) => Some((v, Val::Atom(a))),
        _ => None,
    };
    Env(receiver.into_iter().chain(x.params.iter().copied().zip(i.args.iter().copied())).collect())
}

fn target_of(i: &Invocation) -> Target {
    match i.actor {
        Actor::Method(m) => Target::Method(m),
        Actor::Unknown(o) => Target::Unknown(o),
        Actor::External => unreachable!("nobody calls the outside"),
    }
}

impl<'m> Policies<'m> {
    pub fn new(a: Authority<'m>) -> Policies<'m> {
        Policies { a, cache: RefCell::default() }
    }

    /// Authority, inventories and the actor's own bounds, symbolically.
    pub fn decision(&self, actor: Actor, verb: Verb, target: Target) -> Decision {
        let key = (actor, verb as u8, target);
        if let Some(d) = self.cache.borrow().get(&key) {
            return d.clone();
        }
        let d = self.a.possible(actor, verb, target);
        self.cache.borrow_mut().insert(key, d.clone());
        d
    }

    /// Whether `by` may do this directly in world `now`. `stack` holds the enclosing invocations,
    /// the acting one last.
    /// For an introduction `grown` is the world with the newcomer. Without it the answer is whether some first
    /// facts would do.
    pub fn allows(
        &self,
        s: &System<'m>,
        by: &Active,
        action: &Action,
        now: &World,
        grown: Option<&World>,
        stack: &[Active],
    ) -> bool {
        let one;
        let called;
        let (verb, target, args): (Verb, Target, &[Val]) = match action {
            Action::Change(r, args) => (Verb::Changes, Target::Relation(*r), args),
            Action::Create(a) => {
                one = [Val::Atom(*a)];
                (Verb::Creates, Target::New(s.l.type_of(*a)), &one)
            }
            Action::Invoke(i) => {
                called = i.receiver.map(Val::Atom).into_iter().chain(i.args.iter().copied()).collect::<Vec<_>>();
                (Verb::Invokes, target_of(i), &called)
            }
            Action::Generate(e, args) => (Verb::Generates, Target::Effect(*e), args),
        };
        match self.decision(by.invocation.actor, verb, target) {
            Decision::Always => true,
            Decision::Never => false,
            Decision::When(c) => {
                let about = grown.is_none() && asks_newborn(&c);
                about || Site { s, by, args, now, grown, stack }.cond(&c)
            }
        }
    }

    /// Whether the object on which an unknown method runs can matter to any policy.
    pub fn receiver_matters(&self, o: OwnerId) -> bool {
        fn part(c: &Cond, p: Part) -> bool {
            match c {
                Cond::All(x) | Cond::Any(x) => x.iter().any(|c| part(c, p)),
                Cond::Not(c) => part(c, p),
                Cond::Match(m) => m.bindings.iter().any(|b| b.1 == p) || tests(&m.tests, p),
            }
        }
        fn tests(t: &[Test], p: Part) -> bool {
            t.iter().any(|t| match t {
                Test::Is(x, _) | Test::HasType(x, _) => *x == p,
                Test::Not(t) => tests(t, p),
                _ => false,
            })
        }
        let depends =
            |actor, verb, target, p| matches!(self.decision(actor, verb, target), Decision::When(c) if part(&c, p));
        let verbs = [Verb::Changes, Verb::Creates, Verb::Invokes, Verb::Generates];
        verbs.into_iter().any(|v| self.a.targets(v).into_iter().any(|t| depends(Actor::Unknown(o), v, t, Part::Actor)))
            || self.a.actors().into_iter().any(|a| depends(a, Verb::Invokes, Target::Unknown(o), Part::Arg(0)))
    }
}

/// One action with everything a condition may ask about.
struct Site<'a, 'm> {
    s: &'a System<'m>,
    by: &'a Active,
    args: &'a [Val],
    now: &'a World,
    grown: Option<&'a World>,
    stack: &'a [Active],
}

/// Some rule is about the object to be introduced.
fn asks_newborn(c: &Cond) -> bool {
    match c {
        Cond::All(x) | Cond::Any(x) => x.iter().any(asks_newborn),
        Cond::Not(c) => asks_newborn(c),
        Cond::Match(m) => m.newborn,
    }
}

impl Site<'_, '_> {
    fn part(&self, p: Part) -> Option<Val> {
        match p {
            Part::Actor => self.by.invocation.receiver.map(Val::Atom),
            Part::ActorArg(i) => self.by.invocation.args.get(i).copied(),
            Part::Arg(i) => self.args.get(i).copied(),
        }
    }

    fn cond(&self, c: &Cond) -> bool {
        match c {
            Cond::All(x) => x.iter().all(|c| self.cond(c)),
            Cond::Any(x) => x.iter().any(|c| self.cond(c)),
            Cond::Not(c) => !self.cond(c),
            Cond::Match(m) => self.matches(m),
        }
    }

    fn matches(&self, m: &Match) -> bool {
        let mut env = Env::default();
        for (v, p) in &m.bindings {
            let Some(x) = self.part(*p) else { return false };
            env.0.push((*v, x));
        }
        self.some(m, &m.free, &mut env)
    }

    fn some(&self, m: &Match, free: &[VarId], env: &mut Env) -> bool {
        let Some((v, rest)) = free.split_first() else { return self.tests(m, &m.tests, env) };
        // Parameters of an enclosing invocation keep their values even when a new object was
        // passed that was not live at its entry, so the current world is the right domain.
        let domain = self.s.l.live_domain(&self.s.m.var(*v).ty, self.now);
        domain.into_iter().any(|x| env.with(*v, x, |env| self.some(m, rest, env)))
    }

    /// A test without a value counts as false.
    fn tests(&self, m: &Match, tests: &[Test], env: &mut Env) -> bool {
        tests.iter().all(|t| match t {
            Test::Is(p, e) => {
                let world = if m.at_entry { &self.by.entry } else { self.now };
                self.part(*p).is_some_and(|x| self.s.eval(e, &At::world(*world), env) == Ok(x))
            }
            Test::HasType(p, t) => self.part(*p).is_some_and(|x| self.s.l.fits(x, &Ty::Named(*t))),
            Test::Holds(e) => {
                let world = if m.newborn { self.grown.unwrap_or(self.now) } else { self.now };
                self.s.holds(e, &At::world(*world), env) == Ok(true)
            }
            Test::Not(inner) => !self.tests(m, inner, env),
            Test::During(slot) => self.stack.iter().any(|a| {
                let runs = matches!(a.invocation.actor, Actor::Method(id) if self.s.m.method(id).slot == *slot);
                runs && own_env(self.s.m, &a.invocation).0.iter().all(|(v, x)| env.get(*v).is_none_or(|y| y == *x))
            }),
        })
    }
}

// ---- Patterns ----

impl<'m> System<'m> {
    fn is(&self, e: &Expr, v: Val, at: &At, env: &mut Env) -> bool {
        self.eval(e, at, env) == Ok(v)
    }

    fn args_match(&self, patterns: &[Arg], args: &[Val], at: &At, env: &mut Env) -> bool {
        patterns.iter().zip(args).all(|(p, v)| match p {
            Arg::Any => true,
            Arg::Is(e) => self.is(e, *v, at, env),
        })
    }

    fn scope_of(&self, a: Atom) -> OwnerId {
        self.m.entity(self.l.type_of(a)).expect("objects are entities").scope
    }

    /// Whether a declaration lies in the model that a pattern names, or in the one that implements it. A
    /// bound role keeps its own members (D98).
    fn lies_in(&self, x: OwnerId, o: OwnerId, p: &Pattern) -> bool {
        self.m.is_within(x, o)
            || p.role.is_some_and(|r| !matches!(self.m.owner(r).kind, OwnerKind::Entity(_)) && self.m.is_within(x, r))
    }

    pub fn matches_invocation(&self, p: &Pattern, i: &Invocation, at: &At, env: &mut Env) -> bool {
        let m = self.m;
        let method = match i.actor {
            Actor::Method(id) => Some(m.method(id)),
            Actor::Unknown(_) => None,
            Actor::External => return matches!(p.kind, PatternKind::Any | PatternKind::Environment),
        };
        let receiver = i.receiver.map(Val::Atom);
        // The type whose method it is, for static methods as well.
        let family = |t: TypeId| match (i.receiver, method, i.actor) {
            (Some(a), ..) => m.is_subtype(self.l.type_of(a), t),
            // A static action is one action for all the types that inherit it.
            (None, Some(x), _) => {
                let mut same = m.slot(x.slot).implementations.iter().map(|y| m.method(*y));
                let of = |x: &Method| x.ty.is_some_and(|x| m.is_subtype(x, t));
                of(x) || same.any(|y| y.declaration == x.declaration && of(y))
            }
            (None, None, Actor::Unknown(o)) => {
                matches!(m.owner(o).kind, OwnerKind::Entity(x) if m.is_subtype(x, t) || m.is_subtype(t, x))
            }
            _ => false,
        };
        match &p.kind {
            PatternKind::Any => true,
            PatternKind::Receiver(v) => receiver.is_some() && env.get(*v) == receiver,
            PatternKind::ReceiverMembers(e) => receiver.is_some_and(|r| self.is(e, r, at, env)),
            PatternKind::Owner(o) | PatternKind::Members(o) => match (m.owner(*o).kind, method, i.actor) {
                (OwnerKind::Entity(t), ..) => family(t),
                // Declared there, or done by an object of the model (D95).
                (_, Some(x), _) if self.lies_in(x.declared_by, *o, p) => true,
                (_, None, Actor::Unknown(of)) if self.lies_in(of, *o, p) => true,
                _ => i.receiver.is_some_and(|a| self.lies_in(self.scope_of(a), *o, p)),
            },
            PatternKind::Method { slot, within, receiver: r, args } => {
                method.is_some_and(|x| x.slot == *slot)
                    && within.is_none_or(family)
                    && r.as_ref().is_none_or(|e| receiver.is_none_or(|r| self.is(e, r, at, env)))
                    && self.args_match(args.as_deref().unwrap_or(&[]), &i.args, at, env)
            }
            PatternKind::Variable(v) => match (env.get(*v), i.actor) {
                (Some(Val::Method(x, on)), Actor::Method(id)) => id.0 == x && (on.is_none() || on == i.receiver),
                _ => false,
            },
            PatternKind::Relation { .. }
            | PatternKind::Effect { .. }
            | PatternKind::Environment
            | PatternKind::Inactive => false,
        }
    }

    pub fn matches_effect(&self, p: &Pattern, effect: EffectId, payload: &[Val], at: &At, env: &mut Env) -> bool {
        match &p.kind {
            PatternKind::Any => true,
            PatternKind::Effect { effect: e, args } => {
                *e == effect && self.args_match(args.as_deref().unwrap_or(&[]), payload, at, env)
            }
            PatternKind::Owner(o) | PatternKind::Members(o) => self.lies_in(self.m.effect(effect).owner, *o, p),
            _ => false,
        }
    }

    fn matches_change(&self, p: &Pattern, r: RelId, args: &[Val], at: &At, env: &mut Env) -> bool {
        let m = self.m;
        let relation = m.relation(r);
        let receiver = matches!(relation.scope, RelationScope::Instance | RelationScope::Participant).then(|| args[0]);
        let of_type = |t: TypeId| match receiver {
            Some(v) => self.l.fits(v, &Ty::Named(t)),
            None => {
                matches!(m.owner(relation.owner).kind, OwnerKind::Entity(o) if m.is_subtype(o, t) || m.is_subtype(t, o))
            }
        };
        match &p.kind {
            PatternKind::Any => true,
            PatternKind::Receiver(v) => receiver.is_some() && env.get(*v) == receiver,
            PatternKind::ReceiverMembers(e) => receiver.is_some_and(|x| self.is(e, x, at, env)),
            PatternKind::Owner(o) | PatternKind::Members(o) => match m.owner(*o).kind {
                OwnerKind::Entity(t) => of_type(t),
                _ => m.is_within(relation.owner, *o),
            },
            PatternKind::Relation { relation: named, within, args: a } => {
                self.denotes(*named, r, args) && within.is_none_or(of_type) && self.args_match(a, args, at, env)
            }
            _ => false,
        }
    }

    /// A name for a relation, possibly abstract, means this stored relation on these arguments.
    pub fn denotes(&self, named: RelId, stored: RelId, args: &[Val]) -> bool {
        let realized = |a: &Val| matches!(a, Val::Atom(a) if self.m.realization(named, self.l.type_of(*a)) == stored);
        named == stored
            || (matches!(self.m.relation(named).definition, Definition::Abstract) && args.first().is_some_and(realized))
    }

    /// Whether the target of a rule covers the action.
    /// Whether a pattern of a contract clause selects a call or an attempt of an effect.
    pub fn pattern_selects(&self, p: &Pattern, action: &Action, at: &At, env: &mut Env) -> bool {
        match action {
            Action::Invoke(i) => self.matches_invocation(p, i, at, env),
            Action::Generate(e, args) => self.matches_effect(p, *e, args, at, env),
            _ => false,
        }
    }

    pub fn selects(&self, sel: &Selector, action: &Action, at: &At, env: &mut Env) -> bool {
        let mut one = |p: &Pattern| match action {
            Action::Change(r, args) => self.matches_change(p, *r, args, at, env),
            Action::Create(a) => {
                let t = self.l.type_of(*a);
                match &p.kind {
                    PatternKind::Any => true,
                    PatternKind::Owner(o) | PatternKind::Members(o) => match self.m.owner(*o).kind {
                        OwnerKind::Entity(w) => self.m.is_subtype(t, w),
                        _ => self.lies_in(self.scope_of(*a), *o, p),
                    },
                    PatternKind::Receiver(v) => self.l.fits(Val::Atom(*a), &self.m.var(*v).ty),
                    _ => false,
                }
            }
            Action::Invoke(i) => self.matches_invocation(p, i, at, env),
            Action::Generate(e, args) => self.matches_effect(p, *e, args, at, env),
        };
        one(&sel.pattern) && !sel.except.iter().any(one)
    }
}

pub fn verb_of(a: &Action) -> Verb {
    match a {
        Action::Change(..) => Verb::Changes,
        Action::Create(_) => Verb::Creates,
        Action::Invoke(_) => Verb::Invokes,
        Action::Generate(..) => Verb::Generates,
    }
}
