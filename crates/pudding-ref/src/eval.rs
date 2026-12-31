//! Direct evaluation of Core formulas over concrete worlds.
//!
//! Truth is three-valued. A singular `given` without exactly one match has no value; whatever
//! depends on it has none either, unless the rest of the formula settles the answer whatever the
//! value might be (`false and ?` is false). Nothing is guessed.

use crate::behavior::Explored;
use crate::layout::*;
use pudding_sema::core::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Undef {
    /// Not exactly one match.
    Given(GivenId),
    /// `old` at the start of a history.
    NoPrevious,
    /// A call that has not returned yet.
    Unbound(VarId),
    /// No definition covers the receiver.
    NoDefinition(RelId),
    /// A behavioral formula where no histories are available.
    NoHistories,
}

pub type Value = Result<Val, Undef>;
pub type Truth = Result<bool, Undef>;

/// The point of a history at which a formula is read.
#[derive(Clone, Copy)]
pub struct At<'a> {
    pub cur: World,
    /// Entry of the invocation, or the preceding committed world.
    pub pre: Option<World>,
    pub first: bool,
    /// Deliveries of the incoming step, see [`System::delivery`].
    pub delivered: u128,
    /// The world of the attempt being checked, for [`CURRENT_EVENT`].
    pub event: Option<World>,
    pub explored: Option<&'a Explored>,
}

/// The attempt an event goal is being checked for, before it is recorded.
pub const CURRENT_EVENT: u32 = u32::MAX;

impl At<'_> {
    pub fn world(cur: World) -> At<'static> {
        At { cur, pre: None, first: false, delivered: 0, event: None, explored: None }
    }
    pub fn pair(pre: World, cur: World) -> At<'static> {
        At { pre: Some(pre), ..At::world(cur) }
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Env(pub Vec<(VarId, Val)>);

impl Env {
    pub fn get(&self, v: VarId) -> Option<Val> {
        self.0.iter().rev().find(|x| x.0 == v).map(|x| x.1)
    }
    pub fn with<T>(&mut self, v: VarId, x: Val, f: impl FnOnce(&mut Env) -> T) -> T {
        self.0.push((v, x));
        let out = f(self);
        self.0.pop();
        out
    }
}

/// The fixed parts of an analysis: the model, its scope and which deliveries are recorded.
pub struct System<'m> {
    pub m: &'m Model,
    pub l: Layout<'m>,
    /// Payloads that some formula asks about with `generated`.
    pub watched: u128,
    /// Those among them whose delivery decides whether an action keeps its guarantees.
    pub promised: u128,
    /// `(payload, receiver)` pairs for local claims, numbered after the payloads.
    pub local: Vec<(usize, Atom)>,
}

pub fn truth(v: Value) -> Truth {
    v.map(|v| matches!(v, Val::Bool(true)))
}

fn not(t: Truth) -> Truth {
    t.map(|b| !b)
}

/// Strong Kleene conjunction (`stop == false`) or disjunction (`stop == true`).
pub fn fold(items: impl IntoIterator<Item = Truth>, stop: bool) -> Truth {
    let mut unknown = None;
    for t in items {
        match t {
            Ok(b) if b == stop => return Ok(stop),
            Ok(_) => {}
            Err(u) => unknown = unknown.or(Some(u)),
        }
    }
    unknown.map_or(Ok(!stop), Err)
}

/// The variable occurs. Variables are bound once in a model, so an outer one is not hidden inside.
fn names(e: &Expr, v: VarId) -> bool {
    let mut found = matches!(e.kind, ExprKind::Var(x) if x == v);
    e.for_each_child(&mut |c| found = found || names(c, v));
    found
}

/// Exactly one is true.
fn unique(items: impl IntoIterator<Item = Truth>) -> Truth {
    let (mut found, mut unknown) = (0, None);
    for t in items {
        match t {
            Ok(b) => found += usize::from(b),
            Err(u) => unknown = Some(u),
        }
        if found > 1 {
            return Ok(false);
        }
    }
    unknown.map_or(Ok(found == 1), Err)
}

pub fn quantify(q: Quantifier, items: impl IntoIterator<Item = Truth>) -> Truth {
    match q {
        Quantifier::All => fold(items, false),
        Quantifier::Some => fold(items, true),
        Quantifier::Unique => unique(items),
    }
}

impl<'m> System<'m> {
    /// The bit of `generated E(payload)`, for a local claim on the receiver.
    pub fn delivery(&self, payload: usize, receiver: Option<Atom>) -> u128 {
        match receiver {
            None => 1 << payload,
            Some(r) => {
                self.local.iter().position(|x| *x == (payload, r)).map_or(0, |i| 1 << (self.l.payloads.len() + i))
            }
        }
    }

    pub fn holds(&self, e: &Expr, at: &At, env: &mut Env) -> Truth {
        truth(self.eval(e, at, env))
    }

    pub fn eval(&self, e: &Expr, at: &At, env: &mut Env) -> Value {
        let l = &self.l;
        let b = |t: Truth| t.map(Val::Bool);
        match &e.kind {
            ExprKind::Bool(x) => Ok(Val::Bool(*x)),
            ExprKind::Variant(t, i) => {
                let is = |a: &(AtomKind, TypeId)| a.1 == *t && matches!(a.0, AtomKind::Variant(j) if j == *i);
                Ok(Val::Atom(l.atoms.iter().position(is).expect("every variant is an atom") as Atom))
            }
            ExprKind::Participant(t) => {
                let is = |a: &(AtomKind, TypeId)| a.1 == *t && matches!(a.0, AtomKind::Participant);
                Ok(Val::Atom(l.atoms.iter().position(is).expect("every participant is an atom") as Atom))
            }
            ExprKind::Var(v) => env.get(*v).ok_or(Undef::Unbound(*v)),
            ExprKind::Read(r, args) => {
                let args = args.iter().map(|a| self.eval(a, at, env)).collect::<Result<Vec<_>, _>>()?;
                b(self.read(*r, &args, at))
            }
            ExprKind::Given(g, receiver) => {
                let receiver = receiver.as_ref().map(|r| self.eval(r, at, env)).transpose()?;
                self.given(*g, receiver, at)
            }
            ExprKind::First => Ok(Val::Bool(at.first)),
            ExprKind::Empty => Ok(Val::Bool(at.cur.live == 0)),
            ExprKind::Exists(t) => Ok(Val::Bool(l.members[t.index()] & l.live_atoms(&at.cur) != 0)),
            ExprKind::Not(x) => b(not(self.holds(x, at, env))),
            ExprKind::And(items) => b(fold(items.iter().map(|x| self.holds(x, at, env)), false)),
            ExprKind::Or(items) => b(fold(items.iter().map(|x| self.holds(x, at, env)), true)),
            ExprKind::Implies(p, q) => {
                let p = not(self.holds(p, at, env));
                if p == Ok(true) {
                    return Ok(Val::Bool(true));
                }
                b(fold([p, self.holds(q, at, env)], true))
            }
            ExprKind::Eq(x, y) => Ok(Val::Bool(self.eval(x, at, env)? == self.eval(y, at, env)?)),
            ExprKind::Contains(s, x) => match (self.eval(s, at, env)?, self.eval(x, at, env)?) {
                (Val::Set(s), Val::Atom(a)) => Ok(Val::Bool(s >> a & 1 == 1)),
                other => unreachable!("checked types: {other:?}"),
            },
            ExprKind::Collect { element, filter } => {
                let mut out = 0;
                for v in l.live_domain(&self.m.var(*element).ty, &at.cur) {
                    let Val::Atom(a) = v else { unreachable!("sets hold atoms") };
                    if env.with(*element, v, |env| self.holds(filter, at, env))? {
                        out |= 1 << a;
                    }
                }
                Ok(Val::Set(out))
            }
            ExprKind::Quantified(q, v, body) => {
                let domain = l.live_domain(&self.m.var(*v).ty, &at.cur);
                b(quantify(*q, domain.into_iter().map(|x| env.with(*v, x, |env| self.holds(body, at, env)))))
            }
            ExprKind::Old(x) => {
                let pre = at.pre.ok_or(Undef::NoPrevious)?;
                self.eval(x, &At { cur: pre, pre: None, first: false, delivered: 0, ..*at }, env)
            }
            ExprKind::New(x) => {
                let v = self.eval(x, at, env)?;
                Ok(Val::Bool(at.pre.is_some_and(|pre| l.is_live(v, &at.cur) && !l.is_live(v, &pre))))
            }
            // At the start nothing has been crossed. Later a crossing compares the same participants at
            // both ends, so an identity in the environment that the predicate names and that is missing
            // from either world settles the answer.
            ExprKind::Enters(p) | ExprKind::Leaves(p) => {
                let Some(pre) = at.pre else { return Ok(Val::Bool(false)) };
                let missing = |x: Val| matches!(x, Val::Atom(_)) && !(l.is_live(x, &pre) && l.is_live(x, &at.cur));
                if env.0.iter().any(|(v, x)| missing(*x) && names(p, *v)) {
                    return Ok(Val::Bool(false));
                }
                let before = self.holds(p, &At { cur: pre, pre: None, first: false, delivered: 0, ..*at }, env);
                let now = self.holds(p, at, env);
                b(match e.kind {
                    ExprKind::Enters(_) => fold([not(before), now], false),
                    _ => fold([before, not(now)], false),
                })
            }
            ExprKind::Generated { effect, args, local } => {
                let args = args.iter().map(|a| self.eval(a, at, env)).collect::<Result<Vec<_>, _>>()?;
                let local = local.as_ref().map(|r| self.eval(r, at, env)).transpose()?;
                let receiver = local.map(|v| match v {
                    Val::Atom(a) => a,
                    other => unreachable!("receivers are objects: {other:?}"),
                });
                let bit = l.payload(*effect, &args).map_or(0, |p| self.delivery(p, receiver));
                Ok(Val::Bool(at.delivered & bit != 0))
            }
            ExprKind::At(side, v, body) => {
                let world = match env.get(*v).ok_or(Undef::Unbound(*v))? {
                    // Nothing changes at an attempt itself, so both sides show the same world.
                    Val::Event(CURRENT_EVENT) => At::world(at.event.expect("an attempt is being checked")),
                    Val::Event(i) => At::world(at.explored.ok_or(Undef::NoHistories)?.events[i as usize].world),
                    Val::Step(i) => {
                        let x = at.explored.ok_or(Undef::NoHistories)?;
                        let (pre, post, delivered) = if i >= crate::behavior::PARTS {
                            let p = &x.parts[(i - crate::behavior::PARTS) as usize];
                            (p.entry, p.exit, p.delivered)
                        } else {
                            let s = &x.steps[i as usize];
                            (s.pre, s.post, s.delivered)
                        };
                        match side {
                            Side::Before => At::world(pre),
                            Side::After => At { delivered, ..At::pair(pre, post) },
                        }
                    }
                    other => unreachable!("checked types: {other:?}"),
                };
                self.eval(body, &At { event: at.event, explored: at.explored, ..world }, env)
            }
            ExprKind::Temporal(..)
            | ExprKind::ForStep { .. }
            | ExprKind::ForEvent { .. }
            | ExprKind::ForMethod { .. }
            | ExprKind::Invokes(..) => b(self.behavior(e, at, env)),
        }
    }

    /// The truth value of a tuple. Tuples with a dead or ill-typed member are false.
    pub fn read(&self, r: RelId, args: &[Val], at: &At) -> Truth {
        let l = &self.l;
        let mut r = r;
        if let (Definition::Abstract, Some(Val::Atom(a))) = (&self.m.relation(r).definition, args.first()) {
            if matches!(self.m.relation(r).scope, RelationScope::Instance | RelationScope::Participant) {
                r = self.m.realization(r, l.type_of(*a));
            }
        }
        let relation = self.m.relation(r);
        if !args.iter().zip(&relation.params).all(|(v, ty)| l.is_live(*v, &at.cur) && l.fits(*v, ty)) {
            return Ok(false);
        }
        let Definition::Derived(cases) = &relation.definition else {
            return Ok(l.cell(r, args).is_some_and(|c| at.cur.cells >> c & 1 == 1));
        };
        let receiver = match relation.scope {
            RelationScope::Instance | RelationScope::Participant => args.first(),
            _ => None,
        };
        let case = cases.iter().find(|c| self.speaks_for(&c.covers, receiver)).ok_or(Undef::NoDefinition(r))?;
        let mut env = Env(case.params.iter().copied().zip(args.iter().copied()).collect());
        self.holds(&case.body, at, &mut env)
    }

    fn speaks_for(&self, c: &Covers, receiver: Option<&Val>) -> bool {
        match receiver {
            Some(Val::Atom(a)) => self.l.covered(c, *a),
            _ => true,
        }
    }

    fn given(&self, g: GivenId, receiver: Option<Val>, at: &At) -> Value {
        let given = self.m.given(g);
        let Some(case) = given.cases.iter().find(|c| self.speaks_for(&c.covers, receiver.as_ref())) else {
            return Err(Undef::Given(g));
        };
        let mut env = Env(case.receiver.into_iter().zip(receiver).collect());
        let mut found = None;
        for v in self.l.live_domain(&given.ty, &at.cur) {
            if env.with(case.element, v, |env| self.holds(&case.filter, at, env))? && found.replace(v).is_some() {
                return Err(Undef::Given(g));
            }
        }
        found.ok_or(Undef::Given(g))
    }

    /// Evaluate a claim for all its binders. `Err` carries no binding: some instance is undefined
    /// and none is false.
    pub fn claim(&self, c: &Claim, at: &At) -> Result<Option<Env>, Undef> {
        let mut unknown = None;
        for mut env in self.instances(&c.binders, &c.covers, &at.cur) {
            match self.holds(&c.formula, at, &mut env) {
                Ok(true) => {}
                Ok(false) => return Ok(Some(env)),
                Err(u) => unknown = Some(u),
            }
        }
        unknown.map_or(Ok(None), Err)
    }

    /// Live values of a claim's binders.
    pub fn instances(&self, binders: &[VarId], covers: &Covers, w: &World) -> Vec<Env> {
        let mut out = vec![Env::default()];
        for (i, v) in binders.iter().enumerate() {
            let var = self.m.var(*v);
            let mut domain = self.l.live_domain(&var.ty, w);
            if i == 0 && var.role == VarRole::Receiver && *covers != Covers::default() {
                domain.retain(|x| self.speaks_for(covers, Some(x)));
            }
            out = out.iter().flat_map(|e| domain.iter().map(move |x| Env([&e.0[..], &[(*v, *x)]].concat()))).collect();
        }
        out
    }

    /// Live argument tuples of a relation.
    pub fn instances_of(&self, r: &Relation, w: &World) -> Vec<Vec<Val>> {
        r.params.iter().fold(vec![vec![]], |all, p| {
            let d = self.l.live_domain(p, w);
            all.iter().flat_map(|a| d.iter().map(move |v| [&a[..], &[*v]].concat())).collect()
        })
    }

    pub fn undef_text(&self, u: Undef) -> String {
        match u {
            Undef::Given(g) => format!("`{}` does not have exactly one match", self.m.given(g).path),
            Undef::NoPrevious => "`old` at the start of a history".into(),
            Undef::Unbound(v) => format!("`{}` has no value yet", self.m.var(v).name),
            Undef::NoDefinition(r) => format!("no definition of `{}` covers the receiver", self.m.relation(r).path),
            Undef::NoHistories => "a behavioral formula needs histories".into(),
        }
    }
}
