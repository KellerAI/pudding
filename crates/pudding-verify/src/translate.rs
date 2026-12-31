//! From Core expressions to terms, for either encoding.

use crate::encode::*;
use crate::layout::{Class, Layout};
use pudding_sema::core::*;
use pudding_smt::{Quantifier as Q, Term};
use std::cell::Cell;
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Debug)]
pub enum Val {
    Bool(Term),
    Obj(Obj),
    Set(Set),
}

/// What the current world is compared with.
#[derive(Clone, Debug)]
pub enum Past {
    /// The world is `s₀`: `first` holds, nothing is new, nothing was delivered, no predicate has
    /// just changed. `old` has no meaning.
    Start,
    /// The entry of an invocation or the preceding committed world.
    Step(World),
    /// Any committed world. The term is the value of `first`; the preceding world is not known.
    Unknown(Term),
    /// A world outside any history, such as an observed snapshot or the inside of `old`.
    None,
}

/// The operands of an operator, or the first that decides it. `!first and old(…)` says something
/// about a start, although there is no old world.
fn unless(operands: impl IntoIterator<Item = Res<Term>>, decides: impl Fn(&Term) -> bool) -> Res<Vec<Term>> {
    let (mut out, mut lost) = (vec![], None);
    for t in operands {
        match t {
            Ok(t) if decides(&t) => return Ok(vec![t]),
            Ok(t) => out.push(t),
            Err(why @ Blocked::Construct { .. }) => lost = lost.or(Some(why)),
            Err(why) => return Err(why),
        }
    }
    lost.map_or(Ok(out), Err)
}

/// How to read a singular `given`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Binding {
    /// Its uniqueness is not established, so nothing may depend on it.
    #[default]
    Barred,
    /// There is exactly one match (in U, an axiom must say so).
    Established,
    /// U only: the one match, or undefined if there is not exactly one. B always reads it so. Needs
    /// [`Translator::binding_definition`].
    Exact,
    /// U only: any value at all. What is proved this way needs no binding.
    Arbitrary,
}

/// Meaning of the constructs that need more than worlds: `generated`, temporal prefixes, step,
/// event and method quantifiers, `before`/`after` and relational `invokes`.
pub trait Occurrences {
    fn formula(&self, tr: &Translator, e: &Expr, env: &Env) -> Res<Val>;
}

/// Supplies none of them.
pub struct NoOccurrences;

impl Occurrences for NoOccurrences {
    fn formula(&self, _: &Translator, e: &Expr, _: &Env) -> Res<Val> {
        Err(Blocked::Construct { word: construct(e), span: e.span })
    }
}

/// Whose crossing `enters` and `leaves` speak of: the variables that the predicate takes from around
/// it. Whom it ranges over itself is not fixed, so `enters(some Job)` can be true of a birth.
pub(crate) fn participants(predicate: &Expr) -> BTreeSet<VarId> {
    let (mut used, mut own) = (BTreeSet::new(), BTreeSet::new());
    predicate.walk(&mut |e| match &e.kind {
        ExprKind::Var(v) => {
            used.insert(*v);
        }
        ExprKind::Quantified(_, v, _) | ExprKind::Collect { element: v, .. } => {
            own.insert(*v);
        }
        _ => {}
    });
    &used - &own
}

/// Everything a formula is relative to.
#[derive(Clone)]
pub struct Env<'a> {
    pub world: World,
    pub past: Past,
    pub vars: HashMap<VarId, Val>,
    pub givens: &'a HashMap<GivenId, Binding>,
    pub occurrences: &'a dyn Occurrences,
}

impl<'a> Env<'a> {
    pub fn new(world: World, past: Past, givens: &'a HashMap<GivenId, Binding>) -> Env<'a> {
        Env { world, past, vars: HashMap::new(), givens, occurrences: &NoOccurrences }
    }
    pub fn with(&self, v: VarId, value: Val) -> Env<'a> {
        let mut env = self.clone();
        env.vars.insert(v, value);
        env
    }
    pub fn with_obj(&self, v: VarId, x: Obj) -> Env<'a> {
        self.with(v, Val::Obj(x))
    }
    /// The same bindings in another world, observed on its own.
    pub fn alone(&self, world: World) -> Env<'a> {
        Env { world, past: Past::None, ..self.clone() }
    }
}

pub struct Translator<'e> {
    pub enc: &'e dyn Encoding,
    layout: Layout<'e>,
    /// Expressions around the current one, and translated since the outermost.
    work: Cell<(u32, u64)>,
}

/// Expressions in one formula with every definition written out where it is used, and nodes of the
/// result.
const MOST_WORK: u64 = 300_000;
const MOST_NODES: u64 = 3_000_000;

impl<'e> Translator<'e> {
    pub fn new(enc: &'e dyn Encoding) -> Translator<'e> {
        Translator { enc, layout: enc.layout(), work: Cell::default() }
    }

    fn m(&self) -> &'e Model {
        self.layout.m
    }

    pub fn formula(&self, e: &Expr, env: &Env) -> Res<Term> {
        match self.value(e, env)? {
            Val::Bool(t) => Ok(t),
            other => Err(Blocked::Internal(format!("not a formula: {other:?}"))),
        }
    }

    pub fn object(&self, e: &Expr, env: &Env) -> Res<Obj> {
        match self.value(e, env)? {
            Val::Obj(x) => Ok(x),
            other => Err(Blocked::Internal(format!("not an object: {other:?}"))),
        }
    }

    pub fn value(&self, e: &Expr, env: &Env) -> Res<Val> {
        let (depth, work) = self.work.get();
        let work = if depth == 0 { 1 } else { work + 1 };
        if work > MOST_WORK {
            return Err(Blocked::Large(None));
        }
        self.work.set((depth + 1, work));
        let out = self.translate(e, env);
        self.work.set((depth, self.work.get().1));
        match out {
            Ok(Val::Bool(t)) if t.size() > MOST_NODES => Err(Blocked::Large(None)),
            other => other,
        }
    }

    fn translate(&self, e: &Expr, env: &Env) -> Res<Val> {
        let formula = |e: &Expr| self.formula(e, env);
        Ok(Val::Bool(match &e.kind {
            ExprKind::Bool(b) => Term::bool(*b),
            ExprKind::Variant(t, i) => return Ok(Val::Obj(self.enc.element(Elem::Variant(*t, *i)))),
            ExprKind::Participant(t) => return Ok(Val::Obj(self.enc.element(Elem::Object(Class::Exact(*t), 0)))),
            ExprKind::Var(v) => {
                let bound = env.vars.get(v).cloned();
                return bound.ok_or_else(|| Blocked::Internal(format!("`{}` is not bound", self.m().var(*v).name)));
            }
            ExprKind::Read(r, args) => {
                let objects = args.iter().map(|a| self.object(a, env)).collect::<Res<Vec<Obj>>>()?;
                let receiver = args.first().and_then(|a| entity_type(self.m(), &a.ty));
                self.read(*r, &objects, receiver, env)?
            }
            ExprKind::Given(g, receiver) => return self.given(*g, receiver.as_deref(), env).map(Val::Obj),
            ExprKind::First => match &env.past {
                Past::Start => Term::tru(),
                Past::Step(_) => Term::fals(),
                Past::Unknown(first) => first.clone(),
                Past::None => return Err(Blocked::Construct { word: "first", span: e.span }),
            },
            ExprKind::Empty => {
                let ordinary = self.layout.families().into_iter().filter(|f| !self.layout.is_finite(*f));
                let some = ordinary.map(|f| self.exists(f, env)).collect::<Res<Vec<_>>>()?;
                Term::not(Term::or(some))
            }
            ExprKind::Exists(t) => self.exists(*t, env)?,
            ExprKind::Not(a) => Term::not(formula(a)?),
            ExprKind::And(items) => Term::and(unless(items.iter().map(formula), Term::is_false)?),
            ExprKind::Or(items) => Term::or(unless(items.iter().map(formula), Term::is_true)?),
            ExprKind::Implies(a, b) => {
                let parts = unless([formula(a).map(Term::not), formula(b)], Term::is_true)?;
                Term::or(parts)
            }
            ExprKind::Eq(a, b) => match (self.value(a, env)?, self.value(b, env)?) {
                (Val::Bool(a), Val::Bool(b)) => Term::iff(a, b),
                (Val::Obj(a), Val::Obj(b)) => self.enc.same(&a, &b),
                (Val::Set(a), Val::Set(b)) => self.enc.same_set(&a, &b),
                (a, b) => return Err(Blocked::Internal(format!("comparing {a:?} with {b:?}"))),
            },
            ExprKind::Contains(set, x) => match self.value(set, env)? {
                Val::Set(s) => self.enc.member(&s, &self.object(x, env)?),
                other => return Err(Blocked::Internal(format!("not a set: {other:?}"))),
            },
            ExprKind::Collect { element, filter } => {
                let domain = Domain::Type(self.m().var(*element).ty.clone());
                let set =
                    self.enc.collect(&domain, env.world, &mut |x| self.formula(filter, &env.with_obj(*element, x)))?;
                return Ok(Val::Set(set));
            }
            ExprKind::Quantified(q, v, body) => {
                let domain = Domain::Type(self.m().var(*v).ty.clone());
                let inner = &mut |x| self.formula(body, &env.with_obj(*v, x));
                match q {
                    Quantifier::All => self.enc.each(Q::Forall, &domain, env.world, inner)?,
                    Quantifier::Some => self.enc.each(Q::Exists, &domain, env.world, inner)?,
                    Quantifier::Unique => self.enc.unique(&domain, env.world, inner)?,
                }
            }
            ExprKind::Old(a) => match &env.past {
                Past::Step(entry) => return self.value(a, &env.alone(*entry)),
                _ => return Err(Blocked::Construct { word: "old", span: e.span }),
            },
            ExprKind::New(a) => {
                let x = self.object(a, env)?;
                match &env.past {
                    Past::Start => Term::fals(),
                    Past::Step(entry) => {
                        Term::and([self.enc.live(env.world, &x), Term::not(self.enc.live(*entry, &x))])
                    }
                    _ => return Err(Blocked::Construct { word: "new", span: e.span }),
                }
            }
            ExprKind::Enters(a) | ExprKind::Leaves(a) => match &env.past {
                Past::Start => Term::fals(),
                Past::Step(entry) => {
                    let (before, now) = (self.formula(a, &env.alone(*entry))?, formula(a)?);
                    // Somebody who was not there has not crossed anything (D55).
                    let both = participants(a).into_iter().filter_map(|v| match env.vars.get(&v) {
                        Some(Val::Obj(x)) => Some(Term::and([self.enc.live(*entry, x), self.enc.live(env.world, x)])),
                        _ => None,
                    });
                    let mut all: Vec<Term> = both.collect();
                    all.extend(match e.kind {
                        ExprKind::Enters(_) => [Term::not(before), now],
                        _ => [before, Term::not(now)],
                    });
                    Term::and(all)
                }
                _ => return Err(Blocked::Construct { word: construct(e), span: e.span }),
            },
            ExprKind::Generated { .. } if matches!(env.past, Past::Start) => Term::fals(),
            ExprKind::Generated { .. }
            | ExprKind::Temporal(..)
            | ExprKind::ForStep { .. }
            | ExprKind::ForEvent { .. }
            | ExprKind::ForMethod { .. }
            | ExprKind::At(..)
            | ExprKind::Invokes(..) => return env.occurrences.formula(self, e, env),
        }))
    }

    fn exists(&self, t: TypeId, env: &Env) -> Res<Term> {
        self.enc.each(Q::Exists, &Domain::Type(Ty::Named(t)), env.world, &mut |_| Ok(Term::tru()))
    }

    /// The value of a relation on objects. `receiver` is the static type of the first argument.
    /// False unless every argument is live.
    pub fn read(&self, r: RelId, args: &[Obj], receiver: Option<TypeId>, env: &Env) -> Res<Term> {
        let live = args.iter().map(|x| self.enc.live(env.world, x));
        let live = Term::and(live.collect::<Vec<_>>());
        Ok(Term::and([live, self.relation(r, args, receiver, env)?]))
    }

    /// The relation holds for some live arguments.
    pub fn some_tuple(&self, r: RelId, env: &Env) -> Res<Term> {
        fn go(tr: &Translator, r: RelId, left: &[Ty], args: &mut Vec<Obj>, env: &Env) -> Res<Term> {
            let Some((ty, rest)) = left.split_first() else {
                let receiver = tr.m().relation(r).params.first().and_then(|t| entity_type(tr.m(), t));
                return tr.read(r, args, receiver, env);
            };
            tr.enc.each(Q::Exists, &Domain::Type(ty.clone()), env.world, &mut |x| {
                args.push(x);
                let t = go(tr, r, rest, args, env);
                args.pop();
                t
            })
        }
        go(self, r, &self.m().relation(r).params, &mut vec![], env)
    }

    fn relation(&self, r: RelId, args: &[Obj], receiver: Option<TypeId>, env: &Env) -> Res<Term> {
        let stored = || self.enc.tuple(r, env.world, args);
        let relation = self.m().relation(r);
        match &relation.definition {
            Definition::Primitive(_) => Ok(stored()),
            Definition::Derived(cases) => {
                let body = |c: &Case| {
                    let mut env = env.clone();
                    env.vars.extend(c.params.iter().copied().zip(args.iter().cloned().map(Val::Obj)));
                    self.formula(&c.body, &env)
                };
                let Some(receiver) =
                    receiver.filter(|_| cases.iter().any(|c| !c.covers.concrete.is_empty() || c.covers.unknown))
                else {
                    return cases.first().map_or_else(|| Ok(stored()), body);
                };
                let mut open = self.layout.classes(receiver);
                let mut parts = vec![];
                for c in cases {
                    let at = entity_type(self.m(), &self.m().var(c.params[0]).ty).expect("a receiver");
                    let covered = self.layout.covered(at, &c.covers);
                    let own: Vec<Class> = open.iter().copied().filter(|k| covered.contains(k)).collect();
                    if !own.is_empty() {
                        open.retain(|k| !own.contains(k));
                        parts.push(Term::and([self.enc.in_classes(&args[0], &own), body(c)?]));
                    }
                }
                // No definition speaks for these receivers, so nothing is known.
                if !open.is_empty() {
                    parts.push(Term::and([self.enc.in_classes(&args[0], &open), stored()]));
                }
                Ok(Term::or(parts))
            }
            Definition::Abstract => {
                let Some(receiver) =
                    receiver.filter(|_| matches!(relation.scope, RelationScope::Instance | RelationScope::Participant))
                else {
                    return Ok(stored());
                };
                let mut groups: Vec<(RelId, Vec<Class>)> = vec![];
                for class in self.layout.classes(receiver) {
                    let by = self.m().realization(r, class.ty());
                    match groups.iter_mut().find(|(g, _)| *g == by) {
                        Some((_, list)) => list.push(class),
                        None => groups.push((by, vec![class])),
                    }
                }
                let mut parts = vec![];
                for (by, classes) in groups {
                    let inner = if by == r {
                        stored()
                    } else {
                        // A realization may take narrower types; it is false outside them.
                        let typed =
                            self.m().relation(by).params.iter().zip(args).skip(1).map(|(p, x)| {
                                match entity_type(self.m(), p) {
                                    Some(t) => self.enc.in_classes(x, &self.layout.classes(t)),
                                    None => Term::tru(),
                                }
                            });
                        let own = entity_type(self.m(), &self.m().relation(by).params[0])
                            .filter(|t| self.m().is_subtype(*t, receiver));
                        Term::and([
                            Term::and(typed.collect::<Vec<_>>()),
                            self.relation(by, args, own.or(Some(receiver)), env)?,
                        ])
                    };
                    parts.push(Term::and([self.enc.in_classes(&args[0], &classes), inner]));
                }
                Ok(Term::or(parts))
            }
        }
    }

    fn given(&self, g: GivenId, receiver: Option<&Expr>, env: &Env) -> Res<Obj> {
        let binding = env.givens.get(&g).copied().unwrap_or_default();
        if binding == Binding::Barred {
            return Err(Blocked::Given(g));
        }
        let given = self.m().given(g);
        let at = receiver.map(|r| self.object(r, env)).transpose()?;
        let static_type = receiver.and_then(|r| entity_type(self.m(), &r.ty));
        let domain = Domain::Type(given.ty.clone());
        let mut x = self.enc.choose(&given.path, at.as_ref(), &domain, env.world, &mut |x| {
            self.selects(g, at.as_ref(), static_type, x, env)
        })?;
        if binding == Binding::Exact {
            if let Rep::Term { .. } = x.rep {
                let one =
                    self.enc.unique(&domain, env.world, &mut |x| self.selects(g, at.as_ref(), static_type, x, env))?;
                if let Rep::Term { defined, .. } = &mut x.rep {
                    *defined = Term::and([defined.clone(), one]);
                }
            }
        }
        // The binding of an object that is not live denotes nothing.
        if let Some(at) = &at {
            let live = self.enc.live(env.world, at);
            match &mut x.rep {
                Rep::Term { defined, .. } => *defined = Term::and([defined.clone(), live]),
                Rep::Choice(list) => list.iter_mut().for_each(|(c, _)| *c = Term::and([c.clone(), live.clone()])),
            }
        }
        Ok(x)
    }

    /// `x` is a match of a singular given for this receiver.
    fn selects(&self, g: GivenId, at: Option<&Obj>, receiver: Option<TypeId>, x: Obj, env: &Env) -> Res<Term> {
        let mut parts = vec![];
        for c in &self.m().given(g).cases {
            let mut inner = env.with_obj(c.element, x.clone());
            let mut applies = Term::tru();
            if let (Some(v), Some(at)) = (c.receiver, at) {
                inner.vars.insert(v, Val::Obj(at.clone()));
                let t = entity_type(self.m(), &self.m().var(v).ty).expect("a receiver");
                let covered = self.layout.covered(t, &c.covers);
                if !receiver.is_some_and(|r| self.layout.classes(r).iter().all(|k| covered.contains(k))) {
                    applies = self.enc.in_classes(at, &covered);
                }
            }
            if !applies.is_false() {
                parts.push(Term::and([applies, self.formula(&c.filter, &inner)?]));
            }
        }
        Ok(Term::or(parts))
    }

    /// U: the function that stands for a binding returns a live match for every live receiver.
    /// Holds exactly where the implicit goal of the given holds.
    pub fn binding_axiom(&self, g: GivenId, env: &Env) -> Res<Term> {
        self.binding(g, env, false)
    }

    /// U: the same for receivers that have exactly one match. True in every world, by the meaning
    /// of the function.
    pub fn binding_definition(&self, g: GivenId, env: &Env) -> Res<Term> {
        self.binding(g, env, true)
    }

    fn binding(&self, g: GivenId, env: &Env, if_unique: bool) -> Res<Term> {
        let given = self.m().given(g);
        let domain = Domain::Type(given.ty.clone());
        let matches = |at: Option<&Obj>, receiver: Option<TypeId>| {
            let x =
                self.enc.choose(&given.path, at, &domain, env.world, &mut |x| self.selects(g, at, receiver, x, env))?;
            let typed = match entity_type(self.m(), &given.ty) {
                Some(t) => self.enc.in_classes(&x, &self.layout.classes(t)),
                None => Term::tru(),
            };
            let is = Term::and([self.enc.live(env.world, &x), typed, self.selects(g, at, receiver, x.clone(), env)?]);
            if !if_unique {
                return Ok(is);
            }
            let one = self.enc.unique(&domain, env.world, &mut |x| self.selects(g, at, receiver, x, env))?;
            Ok(Term::implies(one, is))
        };
        let receivers: Vec<VarId> = given.cases.iter().filter_map(|c| c.receiver).collect();
        if receivers.is_empty() {
            return matches(None, None);
        }
        let mut parts = vec![];
        for (v, c) in receivers.iter().zip(&given.cases) {
            let t = entity_type(self.m(), &self.m().var(*v).ty).expect("a receiver");
            let domain = Domain::Classes(t, self.layout.covered(t, &c.covers));
            parts.push(self.enc.each(Q::Forall, &domain, env.world, &mut |x| matches(Some(&x), Some(t)))?);
        }
        Ok(Term::and(parts))
    }

    // ---- Claims ----

    /// The range of one binder of a claim.
    pub fn binder_domain(&self, c: &Claim, v: VarId) -> Domain {
        match self.layout.receiver(v) {
            Some(t) if c.binders.first() == Some(&v) => Domain::Classes(t, self.layout.covered(t, &c.covers)),
            _ => Domain::Type(self.m().var(v).ty.clone()),
        }
    }

    /// `body` for all (or some) live values of the claim's binders.
    pub fn over_binders(&self, c: &Claim, q: Q, env: &Env, body: &dyn Fn(&Env) -> Res<Term>) -> Res<Term> {
        fn go(
            tr: &Translator,
            c: &Claim,
            left: &[VarId],
            q: Q,
            env: &Env,
            body: &dyn Fn(&Env) -> Res<Term>,
        ) -> Res<Term> {
            let Some((v, rest)) = left.split_first() else { return body(env) };
            tr.enc.each(q, &tr.binder_domain(c, *v), env.world, &mut |x| go(tr, c, rest, q, &env.with_obj(*v, x), body))
        }
        go(self, c, &c.binders, q, env, body)
    }

    /// The whole claim in one world.
    pub fn claim(&self, c: &Claim, env: &Env) -> Res<Term> {
        self.over_binders(c, Q::Forall, env, &|env| self.formula(&c.formula, env))
    }

    /// Whether the claim says something about this world: some values for its binders and leading
    /// universal quantifiers meet its guards. `None` if it has none of these.
    pub fn applies(&self, c: &Claim, env: &Env) -> Option<Res<Term>> {
        let bare = |e: &Expr| !matches!(e.kind, ExprKind::Implies(..) | ExprKind::Quantified(Quantifier::All, ..));
        if c.binders.is_empty() && bare(&c.formula) {
            return None;
        }
        Some(self.over_binders(c, Q::Exists, env, &|env| self.reaches(&c.formula, env)))
    }

    fn reaches(&self, e: &Expr, env: &Env) -> Res<Term> {
        match &e.kind {
            ExprKind::Implies(guard, rest) => Ok(Term::and([self.formula(guard, env)?, self.reaches(rest, env)?])),
            ExprKind::Quantified(Quantifier::All, v, body) => {
                let domain = Domain::Type(self.m().var(*v).ty.clone());
                self.enc.each(Q::Exists, &domain, env.world, &mut |x| self.reaches(body, &env.with_obj(*v, x)))
            }
            _ => Ok(Term::tru()),
        }
    }
}

pub(crate) fn entity_type(m: &Model, ty: &Ty) -> Option<TypeId> {
    match ty {
        Ty::Named(t) if m.entity(*t).is_some() => Some(*t),
        _ => None,
    }
}

/// How a construct is written, for messages.
pub fn construct(e: &Expr) -> &'static str {
    match &e.kind {
        ExprKind::First => "first",
        ExprKind::Old(_) => "old",
        ExprKind::New(_) => "new",
        ExprKind::Enters(_) => "enters",
        ExprKind::Leaves(_) => "leaves",
        ExprKind::Generated { .. } => "generated",
        ExprKind::Temporal(t, _) => t.keyword(),
        ExprKind::ForStep { .. } => "for step",
        ExprKind::ForEvent { .. } => "for event",
        ExprKind::ForMethod { .. } => "for action",
        ExprKind::At(side, ..) => side.keyword(),
        ExprKind::Invokes(..) => "invokes",
        _ => "this formula",
    }
}
