//! Proofs about histories and occurrences, in the unbounded encoding (semantics.md, A8, B6).
//!
//! A formula about all histories is taken apart into [`Part`]s, each about one kind of thing that
//! happens again and again: a boundary, a success of an outer invocation, an attempt, or a success of a
//! method. A part
//! holds of every history if it holds of an arbitrary such thing, whatever came before. Whatever
//! the formula ranges over becomes an arbitrary fixed identity. A disjunction holds if one side does.

use crate::acts::*;
use crate::behavior::{is_behavioral, method_domain, selected, some_success, Chosen};
use crate::encode::*;
use crate::induct::{Entries, Failure, Induction, Whole, UNREPEATED};
use crate::layout::{Class, Layout, Openness};
use crate::prover::Attempt;
use crate::replay::{target_of, Confirmed};
use crate::session::Trouble;
use crate::trace::History;
use crate::translate::{construct, entity_type, Env, Occurrences, Past, Translator, Val};
use crate::world::{WorldValue, V};
use pudding_sema::authority::{Actor, Direct, Pin, Place, PlaceKind, Target};
use pudding_sema::core::*;
use pudding_smt::Term;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};

/// One thing that has to hold of everything of a kind.
#[derive(Clone)]
pub enum Atom {
    /// At every committed boundary at which the participants live.
    Boundary(Expr),
    /// Of every successful invocation by the outside caller that matches, from its entry to its exit.
    Step { step: VarId, pattern: Pattern, body: Expr },
    /// Of every attempt.
    Event { event: VarId, effect: EffectId, payload: Vec<VarId>, body: Expr },
    /// Of every success of the first: it calls the second.
    Invokes(Pattern, Pattern),
}

/// A part of a formula about all histories.
#[derive(Clone)]
pub struct Part {
    /// Arbitrary identities, with the classes they are of if it speaks only for some.
    binders: Vec<(VarId, Option<Vec<Class>>)>,
    /// Parameters of definitions, in the order in which they get their values.
    lets: Vec<(VarId, Expr)>,
    /// Objects known to be of these classes.
    is: Vec<(Expr, Vec<Class>)>,
    /// Conditions that no step changes.
    guards: Vec<Expr>,
    chosen: Chosen,
    atom: Atom,
    /// Seals that were used to take it apart.
    seals: BTreeSet<String>,
}

impl Part {
    /// Step `k` of the history has a success that the part speaks about, for some identities.
    pub fn is_used(&self, h: &History, k: usize, env: &Env, tr: &Translator) -> Res<Term> {
        fn go(
            p: &Part,
            left: &[(VarId, Option<Vec<Class>>)],
            h: &History,
            k: usize,
            env: &Env,
            tr: &Translator,
        ) -> Res<Term> {
            let Some(((v, classes), rest)) = left.split_first() else {
                let Atom::Invokes(a, _) = &p.atom else { return Ok(Term::fals()) };
                let mut env = env.clone();
                for (v, e) in &p.lets {
                    let x = tr.value(e, &env)?;
                    env.vars.insert(*v, x);
                }
                let mut all = vec![];
                for (e, classes) in &p.is {
                    all.push(tr.enc.in_classes(&tr.object(e, &env)?, classes));
                }
                all.push(some_success(h, k, a, &p.chosen, &env, tr));
                return Ok(Term::and(all));
            };
            let domain = Domain::Type(tr.enc.layout().m.var(*v).ty.clone());
            tr.enc.each(pudding_smt::Quantifier::Exists, &domain, env.world, &mut |x| {
                let own = classes.as_ref().map_or_else(Term::tru, |c| tr.enc.in_classes(&x, c));
                Ok(Term::and([own, go(p, rest, h, k, &env.with_obj(*v, x), tr)?]))
            })
        }
        go(self, &self.binders, h, k, env, tr)
    }
}

/// Any of these conjunctions is enough.
type Ways = Vec<Vec<Part>>;

const MAX_WAYS: usize = 32;

fn not(e: &Expr) -> Expr {
    Expr { kind: ExprKind::Not(Box::new(e.clone())), ..e.clone() }
}

/// No step changes its value.
fn is_fixed(e: &Expr) -> bool {
    !e.flags.state && !e.flags.two_state && !e.flags.behavioral
}

fn both(a: Ways, b: &Ways) -> Result<Ways, String> {
    let out: Ways = a.iter().flat_map(|x| b.iter().map(move |y| [x.clone(), y.clone()].concat())).collect();
    if out.len() > MAX_WAYS {
        Err("the formula has too many alternatives".into())
    } else {
        Ok(out)
    }
}

/// `generated` somewhere under a quantifier, where it is not about fixed identities.
fn is_nested(m: &Model, e: &Expr, under: bool, depth: usize) -> bool {
    let mut found = under && matches!(e.kind, ExprKind::Generated { .. });
    let under = under || matches!(e.kind, ExprKind::Quantified(..) | ExprKind::Collect { .. });
    if let ExprKind::Read(r, _) = &e.kind {
        found |=
            depth > 16 || crate::behavior::definitions(m, *r).iter().any(|c| is_nested(m, &c.body, under, depth + 1));
    }
    e.for_each_child(&mut |e| found |= is_nested(m, e, under, depth));
    found
}

fn mentions_delivery(m: &Model, e: &Expr, depth: usize) -> bool {
    let mut found = depth > 16;
    e.walk(&mut |e| {
        found |= match &e.kind {
            ExprKind::Generated { .. } => true,
            ExprKind::Read(r, _) if m.relation(*r).two_state && !found => {
                crate::behavior::definitions(m, *r).iter().any(|c| mentions_delivery(m, &c.body, depth + 1))
            }
            _ => false,
        }
    });
    found
}

struct Taking<'a, 'm> {
    ind: &'a Induction<'m>,
}

impl Taking<'_, '_> {
    fn layout(&self) -> Layout<'_> {
        Layout::new(self.ind.m)
    }

    fn part(&self, so_far: &Part, atom: Atom) -> Ways {
        vec![vec![Part { atom, ..so_far.clone() }]]
    }

    fn formula(&self, e: &Expr, negated: bool, so_far: &Part) -> Result<Ways, String> {
        let m = self.ind.m;
        if !is_behavioral(m, e) {
            return self.boundary(if negated { not(e) } else { e.clone() }, so_far.clone());
        }
        let all = |items: Vec<(&Expr, bool)>| {
            items.into_iter().try_fold(vec![vec![]], |ways, (e, n)| both(ways, &self.formula(e, n, so_far)?))
        };
        // Conditions that no step changes are assumed. Others are not, which asks for more.
        let any = |items: Vec<(&Expr, bool)>| {
            let mut given = so_far.clone();
            for (e, n) in items.iter().filter(|(e, _)| is_fixed(e) && !is_behavioral(m, e)) {
                given.guards.push(if *n { (*e).clone() } else { not(e) });
            }
            let mut out = vec![];
            for (e, n) in items.iter().filter(|(e, _)| is_behavioral(m, e)) {
                out.extend(self.formula(e, *n, &given)?);
            }
            Ok(out)
        };
        let one_state = |e: &Expr| {
            if is_behavioral(m, e) {
                Err("a formula about histories inside another".to_string())
            } else {
                Ok(())
            }
        };
        let wrong = |what: &str| Err(format!("`{what}` here is about some history, not about all"));
        let folded = |e: &Expr| if negated { not(e) } else { e.clone() };
        match &e.kind {
            ExprKind::Not(a) => self.formula(a, !negated, so_far),
            ExprKind::And(items) | ExprKind::Or(items) => {
                let items = items.iter().map(|e| (e, negated)).collect();
                if matches!(e.kind, ExprKind::And(_)) != negated {
                    all(items)
                } else {
                    any(items)
                }
            }
            ExprKind::Implies(a, b) if negated => all(vec![(a, false), (b, true)]),
            ExprKind::Implies(a, b) => any(vec![(a, true), (b, false)]),
            ExprKind::Quantified(q, v, body) if *q == if negated { Quantifier::Some } else { Quantifier::All } => {
                let mut inner = so_far.clone();
                inner.binders.push((*v, None));
                self.formula(body, negated, &inner)
            }
            ExprKind::Temporal(t, body) => {
                one_state(body)?;
                match (t, negated) {
                    (Temporal::Always, false) => self.boundary((**body).clone(), so_far.clone()),
                    (Temporal::Never, false) | (Temporal::Reachable, true) => self.boundary(not(body), so_far.clone()),
                    _ => wrong(t.keyword()),
                }
            }
            ExprKind::ForStep { quantifier, step, pattern, body } => {
                one_state(body)?;
                if (*quantifier == Quantifier::All) == negated {
                    return wrong("for step");
                }
                Ok(self.part(so_far, Atom::Step { step: *step, pattern: (**pattern).clone(), body: folded(body) }))
            }
            ExprKind::ForEvent { quantifier, event, effect, payload, body } => {
                one_state(body)?;
                if (*quantifier == Quantifier::All) == negated {
                    return wrong("for event");
                }
                Ok(self.part(
                    so_far,
                    Atom::Event { event: *event, effect: *effect, payload: payload.clone(), body: folded(body) },
                ))
            }
            ExprKind::Invokes(..) if negated => wrong("invokes"),
            ExprKind::Invokes(a, b) => Ok(self.part(so_far, Atom::Invokes((**a).clone(), (**b).clone()))),
            ExprKind::ForMethod { quantifier, method, domain, body } => {
                let mut out: Ways = if (*quantifier == Quantifier::All) != negated { vec![vec![]] } else { vec![] };
                let conjunction = !out.is_empty();
                for (x, on) in method_domain(&self.ind.auth, domain) {
                    let mut inner = Part { chosen: so_far.chosen.with(*method, x, on.clone()), ..so_far.clone() };
                    if let (Some(e), Some((_, classes))) = (on, receiver_classes(&self.ind.prover.enc, m.method(x))) {
                        let (possible, seals) = self.classes(&e, so_far)?;
                        if !possible.iter().any(|c| classes.contains(c)) {
                            continue;
                        }
                        if !possible.iter().all(|c| classes.contains(c)) && !conjunction {
                            return Err("actions differ between the types that it speaks for".into());
                        }
                        inner.seals.extend(seals);
                        inner.is.push((e, classes));
                    }
                    let ways = self.formula(body, negated, &inner)?;
                    out = if conjunction { both(out, &ways)? } else { [out, ways].concat() };
                }
                Ok(out)
            }
            ExprKind::Read(r, args) => self.definition(*r, args, negated, so_far),
            _ => Err(format!("`{}` over formulas about histories", construct(e))),
        }
    }

    /// Classes an object may be of, and the seals that rule out others.
    fn classes(&self, e: &Expr, so_far: &Part) -> Result<(Vec<Class>, BTreeSet<String>), String> {
        let t = entity_type(self.ind.m, &e.ty).ok_or("a receiver that is no object")?;
        let mut out = self.layout().classes(t);
        if let ExprKind::Var(v) = &e.kind {
            for (_, classes) in so_far.binders.iter().filter(|(b, _)| b == v) {
                out.retain(|c| classes.as_ref().is_none_or(|list| list.contains(c)));
            }
            for (_, classes) in so_far.is.iter().filter(|(x, _)| matches!(&x.kind, ExprKind::Var(b) if b == v)) {
                out.retain(|c| classes.contains(c));
            }
        }
        let mut seals = BTreeSet::new();
        out.retain(|c| match (c, self.layout().openness(c.ty())) {
            (Class::Unknown(_), Openness::Sealed(all)) => {
                let mut ids = all.iter().map(|i| &self.ind.m.seals[*i].id);
                let holds = ids.find(|id| !self.ind.prover.off.contains(*id)).cloned();
                let open = holds.is_none();
                seals.extend(holds);
                open
            }
            _ => true,
        });
        Ok((out, seals))
    }

    /// A relation that stands for a formula about histories, for each type with its definition.
    fn definition(&self, r: RelId, args: &[Expr], negated: bool, so_far: &Part) -> Result<Ways, String> {
        let m = self.ind.m;
        let relation = m.relation(r);
        let unknown = || Err(format!("nothing is known about {} of unknown types", relation.path));
        let mut out: Ways = vec![vec![]];
        match &relation.definition {
            Definition::Primitive(_) => return unknown(),
            Definition::Derived(cases) => {
                let special = cases.iter().any(|c| !c.covers.concrete.is_empty() || c.covers.unknown);
                let (mut left, seals) =
                    if special { self.classes(&args[0], so_far)? } else { (vec![], BTreeSet::new()) };
                for c in cases {
                    let mut inner = so_far.clone();
                    inner.seals.extend(seals.iter().cloned());
                    if special {
                        let t = entity_type(m, &m.var(c.params[0]).ty).ok_or("a receiver that is no object")?;
                        let covered = self.layout().covered(t, &c.covers);
                        let own: Vec<Class> = left.iter().copied().filter(|k| covered.contains(k)).collect();
                        if own.is_empty() {
                            continue;
                        }
                        left.retain(|k| !own.contains(k));
                        inner.is.push((args[0].clone(), own));
                    }
                    for (p, a) in c.params.iter().zip(args) {
                        if inner.lets.iter().any(|(v, _)| v == p) {
                            return Err(format!("{} is defined through itself", relation.path));
                        }
                        if !is_fixed(a) {
                            return Err("an argument that is not a fixed identity".into());
                        }
                        inner.lets.push((*p, a.clone()));
                    }
                    // The parameter is the object that is known to be of these classes.
                    if let (true, Some((_, own))) = (special, inner.is.last().cloned()) {
                        let v = c.params[0];
                        inner
                            .is
                            .push((Expr { kind: ExprKind::Var(v), ty: m.var(v).ty.clone(), ..args[0].clone() }, own));
                    }
                    out = both(out, &self.formula(&c.body, negated, &inner)?)?;
                }
                if !left.is_empty() {
                    return unknown();
                }
            }
            Definition::Abstract => {
                let (possible, seals) = self.classes(&args[0], so_far)?;
                let mut groups: Vec<(RelId, Vec<Class>)> = vec![];
                for class in possible {
                    let by = m.realization(r, class.ty());
                    if by == r || matches!(class, Class::Unknown(_)) {
                        return unknown();
                    }
                    match groups.iter_mut().find(|(g, _)| *g == by) {
                        Some((_, list)) => list.push(class),
                        None => groups.push((by, vec![class])),
                    }
                }
                for (by, classes) in groups {
                    let mut inner = so_far.clone();
                    inner.seals.extend(seals.iter().cloned());
                    inner.is.push((args[0].clone(), classes));
                    out = both(out, &self.definition(by, args, negated, &inner)?)?;
                }
            }
        }
        Ok(out)
    }

    /// Leading quantifiers become identities, so that `generated` speaks about fixed ones.
    fn boundary(&self, mut e: Expr, mut so_far: Part) -> Result<Ways, String> {
        loop {
            e = match e.kind {
                ExprKind::Quantified(Quantifier::All, v, body) => {
                    so_far.binders.push((v, None));
                    *body
                }
                ExprKind::Not(ref a) => match &a.kind {
                    ExprKind::Quantified(Quantifier::Some, v, body) => {
                        so_far.binders.push((*v, None));
                        not(body)
                    }
                    ExprKind::Not(b) => (**b).clone(),
                    _ => break,
                },
                _ => break,
            }
        }
        if is_nested(self.ind.m, &e, false, 0) {
            return Err("`generated` under a quantifier that cannot be moved out".into());
        }
        Ok(self.part(&so_far, Atom::Boundary(e)))
    }
}

/// A payload whose delivery in the step at hand is in question.
pub(crate) struct Request {
    pub name: Term,
    /// It was delivered earlier in the step.
    before: Option<Term>,
    pub effect: EffectId,
    pub row: Vec<Obj>,
    pub local: Option<Obj>,
}

/// A stored fact and its value.
pub type Fact = ((RelId, Vec<Elem>), bool);

/// Which invocation delivers.
#[derive(Clone, Copy)]
enum Runs {
    /// The outer one of the step.
    Outer,
    /// One somewhere beneath it.
    Beneath,
}

/// The invocation on the object of a local claim.
#[derive(Clone, Copy)]
enum Host {
    Outer,
    /// The one that delivers.
    Itself,
    /// One beneath the outer one and above the one that delivers.
    Between(Actor),
}

/// What two bounds on a change leave, or a little more: where both pin a position, the first counts.
fn narrowed(a: &Change, b: &Change) -> Change {
    let mut out = Change { born: Born::Nobody, rows: Default::default(), unseen: a.unseen && b.unseen };
    for (r, rows) in &a.rows {
        let Some(others) = b.rows.get(r) else { continue };
        let both = |x: &Vec<Option<Obj>>, y: &Vec<Option<Obj>>| {
            x.iter().zip(y).map(|(x, y)| x.clone().or_else(|| y.clone())).collect()
        };
        out.rows.insert(*r, rows.iter().flat_map(|x| others.iter().map(move |y| both(x, y))).collect());
    }
    if let (Born::Some(x), Born::Some(y)) = (&a.born, &b.born) {
        let born: Vec<_> = x
            .iter()
            .flat_map(|(c, p)| {
                y.iter().filter(move |(d, _)| c == d).map(move |(_, q)| (*c, p.clone().or_else(|| q.clone())))
            })
            .collect();
        if !born.is_empty() {
            out.born = Born::Some(born);
        }
    }
    out
}

/// Occurrences around one step or attempt.
pub(crate) struct Around<'a> {
    moments: HashMap<VarId, [(World, Past); 2]>,
    /// The boundary at which the step ends, with what was asked about it. Without it nothing is
    /// delivered.
    step: Option<(World, &'a RefCell<Vec<Request>>)>,
    /// The step had begun before, so something may have been delivered already.
    begun: bool,
    /// Sets the names apart from those of others that ask about the same world.
    tag: &'a str,
    /// The receiver of the invocation that returns there: everything it delivers is beneath it.
    own: Option<Obj>,
}

impl<'a> Around<'a> {
    fn new(moments: HashMap<VarId, [(World, Past); 2]>) -> Around<'a> {
        Around { moments, step: None, begun: false, tag: "", own: None }
    }

    fn at_exit(w: World, asked: &'a RefCell<Vec<Request>>) -> Around<'a> {
        Around { step: Some((w, asked)), ..Around::new(HashMap::new()) }
    }

    /// The successful return of an invocation on `own`, for its own clauses.
    pub fn at_return(tag: &'a str, w: World, asked: &'a RefCell<Vec<Request>>, own: Option<Obj>) -> Around<'a> {
        Around { tag, own, ..Around::at_exit(w, asked) }
    }
}

impl Occurrences for Around<'_> {
    fn formula(&self, tr: &Translator, e: &Expr, env: &Env) -> Res<Val> {
        let blocked = || Err(Blocked::Construct { word: construct(e), span: e.span });
        match &e.kind {
            ExprKind::Generated { effect, args, local } => {
                let Some((_, asked)) = self.step.filter(|s| s.0 == env.world) else { return blocked() };
                let row = args.iter().map(|a| tr.object(a, env)).collect::<Res<Vec<_>>>()?;
                let local = local.as_ref().map(|l| tr.object(l, env)).transpose()?;
                // One name cannot stand for the deliveries of everything that a quantifier ranges over.
                let bound = |o: &Obj| matches!(&o.rep, Rep::Term { term, .. } if !term.free_vars().is_empty());
                if row.iter().chain(&local).any(bound) {
                    return blocked();
                }
                let whole = |l: &Obj| self.own.as_ref().is_some_and(|o| tr.enc.same(o, l) == tr.enc.same(o, o));
                let local = local.filter(|l| !whole(l));
                let name = Term::bool_const(format!("delivered:{}{}:{}", self.tag, env.world.0, asked.borrow().len()));
                let before = self
                    .begun
                    .then(|| Term::bool_const(format!("delivered before:{}:{}", env.world.0, asked.borrow().len())));
                let some = Term::or([name.clone()].into_iter().chain(before.clone()));
                asked.borrow_mut().push(Request { name, before, effect: *effect, row, local });
                Ok(Val::Bool(some))
            }
            ExprKind::At(side, v, body) => {
                let Some(at) = self.moments.get(v) else { return blocked() };
                let (world, past) = at[usize::from(matches!(side, Side::After))].clone();
                let none = Around::new(HashMap::new());
                let env = Env { world, past, vars: env.vars.clone(), givens: env.givens, occurrences: &none };
                Ok(Val::Bool(tr.formula(body, &env)?))
            }
            _ => blocked(),
        }
    }
}

pub(crate) fn values(agent: &Agent) -> Vec<Val> {
    agent.object.iter().cloned().map(Val::Obj).chain(agent.args.iter().cloned()).collect()
}

/// Whether a proof attempt came through.
pub(crate) type Tried = Result<Option<Failure>, Trouble>;

/// How many actions one after another are tried for somebody undeclared, and how many such ways.
const PROMISED_STEPS: usize = 3;
const PROMISED_WAYS: usize = 30;

fn failure(action: impl Into<String>, unknown: Option<String>) -> Option<Failure> {
    Some(Failure { action: action.into(), unknown })
}

impl<'m> Induction<'m> {
    fn take_apart(&self, c: &Claim) -> Result<Ways, String> {
        let layout = Layout::new(self.m);
        let classes = |v: &VarId| {
            layout.receiver(*v).filter(|_| c.binders.first() == Some(v)).map(|t| layout.covered(t, &c.covers))
        };
        let start = Part {
            binders: c.binders.iter().map(|v| (*v, classes(v))).collect(),
            lets: vec![],
            is: vec![],
            guards: vec![],
            chosen: Chosen::default(),
            atom: Atom::Boundary(c.formula.clone()),
            seals: BTreeSet::new(),
        };
        Taking { ind: self }.formula(&c.formula, false, &start)
    }

    /// Prove a claim about all histories. The goals of the induction have to be lemmas.
    pub fn every_history(&mut self, c: &Claim) -> Result<Result<crate::prover::Proof, Failure>, Trouble> {
        let ways = match self.take_apart(c) {
            Ok(w) => w.len(),
            Err(why) => return Ok(Err(Failure { action: why, unknown: None })),
        };
        let mut why = None;
        for i in 0..ways {
            match self.holds(c, i)? {
                None => {
                    let proof = self.needed(None, &c.formula, |s| Ok(s.holds(c, i)?.is_none()))?;
                    return Ok(proof.ok_or_else(Failure::unrepeated));
                }
                failed => why = why.or(failed),
            }
        }
        Ok(Err(why.unwrap_or(Failure { action: "there is no action that it could be true of".into(), unknown: None })))
    }

    /// If the claim only says something of every boundary, the same as claims about worlds, which an
    /// induction can use inside steps.
    pub fn as_worlds(&self, c: &Claim) -> Option<Vec<Claim>> {
        let [parts] = &self.take_apart(c).ok()?[..] else { return None };
        let one = |p: &Part| {
            let Atom::Boundary(e) = &p.atom else { return None };
            let plain = p.lets.is_empty() && p.is.is_empty() && p.seals.is_empty() && p.chosen.0.is_empty();
            if !plain || mentions_delivery(self.m, e, 0) {
                return None;
            }
            let like = |kind: ExprKind, flags: Flags| Expr { kind, flags, ty: Ty::Bool, span: c.span };
            let mut formula = e.clone();
            for g in p.guards.iter().rev() {
                formula = like(ExprKind::Implies(Box::new(g.clone()), Box::new(formula)), e.flags);
            }
            for (v, _) in p.binders[c.binders.len()..].iter().rev() {
                formula = like(ExprKind::Quantified(Quantifier::All, *v, Box::new(formula)), e.flags);
            }
            let timing = if e.flags.two_state { Timing::Step } else { Timing::World };
            Some(Claim { formula, timing, ..c.clone() })
        };
        parts.iter().map(one).collect()
    }

    /// Parts that only say something of successes of some method.
    pub fn about_successes(&self, c: &Claim) -> Vec<Part> {
        let parts = self.take_apart(c).unwrap_or_default().into_iter().flatten();
        parts.filter(|p| matches!(p.atom, Atom::Invokes(..))).collect()
    }

    /// The `way`-th way to prove the claim. What it used is recorded.
    fn holds(&mut self, c: &Claim, way: usize) -> Tried {
        // A withdrawn seal can leave fewer ways.
        let Some(parts) = self.take_apart(c).ok().and_then(|w| w.into_iter().nth(way)) else {
            return Ok(failure("it cannot be taken apart", None));
        };
        self.forget();
        let mut used = vec![];
        for p in &parts {
            self.forget();
            // Attempts and invocations happen at instants inside steps.
            let inside = !matches!(p.atom, Atom::Boundary(_));
            let kept = inside.then(|| std::mem::replace(&mut self.givens, self.inside_givens.clone()));
            let failed = match &p.atom {
                Atom::Boundary(e) => self.boundaries(p, e)?,
                Atom::Step { step, pattern, body } => self.steps_of(p, *step, pattern, body)?,
                Atom::Event { event, effect, payload, body } => self.attempts_of(p, *event, *effect, payload, body)?,
                Atom::Invokes(a, b) => self.calls_of(p, a, b)?,
            };
            if let Some(kept) = kept {
                self.givens = kept;
            }
            if failed.is_some() {
                return Ok(failed);
            }
            used.extend(std::mem::take(&mut self.used).into_values().flatten());
            for id in &p.seals {
                // The seal is part of the argument, not of a query.
                let name = Term::bool_const(format!("seal:{id}"));
                self.prover.session.push()?;
                self.prover.session.assert_for(id, &name)?;
                let shown = self.prover.entails(&[], &name, &|_| false)?;
                self.prover.session.pop()?;
                if let Attempt::Proved(p) = shown {
                    used.push(p);
                }
            }
        }
        // Even if there was nothing to show.
        if let Attempt::Proved(p) = self.prover.entails(&[], &Term::tru(), &|_| false)? {
            used.push(p);
        }
        self.used.insert(usize::MAX, used);
        Ok(None)
    }

    fn show(&mut self, given: &[Term], goal: &Term, action: &str) -> Tried {
        let assumed = self.assumed();
        Ok(match self.prover.entails(given, goal, &|id| assumed.contains(id))? {
            Attempt::Proved(p) => {
                self.used.entry(usize::MAX).or_default().push(p);
                None
            }
            Attempt::Refuted => failure(action, None),
            Attempt::Unknown(why) => failure(action, Some(why)),
        })
    }

    /// Arbitrary values for whatever the part speaks of, with what is known of them. A boundary
    /// counts only if they are `alive` there; a step or attempt also counts before they are.
    fn identities(&mut self, p: &Part, w: World, alive: bool) -> Result<Option<HashMap<VarId, Val>>, Trouble> {
        let mut vars = HashMap::new();
        for (v, classes) in &p.binders {
            let Some(x) = self.identity(*v, w, alive)? else { return Ok(None) };
            if let (Some(classes), Val::Obj(o)) = (classes, &x) {
                self.prover.session.assert(&self.prover.enc.in_classes(o, classes))?;
            }
            vars.insert(*v, x);
        }
        let mut known = vec![];
        {
            let tr = Translator::new(&self.prover.enc);
            for (v, e) in &p.lets {
                let env = Env { vars: vars.clone(), ..Env::new(w, Past::None, &self.givens) };
                let Ok(x) = tr.value(e, &env) else { return Ok(None) };
                vars.insert(*v, x);
            }
            let env = Env { vars: vars.clone(), ..Env::new(w, Past::None, &self.givens) };
            for (e, classes) in &p.is {
                let Ok(x) = tr.object(e, &env) else { return Ok(None) };
                known.push(self.prover.enc.in_classes(&x, classes));
            }
            // Leaving one out asks for more. Nothing is true of who does not live yet.
            let live = Term::and(
                vars.values()
                    .filter_map(|x| if let Val::Obj(o) = x { Some(self.prover.enc.live(w, o)) } else { None })
                    .collect::<Vec<_>>(),
            );
            known.extend(
                p.guards.iter().filter_map(|g| tr.formula(g, &env).ok()).map(|t| Term::implies(live.clone(), t)),
            );
        }
        for t in known {
            self.prover.session.assert(&t)?;
        }
        Ok(Some(vars))
    }

    fn identity(&mut self, v: VarId, w: World, alive: bool) -> Result<Option<Val>, Trouble> {
        let ty = self.m.var(v).ty.clone();
        if !matches!(ty, Ty::Named(_)) {
            return Ok(None);
        }
        let name = self.name("some");
        if !alive {
            return Ok(Some(Val::Obj(self.prover.enc.pick(&name, &ty))));
        }
        let (x, is) = self.prover.enc.constant(&name, &ty, w);
        self.prover.session.assert(&is)?;
        Ok(Some(Val::Obj(x)))
    }

    /// Run `f` with assertions that are gone afterwards.
    fn apart(&mut self, f: impl FnOnce(&mut Self) -> Tried) -> Tried {
        self.prover.session.push()?;
        let out = f(self);
        self.prover.session.pop()?;
        out
    }

    /// `reachable P` for an identity of an undeclared type, whatever that type adds. Its author may
    /// narrow what methods do, so that some way to reach P is allowed says nothing. But a method
    /// that owes a success (`accepts if`) and promises P gets there: overrides keep both promises, and
    /// that such a success is possible is proved here for the promise as it stands
    /// (see [`crate::finish`]). It takes no arguments, because nobody says
    /// that there are any.
    pub fn is_forced(&mut self, body: &Expr, of: VarId, class: Class) -> Result<Option<crate::prover::Proof>, Trouble> {
        // The predicate, with the variable that stands for the identity in it.
        let (mut p, mut v) = (body, of);
        for _ in 0..16 {
            match &p.kind {
                ExprKind::Temporal(Temporal::Reachable, inner) => {
                    if is_behavioral(self.m, inner) {
                        return Ok(None);
                    }
                    return self.is_promised(inner, v, class);
                }
                ExprKind::Read(r, args) => {
                    let [Expr { kind: ExprKind::Var(x), .. }] = &args[..] else { return Ok(None) };
                    let Definition::Derived(cases) = &self.m.relation(*r).definition else { return Ok(None) };
                    let layout = Layout::new(self.m);
                    let speaks = |c: &&Case| {
                        layout.receiver(c.params[0]).is_some_and(|t| layout.covered(t, &c.covers).contains(&class))
                    };
                    let own: Vec<&Case> = cases.iter().filter(speaks).collect();
                    let ([c], true) = (&own[..], *x == v) else { return Ok(None) };
                    (p, v) = (&c.body, c.params[0]);
                }
                _ => return Ok(None),
            }
        }
        Ok(None)
    }

    fn is_promised(&mut self, p: &Expr, v: VarId, class: Class) -> Result<Option<crate::prover::Proof>, Trouble> {
        // The history that led to somebody is one in which they are reached: what is true of them at
        // every boundary is true at that one, without anybody doing anything.
        let holds = |s: &mut Self| -> Result<bool, Trouble> {
            s.forget();
            let failed = s.apart(|s| {
                let w = s.commit_world()?;
                let Some(x) = s.identity(v, w, true)? else { return Ok(failure("", None)) };
                let Val::Obj(o) = &x else { return Ok(failure("", None)) };
                let is = s.prover.enc.in_classes(o, &[class]);
                let mut env = Env::new(w, Past::None, &s.givens);
                env.vars.insert(v, x);
                let Ok(goal) = Translator::new(&s.prover.enc).formula(p, &env) else { return Ok(failure("", None)) };
                s.show(&[is], &goal, "")
            })?;
            Ok(failed.is_none())
        };
        if holds(self)? {
            return self.needed(None, p, holds);
        }
        let willing = |x: &&'m Method| {
            let free = !x.contract.accepts.is_empty() && x.contract.calls.is_empty() && x.params.is_empty();
            let open = self.auth.possible(Actor::External, Verb::Invokes, Target::Method(x.id)).is_always();
            free && open && receiver_classes(&self.prover.enc, x).is_some_and(|(_, all)| all.contains(&class))
        };
        let all: Vec<&'m Method> = self.m.methods.iter().filter(willing).collect();
        // What it promises comes true only if it can finish. That it can in all small worlds, which is
        // what a search says, is no premise for a proof about all worlds.
        let mut able = vec![];
        for x in all {
            self.forget();
            if self.always_finishes(x.id)? {
                able.push(x);
            }
        }
        // One action after another, the shortest ways first.
        let mut ways: Vec<Vec<&'m Method>> = able.iter().map(|x| vec![*x]).collect();
        let mut next = 0;
        while next < ways.len() && next < PROMISED_WAYS {
            let way = ways[next].clone();
            next += 1;
            let holds = |s: &mut Self| -> Result<bool, Trouble> {
                s.forget();
                let failed = s.apart(|s| s.promised_way(&way, p, v, class))?;
                let mut sure = failed.is_none();
                for x in way.iter() {
                    sure = sure && s.always_finishes(x.id)?;
                }
                Ok(sure)
            };
            if holds(self)? {
                let Some(proof) = self.needed(None, p, holds)? else { return Ok(None) };
                let grants = self.granted(holds)?;
                return Ok(Some(proof.and_on(grants)));
            }
            if way.len() < PROMISED_STEPS {
                let more = able.iter().filter(|x| !way.iter().any(|y| y.id == x.id));
                ways.extend(more.map(|x| [way.clone(), vec![*x]].concat()));
            }
        }
        Ok(None)
    }

    /// From any world that comes about, these actions of one object owe a success one after the other, and
    /// `p` is true of it at the end.
    fn promised_way(&mut self, way: &[&'m Method], p: &Expr, v: VarId, class: Class) -> Tried {
        let mut w = self.commit_world()?;
        let mut before = Past::None;
        let Some(who) = self.identity(v, w, true)? else { return Ok(failure("", None)) };
        let Val::Obj(o) = &who else { return Ok(failure("", None)) };
        self.prover.session.assert(&self.prover.enc.in_classes(o, &[class]))?;
        for x in way {
            // That it succeeds, and with it that no guard refuses, may not be used to show that it has to.
            let agent = Agent { object: Some(o.clone()), args: vec![], entry: Some(w) };
            let owed = self.owes_success(x, &agent, w)?;
            if let Some(f) = self.show(&[], &owed, "")? {
                return Ok(Some(f));
            }
            let Some(run) = self.run_whole(Actor::Method(x.id), w)? else { return Ok(failure("", None)) };
            let runs = run.agent.object.as_ref().expect("a receiver");
            self.prover.session.assert(&self.prover.enc.same(runs, o))?;
            self.committed(run.exit, Some(w))?;
            self.invariants(run.exit, false)?;
            before = Past::Step(w);
            w = run.exit;
        }
        let mut env = Env::new(w, before, &self.givens);
        env.vars.insert(v, who);
        let Ok(goal) = Translator::new(&self.prover.enc).formula(p, &env) else { return Ok(failure("", None)) };
        self.show(&[], &goal, "")
    }

    /// Some `accepts if` of `x` that is in force holds at this entry (D82).
    fn owes_success(&mut self, x: &'m Method, agent: &Agent, entry: World) -> Result<Term, Trouble> {
        let off = self.prover.off.clone();
        let s = {
            let tr = Translator::new(&self.prover.enc);
            summary(&tr, x, agent, None, &Answers::new(), entry, entry, &self.givens, &|id| off.contains(id))
        };
        let mut some = vec![];
        for g in s.accepts {
            // It counts because the clause is in force.
            let stated = Term::bool_const(format!("accepts:{}", g.ids[0]));
            self.assert_all(&g.ids, &stated)?;
            some.push(Term::and([stated, g.term]));
        }
        Ok(Term::or(some))
    }

    /// Whether the steps of `h`, a replayed history from a start, lead to `body` whatever the
    /// implementation is (D77). A history shows what one implementation may do. This is the same for all
    /// of them if from this start on, each action owes a success to whoever invokes it like this, and what
    /// the actions promise leaves no other end. `known` are the facts that never change on which the
    /// history depends; nothing else is known of those. The error says what is missing.
    pub(crate) fn is_sure(
        &mut self,
        h: &Confirmed,
        known: &[Fact],
        body: &Expr,
        who: &[(VarId, Elem)],
    ) -> Result<Result<crate::prover::Proof, String>, Trouble> {
        let mut finish = BTreeSet::new();
        for inv in h.script().1.iter().skip(1) {
            let Actor::Method(id) = inv.actor else { continue };
            self.forget();
            if self.always_finishes(id)? {
                finish.insert(id);
            }
        }
        let why = RefCell::new(String::new());
        let holds = |s: &mut Self| -> Result<bool, Trouble> {
            s.forget();
            let failed = s.apart(|s| s.leads_to(h, known, body, who, &finish))?;
            let sure = failed.is_none();
            if let Some(f) = failed {
                *why.borrow_mut() = f.action + &f.unknown.map_or(String::new(), |u| format!(" ({u})"));
            }
            for id in finish.iter().filter(|_| sure) {
                if !s.always_finishes(*id)? {
                    return Ok(false);
                }
            }
            Ok(sure)
        };
        if !holds(self)? {
            return Ok(Err(why.take()));
        }
        let Some(proof) = self.needed(None, body, holds)? else { return Ok(Err(UNREPEATED.into())) };
        let grants = self.granted(holds)?;
        Ok(Ok(proof.and_on(grants)))
    }

    fn leads_to(
        &mut self,
        h: &Confirmed,
        known: &[Fact],
        body: &Expr,
        who: &[(VarId, Elem)],
        finish: &BTreeSet<MethodId>,
    ) -> Tried {
        let (first, m) = (&h.worlds()[0], self.m);
        let name = self.name("start");
        let mut w = self.prover.world(&name, None)?;
        self.ground(w)?;
        for c in self.constraints.clone() {
            if matches!(c.timing, Timing::Stable | Timing::World | Timing::Start | Timing::StartOrArrival) {
                if let Ok(t) = Translator::new(&self.prover.enc).claim(c, &Env::new(w, Past::Start, &self.givens)) {
                    self.prover.session.assert_for(&c.id, &t)?;
                }
            }
        }
        self.invariants(w, false)?;
        // The start is a choice, apart from what never changes.
        let there: Vec<Elem> = first.objects.iter().map(|o| o.elem).collect();
        for t in self.prover.enc.identify(&there) {
            self.prover.session.assert(&t)?;
        }
        let start = self.exactly(first, w, known);
        self.prover.session.assert(&start)?;

        let mut newcomers: HashMap<Elem, Obj> = HashMap::new();
        let mut ends: Vec<(World, Past)> = vec![(w, Past::Start)];
        let mut runs: Vec<(Actor, World, Whole)> = vec![];
        for (i, inv) in h.script().1.iter().enumerate() {
            let Actor::Method(id) = inv.actor else {
                return Ok(failure("a step of it is something that the outside caller does by itself", None));
            };
            let x = m.method(id);
            if inv.refused {
                return Ok(failure(format!("{} refuses in it", x.path), None));
            }
            let find = |s: &Self, e: Elem| -> Option<Obj> {
                let old = matches!(e, Elem::Variant(..)) || there.contains(&e);
                newcomers.get(&e).cloned().or_else(|| old.then(|| s.prover.enc.element(e)))
            };
            let value = |s: &Self, v: &V| if let V::Elem(Some(e)) = v { find(s, *e).map(Val::Obj) } else { None };
            let object = inv.object.map(|e| find(self, e));
            let args: Option<Vec<Val>> = inv.args.iter().map(|v| value(self, v)).collect();
            let (false, Some(args)) = (matches!(object, Some(None)), args) else {
                let text = format!("what {} is given cannot be told from what was returned before", x.path);
                return Ok(failure(text, None));
            };
            let agent = Agent { object: object.flatten(), args, entry: Some(w) };
            let may = {
                let tr = Translator::new(&self.prover.enc);
                let site =
                    Site { givens: &self.givens, now: w, reading: Reading::Certain, any_state: false, grown: None };
                let d = self.auth.possible(Actor::External, Verb::Invokes, Target::Method(id));
                allowed(&tr, &d, &Agent::default(), &values(&agent), site)
            };
            let text = format!("an implementation may bring it about that nobody outside may invoke {} then", x.path);
            if let Some(f) = self.show(&[], &may, &text)? {
                return Ok(Some(f));
            }
            let owed = self.owes_success(x, &agent, w)?;
            let text = format!("{} may refuse then: no `accepts if` is shown to hold", x.path);
            if let Some(f) = self.show(&[], &owed, &text)? {
                return Ok(Some(f));
            }
            // A promise that cannot be kept would prove anything. The history shows that this one can be
            // kept where everything is as it is there.
            if i > 0 && !finish.contains(&id) {
                let same = self.exactly(&h.worlds()[i], w, &[]);
                let grew = h.worlds()[i].objects.len() != there.len();
                let text = format!(
                    "implementations may leave {} different worlds, and that it can finish is not proved for all of them",
                    x.path
                );
                if grew {
                    return Ok(failure(text, None));
                }
                if let Some(f) = self.show(&[], &same, &text)? {
                    return Ok(Some(f));
                }
            }
            let Some(run) = self.run_whole(Actor::Method(id), w)? else {
                return Ok(failure(format!("what {} promises cannot be expressed", x.path), None));
            };
            let mut same = vec![];
            {
                let enc = &self.prover.enc;
                same.extend(run.agent.object.iter().zip(&agent.object).map(|(a, b)| enc.same(a, b)));
                same.extend(run.agent.args.iter().zip(&agent.args).map(|(a, b)| same_value(enc, a, b)));
            }
            self.prover.session.assert(&Term::and(same))?;
            self.committed(run.exit, Some(w))?;
            self.invariants(run.exit, false)?;
            if let (Some(Val::Obj(r)), Some(V::Elem(Some(e)))) = (&run.result, &inv.result) {
                if !there.contains(e) {
                    newcomers.insert(*e, r.clone());
                }
            }
            let entry = w;
            w = run.exit;
            ends.push((w, Past::Step(entry)));
            runs.push((Actor::Method(id), entry, run));
        }
        let mut vars = HashMap::new();
        for (v, e) in who {
            let old = matches!(e, Elem::Variant(..)) || there.contains(e);
            let x = newcomers.get(e).cloned().or_else(|| old.then(|| self.prover.enc.element(*e)));
            let Some(x) = x else {
                return Ok(failure("whom it is about arrives in it, and no action returns them", None));
            };
            vars.insert(*v, Val::Obj(x));
        }
        let Some(goal) = self.comes_about(body, &vars, &ends, &runs, 0) else {
            return Ok(failure("what it asks for cannot be told from what the actions promise", None));
        };
        self.show(&[], &goal, "the actions do not promise that this is where they lead")
    }

    /// The world has these objects and no other ordinary ones, and these values of whatever may change. Of
    /// what never changes only `known` is said.
    fn exactly(&self, world: &WorldValue, w: World, known: &[Fact]) -> Term {
        let (m, enc) = (self.m, &self.prover.enc);
        let ordinary = |e: &Elem| matches!(e, Elem::Object(c, _) if !enc.layout().is_finite(c.ty()));
        let objects: Vec<Elem> = world.objects.iter().map(|o| o.elem).filter(ordinary).collect();
        let mut all: Vec<Term> = objects.iter().map(|e| enc.live(w, &enc.element(*e))).collect();
        for t in enc.layout().families().into_iter().filter(|t| !enc.layout().is_finite(*t)) {
            let only = enc.each(pudding_smt::Quantifier::Forall, &Domain::Type(Ty::Named(t)), w, &mut |x| {
                Ok(Term::or(objects.iter().map(|e| enc.same(&x, &enc.element(*e)))))
            });
            all.push(only.expect("infallible body"));
        }
        let changing = world.facts.iter().filter(|((r, _), _)| m.relation(*r).mutable);
        let changing = changing.map(|(row, v)| (row, *v == Some(true)));
        for ((r, row), value) in changing.chain(known.iter().map(|(row, v)| (row, *v))) {
            let t = enc.tuple(*r, w, &row.iter().map(|e| enc.element(*e)).collect::<Vec<_>>());
            all.push(if value { t } else { Term::not(t) });
        }
        Term::and(all)
    }

    /// The formula, which asks for some history, is true of the one with these boundaries and
    /// invocations. `None` if that cannot be said here.
    fn comes_about(
        &self,
        e: &Expr,
        vars: &HashMap<VarId, Val>,
        ends: &[(World, Past)],
        runs: &[(Actor, World, Whole)],
        depth: usize,
    ) -> Option<Term> {
        if depth > 16 {
            return None;
        }
        let tr = Translator::new(&self.prover.enc);
        let go = |e: &Expr| self.comes_about(e, vars, ends, runs, depth + 1);
        let somewhere = |p: &Expr, value: bool| -> Option<Term> {
            if is_behavioral(self.m, p) {
                return None;
            }
            let at = |(w, past): &(World, Past)| {
                let env = Env { vars: vars.clone(), ..Env::new(*w, past.clone(), &self.givens) };
                // Nothing is true of somebody before they arrive.
                let there = vars.values().filter_map(|v| match v {
                    Val::Obj(o) => Some(self.prover.enc.live(*w, o)),
                    _ => None,
                });
                let there = Term::and(there.collect::<Vec<_>>());
                let t = tr.formula(p, &env).ok()?;
                Some(Term::and([there, if value { t } else { Term::not(t) }]))
            };
            // Whatever cannot be read at one boundary may be true at another.
            let some: Vec<Term> = ends.iter().filter_map(at).collect();
            (!some.is_empty()).then(|| Term::or(some))
        };
        match &e.kind {
            ExprKind::And(items) => items.iter().map(go).collect::<Option<Vec<_>>>().map(Term::and),
            ExprKind::Or(items) => {
                let some: Vec<Term> = items.iter().filter_map(go).collect();
                (!some.is_empty()).then(|| Term::or(some))
            }
            ExprKind::Temporal(Temporal::Reachable, p) => somewhere(p, true),
            ExprKind::Not(a) => match &a.kind {
                ExprKind::Temporal(Temporal::Always, p) => somewhere(p, false),
                ExprKind::Temporal(Temporal::Never, p) => somewhere(p, true),
                _ => None,
            },
            ExprKind::Read(r, args) => {
                let Definition::Derived(cases) = &self.m.relation(*r).definition else { return None };
                let [c] = &cases[..] else { return None };
                let env = Env { vars: vars.clone(), ..Env::new(ends[0].0, Past::None, &self.givens) };
                let mut inner = HashMap::new();
                for (p, a) in c.params.iter().zip(args) {
                    // An argument that depends on the moment would be read at the wrong one.
                    let ExprKind::Var(_) = a.kind else { return None };
                    inner.insert(*p, tr.value(a, &env).ok()?);
                }
                self.comes_about(&c.body, &inner, ends, runs, depth + 1)
            }
            ExprKind::ForStep { quantifier: Quantifier::Some, step, pattern, body } if !is_behavioral(self.m, body) => {
                let mut some = vec![];
                for (a, entry, run) in runs {
                    let t = target_of(*a)?;
                    let kinds: Vec<_> = [false, true]
                        .iter()
                        .filter_map(|x| Chosen::default().selection(&self.auth, pattern, t, *x))
                        .collect();
                    let around =
                        Around::new(HashMap::from([(*step, [(*entry, Past::None), (run.exit, Past::Step(*entry))])]));
                    let past = Past::Step(*entry);
                    let env =
                        Env { world: run.exit, past, vars: vars.clone(), givens: &self.givens, occurrences: &around };
                    let matches = Term::or(kinds.iter().map(|x| selected(&tr, x, &values(&run.agent), &env, true)));
                    if let Ok(t) = tr.formula(body, &env) {
                        some.push(Term::and([matches, t]));
                    }
                }
                (!some.is_empty()).then(|| Term::or(some))
            }
            _ => None,
        }
    }

    /// Facts that never change and cannot be like this: no start is admitted, or `live` can never
    /// be there.
    pub fn is_excluded(&mut self, facts: &[Fact], live: &[Elem]) -> Result<Option<crate::prover::Proof>, Trouble> {
        self.forget();
        let failed = self.apart(|s| {
            let name = s.name("fixed");
            let w = s.prover.world(&name, None)?;
            s.ground(w)?;
            let at_start = live.is_empty();
            for c in s.constraints.clone() {
                if matches!(c.timing, Timing::Stable | Timing::World)
                    || at_start && matches!(c.timing, Timing::Start | Timing::StartOrArrival)
                {
                    let past = if at_start { Past::Start } else { Past::None };
                    if let Ok(t) = Translator::new(&s.prover.enc).claim(c, &Env::new(w, past, &s.givens)) {
                        s.prover.session.assert_for(&c.id, &t)?;
                    }
                }
            }
            let enc = &s.prover.enc;
            let mut known = enc.identify(live);
            known.extend(live.iter().map(|x| enc.live(w, &enc.element(*x))));
            for ((r, row), value) in facts {
                let t = enc.tuple(*r, w, &row.iter().map(|x| enc.element(*x)).collect::<Vec<_>>());
                known.push(if *value { t } else { Term::not(t) });
            }
            s.show(&known, &Term::fals(), "")
        })?;
        if failed.is_some() {
            return Ok(None);
        }
        Ok(crate::prover::Proof::joint(self.used.values().flatten().cloned()))
    }

    // ---- Boundaries ----

    /// The start satisfies it, and so does the end of every step.
    fn boundaries(&mut self, p: &Part, e: &Expr) -> Tried {
        let inexpressible = "it cannot be expressed";
        let quiet = |s: &mut Self, w: World, past: Past, action: &str| -> Tried {
            let Some(vars) = s.identities(p, w, true)? else { return Ok(failure(inexpressible, None)) };
            let asked = RefCell::new(vec![]);
            let around = Around::at_exit(w, &asked);
            let goal = Translator::new(&s.prover.enc)
                .formula(e, &Env { world: w, past, vars, givens: &s.givens, occurrences: &around });
            let Ok(goal) = goal else { return Ok(failure(inexpressible, None)) };
            let none: Vec<Term> = asked.borrow().iter().map(|r| Term::not(r.name.clone())).collect();
            s.show(&none, &goal, action)
        };
        let failed = self.apart(|s| {
            let name = s.name("start");
            let w = s.prover.world(&name, None)?;
            s.ground(w)?;
            for c in s.constraints.clone() {
                if matches!(c.timing, Timing::Stable | Timing::World | Timing::Start | Timing::StartOrArrival) {
                    if let Ok(t) = Translator::new(&s.prover.enc).claim(c, &Env::new(w, Past::Start, &s.givens)) {
                        s.prover.session.assert_for(&c.id, &t)?;
                    }
                }
            }
            s.invariants(w, false)?;
            quiet(s, w, Past::Start, "a start")
        })?;
        if failed.is_some() {
            return Ok(failed);
        }
        let failed = self.apart(|s| {
            let w = s.commit_world()?;
            s.committed(w, Some(w))?;
            quiet(s, w, Past::Step(w), "a refused invocation")
        })?;
        if failed.is_some() {
            return Ok(failed);
        }
        // All that the outside caller may do in one operation, or else one part after the other.
        let used = self.used.clone();
        let a = Actor::External;
        let action = format!("one step by {}", self.auth.actor_path(a));
        let failed = self.apart(|s| {
            let Some((entry, run)) = s.outer_step(a)? else {
                return Ok(failure(&*action, Some(inexpressible.into())));
            };
            let Some(vars) = s.identities(p, run.exit, true)? else { return Ok(failure(inexpressible, None)) };
            let asked = RefCell::new(vec![]);
            let around = Around::at_exit(run.exit, &asked);
            let env = Env { world: run.exit, past: Past::Step(entry), vars, givens: &s.givens, occurrences: &around };
            let Ok(goal) = Translator::new(&s.prover.enc).formula(e, &env) else {
                return Ok(failure(inexpressible, None));
            };
            let below = s.beneath(a);
            s.whoever_delivers(a, &below, entry, &run, asked.into_inner(), &goal, &action)
        })?;
        if failed.is_none() {
            return Ok(None);
        }
        self.used = used;
        let kept = std::mem::replace(&mut self.givens, self.inside_givens.clone());
        let failed = self.part_by_part(p, e);
        self.givens = kept;
        failed
    }

    /// An operation is a sequence of invocations and other actions of the outside caller. The formula
    /// holds of its entry with nothing done, and each of them keeps it: about the entry, the instant and
    /// what was delivered so far. So it holds when the operation is committed.
    fn part_by_part(&mut self, p: &Part, e: &Expr) -> Tried {
        let inexpressible = "it cannot be expressed";
        let failed = self.apart(|s| {
            let w = s.commit_world()?;
            let Some(vars) = s.identities(p, w, true)? else { return Ok(failure(inexpressible, None)) };
            let asked = RefCell::new(vec![]);
            let around = Around::at_exit(w, &asked);
            let env = Env { world: w, past: Past::Step(w), vars, givens: &s.givens, occurrences: &around };
            let Ok(goal) = Translator::new(&s.prover.enc).formula(e, &env) else {
                return Ok(failure(inexpressible, None));
            };
            let none: Vec<Term> = asked.borrow().iter().map(|r| Term::not(r.name.clone())).collect();
            s.show(&none, &goal, "the entry of a step")
        })?;
        if failed.is_some() {
            return Ok(failed);
        }
        self.reached_as_well(&BTreeSet::from([Actor::External]))?;
        let mut failed = None;
        for a in self.outer_actors() {
            let action = format!("{} in one step", self.auth.actor_path(a));
            failed = self.apart(|s| {
                let entry = s.commit_world()?;
                let everything = s.change(&s.places(Actor::External), None, &Agent::default(), entry, None);
                let u = s.after(entry, everything)?;
                s.inside(entry, u)?;
                // What the outside caller does by itself is one part, what it invokes are others.
                let (run, below) = if a == Actor::External {
                    let own = s.auth.changes(a).into_iter().chain(s.auth.creates(a)).map(|d| d.place);
                    (s.run_within(a, u, &own.collect::<Vec<_>>())?, vec![])
                } else {
                    (s.run_whole(a, u)?, s.beneath(a))
                };
                let Some(run) = run else { return Ok(failure(&*action, Some(inexpressible.into()))) };
                let v = run.exit;
                let Some(vars) = s.identities(p, v, true)? else { return Ok(failure(inexpressible, None)) };
                let (earlier, asked) = (RefCell::new(vec![]), RefCell::new(vec![]));
                let past = Past::Step(entry);
                let (known, goal) = {
                    let tr = Translator::new(&s.prover.enc);
                    let around = Around::at_exit(u, &earlier);
                    let env = Env {
                        world: u,
                        past: past.clone(),
                        vars: vars.clone(),
                        givens: &s.givens,
                        occurrences: &around,
                    };
                    let Ok(before) = tr.formula(e, &env) else { return Ok(failure(inexpressible, None)) };
                    // It said nothing yet of whom this part introduces.
                    let there = vars.values().map(|x| match x {
                        Val::Obj(o) => s.prover.enc.live(u, o),
                        _ => Term::fals(),
                    });
                    let known = Term::implies(Term::and(there.collect::<Vec<_>>()), before);
                    let around = Around { begun: true, ..Around::at_exit(v, &asked) };
                    let env = Env { world: v, past, vars, givens: &s.givens, occurrences: &around };
                    let Ok(goal) = tr.formula(e, &env) else { return Ok(failure(inexpressible, None)) };
                    (known, goal)
                };
                let (earlier, asked) = (earlier.into_inner(), asked.into_inner());
                let mut links = vec![known];
                for r in &asked {
                    let before = r.before.clone().expect("the step has begun");
                    // Nobody delivers what is not there yet.
                    let there = Term::and(r.row.iter().map(|x| s.prover.enc.live(u, x)).collect::<Vec<_>>());
                    links.push(Term::implies(before.clone(), there));
                    for q in earlier.iter().filter(|q| q.effect == r.effect && q.local.is_some() == r.local.is_some()) {
                        let pairs = q.row.iter().zip(&r.row).chain(q.local.iter().zip(&r.local));
                        let same = Term::and(pairs.map(|(x, y)| s.prover.enc.same(x, y)).collect::<Vec<_>>());
                        links.push(Term::implies(same, Term::iff(q.name.clone(), before.clone())));
                    }
                }
                for t in links {
                    s.prover.session.assert(&t)?;
                }
                s.whoever_delivers(a, &below, u, &run, asked, &goal, &action)
            })?;
            if failed.is_some() {
                break;
            }
        }
        self.active.clear();
        Ok(failed)
    }

    /// [`Induction::reached`], and what follows rests on that as well as on what was used so far.
    fn reached_as_well(&mut self, above: &BTreeSet<Actor>) -> Result<(), Trouble> {
        let kept = self.used.clone();
        self.reached(above)?;
        for (k, v) in kept {
            self.used.entry(k).or_default().extend(v);
        }
        Ok(())
    }

    /// A successful step by `a`, with everything known at both ends.
    fn outer_step(&mut self, a: Actor) -> Result<Option<(World, Whole)>, Trouble> {
        let entry = self.commit_world()?;
        let Some(run) = self.run_whole(a, entry)? else { return Ok(None) };
        self.committed(run.exit, Some(entry))?;
        self.invariants(run.exit, false)?;
        Ok(Some((entry, run)))
    }

    /// Whose invocations there may be beneath one of `a`. That can include `a` itself: only cycles of
    /// required calls are ruled out, so a method may enter itself on other objects.
    pub(crate) fn beneath(&self, a: Actor) -> Vec<Actor> {
        let mut out: Vec<Actor> = vec![];
        let mut open = self.callees(a).to_vec();
        while let Some(c) = open.pop() {
            if !out.contains(&c) {
                out.push(c);
                open.extend(self.callees(c).iter().copied());
            }
        }
        out.sort();
        out
    }

    /// The payload fits a place, whose pins are told in terms of the agent.
    fn fits(&self, place: &Place, x: Actor, agent: &Agent, w: World, row: &[Obj]) -> Term {
        let mut env = Env::new(agent.entry.unwrap_or(w), Past::None, &self.givens);
        bind(if let Actor::Method(id) = x { Some(self.m.method(id)) } else { None }, agent, &mut env);
        let tr = Translator::new(&self.prover.enc);
        Term::and(
            place
                .args
                .iter()
                .zip(row)
                .map(|(pin, x)| match pin {
                    Pin::Any | Pin::Result => Term::tru(),
                    Pin::Receiver => agent.object.as_ref().map_or_else(Term::fals, |o| self.prover.enc.same(o, x)),
                    Pin::Is(e) if agent.entry.is_none() && reads_state(e) => Term::tru(),
                    Pin::Is(e) => tr.object(e, &env).map_or_else(|_| Term::tru(), |o| self.prover.enc.same(&o, x)),
                })
                .collect::<Vec<_>>(),
        )
    }

    /// Show `goal` whatever was delivered in the step. Either nothing was that it asks about, apart
    /// from what the contract promises, or somebody in the tree delivered one of the payloads. That
    /// method succeeded too, from an instant that agrees with the entry outside the tree's reach.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn whoever_delivers(
        &mut self,
        a: Actor,
        below: &[Actor],
        entry: World,
        run: &Whole,
        asked: Vec<Request>,
        goal: &Term,
        action: &str,
    ) -> Tried {
        self.promised_deliveries(run, &asked)?;
        let none: Vec<Term> = asked.iter().map(|r| Term::not(r.name.clone())).collect();
        let failed = self.show(&none, goal, action)?;
        if failed.is_some() || asked.is_empty() {
            return Ok(failed);
        }
        for r in &asked {
            for by in self.auth.actors() {
                let direct = self.auth.emits(by).into_iter().filter(|d| d.place.kind == PlaceKind::Effect(r.effect));
                // Invocations are what counts, not methods: one that runs beneath another of the same
                // method has its own receiver, arguments and entry.
                let mut runs: Vec<(Runs, Option<Host>)> = vec![];
                if by == a {
                    runs.push((Runs::Outer, r.local.as_ref().map(|_| Host::Itself)));
                }
                if below.contains(&by) {
                    match &r.local {
                        None => runs.push((Runs::Beneath, None)),
                        // For a local claim, the deliverer or somebody around it runs on the object.
                        Some(_) => {
                            runs.push((Runs::Beneath, Some(Host::Outer)));
                            runs.push((Runs::Beneath, Some(Host::Itself)));
                            let between = below.iter().copied().filter(|q| self.beneath(*q).contains(&by));
                            runs.extend(between.map(|q| (Runs::Beneath, Some(Host::Between(q)))));
                        }
                    }
                }
                for d in direct.collect::<Vec<_>>() {
                    for (place, around) in &runs {
                        let failed =
                            self.apart(|s| s.delivers(a, entry, run, by, &d, *place, *around, r, goal, action))?;
                        if failed.is_some() {
                            return Ok(failed);
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    /// A delivery that a contract promises takes place, and what it rules out does not. What a call has
    /// delivered when it returns counts for whoever called it (D53).
    fn promised_deliveries(&mut self, run: &Whole, asked: &[Request]) -> Result<(), Trouble> {
        let mut facts = vec![];
        for r in asked {
            for t in run.told.iter().filter(|t| t.effect == r.effect) {
                let enc = &self.prover.enc;
                let same = Term::and(t.row.iter().zip(&r.row).map(|(a, b)| enc.same(a, b)).collect::<Vec<_>>());
                let beneath = r.local.as_ref().map_or_else(Term::tru, |l| {
                    Term::or(t.around.iter().chain(&t.local).map(|o| enc.same(o, l)).collect::<Vec<_>>())
                });
                let made = Term::and([t.when.clone(), same.clone(), beneath].into_iter().chain(t.name.clone()));
                facts.push((t.ids.clone(), Term::implies(made, r.name.clone())));
                // Both speak of the same deliveries.
                let alike = match (&t.local, &r.local) {
                    (None, None) => Term::tru(),
                    (Some(a), Some(b)) => enc.same(a, b),
                    _ => Term::fals(),
                };
                if let (Some(name), true) = (&t.name, t.whole) {
                    let back = Term::and([same, alike, r.name.clone()]);
                    facts.push((vec![], Term::implies(back, name.clone())));
                }
            }
        }
        for (ids, f) in facts {
            if ids.is_empty() {
                self.prover.session.assert(&f)?;
            } else {
                self.assert_all(&ids, &f)?;
            }
        }
        Ok(())
    }

    /// Show `goal` if an invocation of `by`, the outer one or one beneath it, delivers the payload.
    #[allow(clippy::too_many_arguments)]
    fn delivers(
        &mut self,
        a: Actor,
        entry: World,
        run: &Whole,
        by: Actor,
        d: &Direct,
        place: Runs,
        around: Option<Host>,
        r: &Request,
        goal: &Term,
        action: &str,
    ) -> Tried {
        let lost = || Ok(failure(action, Some("it cannot be expressed".into())));
        let method = |a: Actor| if let Actor::Method(id) = a { Some(self.m.method(id)) } else { None };
        let outer = self.change(&self.places(a), method(a), &run.agent, entry, None);
        let mut known = vec![r.name.clone(), self.within(a, by, &run.agent, entry, r)];
        // Whoever is entered on the way knows its guards only of its own entry. What came later may
        // have changed whatever is within its reach.
        let (mut at, mut inside) = (entry, outer.clone());
        let mut between = None;
        if let Some(Host::Between(q)) = around {
            at = self.after(entry, outer.clone())?;
            let Some(Whole { agent, .. }) = self.run_whole(q, at)? else { return lost() };
            inside = narrowed(&outer, &self.change(&self.places(q), method(q), &agent, at, None));
            known.push(self.within(q, by, &agent, at, r));
            between = Some(agent);
        }
        let agent = match place {
            Runs::Outer => run.agent.clone(),
            Runs::Beneath => {
                at = self.after(at, inside)?;
                let Some(Whole { agent, .. }) = self.run_whole(by, at)? else { return lost() };
                agent
            }
        };
        {
            let tr = Translator::new(&self.prover.enc);
            let site = Site { givens: &self.givens, now: at, reading: Reading::Possible, any_state: true, grown: None };
            let row: Vec<Val> = r.row.iter().cloned().map(Val::Obj).collect();
            known.push(allowed(&tr, &d.decision, &agent, &row, site));
            known.push(self.fits(&d.place, by, &agent, at, &r.row));
            known.push(self.within(by, by, &agent, at, r));
        }
        if let (Some(around), Some(l)) = (around, &r.local) {
            let own = match around {
                Host::Outer => &run.agent,
                Host::Itself => &agent,
                Host::Between(_) => between.as_ref().expect("entered above"),
            };
            known.push(own.object.as_ref().map_or_else(Term::fals, |o| self.prover.enc.same(o, l)));
        }
        self.show(&known, goal, action)
    }

    /// The bounds of an invocation let `by`, at or beneath it, deliver the payload.
    fn within(&self, q: Actor, by: Actor, agent: &Agent, at: World, r: &Request) -> Term {
        let tr = Translator::new(&self.prover.enc);
        let places = self.auth.effects(q);
        let fits = Term::or(
            places.iter().filter(|p| p.kind == PlaceKind::Effect(r.effect)).map(|p| self.fits(p, q, agent, at, &r.row)),
        );
        let Actor::Method(id) = q else { return fits };
        let site = Site { givens: &self.givens, now: at, reading: Reading::Possible, any_state: true, grown: None };
        let row: Vec<Val> = r.row.iter().cloned().map(Val::Obj).collect();
        Term::and([
            fits,
            allowed(&tr, &self.auth.beneath(id, by, Verb::Generates, Target::Effect(r.effect)), agent, &row, site),
        ])
    }

    /// Somebody who was entered at `u` and did not refuse there.
    fn entered(&mut self, a: Actor, u: World) -> Result<Option<Agent>, Trouble> {
        let Some(agent) = self.agent(a, u, Some(u))? else { return Ok(None) };
        if let Actor::Method(id) = a {
            let off = self.prover.off.clone();
            let s = summary(
                &Translator::new(&self.prover.enc),
                self.m.method(id),
                &agent,
                None,
                &Answers::new(),
                u,
                u,
                &self.givens,
                &|id| off.contains(id),
            );
            for g in s.guards {
                self.assert_all(&g.ids, &Term::not(g.term))?;
            }
        }
        Ok(Some(agent))
    }

    // ---- Steps ----

    /// Other invocations may come before in the same operation, so nothing is known of the entry but what
    /// holds inside steps.
    fn steps_of(&mut self, p: &Part, step: VarId, pattern: &Pattern, body: &Expr) -> Tried {
        for a in self.outer_actors() {
            // An unlisted action is one with a receiver or without.
            let kinds: Vec<_> = target_of(a).map_or(vec![], |t| {
                [false, true].iter().filter_map(|x| p.chosen.selection(&self.auth, pattern, t, *x)).collect()
            });
            if kinds.is_empty() {
                continue;
            }
            let action = format!("one invocation of {}", self.auth.actor_path(a));
            let mut why = None;
            for entries in [Entries::Any, Entries::Reached] {
                let kept = self.used.clone();
                if entries == Entries::Reached {
                    self.reached_as_well(&BTreeSet::from([Actor::External]))?;
                }
                why = self.apart(|s| {
                    let (from, entry) = match entries {
                        Entries::Reached => s.instant()?,
                        _ => {
                            let u = s.entry(entries)?;
                            (u, u)
                        }
                    };
                    let Some(run) = s.run_whole(a, entry)? else {
                        return Ok(failure(&*action, Some("it cannot be expressed".into())));
                    };
                    s.inside(from, run.exit)?;
                    let Some(vars) = s.identities(p, run.exit, false)? else {
                        return Ok(failure("it cannot be expressed", None));
                    };
                    let around =
                        Around::new(HashMap::from([(step, [(entry, Past::None), (run.exit, Past::Step(entry))])]));
                    let past = Past::Step(entry);
                    let env = Env { world: run.exit, past, vars, givens: &s.givens, occurrences: &around };
                    let tr = Translator::new(&s.prover.enc);
                    let matches = Term::or(kinds.iter().map(|x| selected(&tr, x, &values(&run.agent), &env, true)));
                    let Ok(goal) = tr.formula(body, &env) else {
                        return Ok(failure("it cannot be expressed", None));
                    };
                    s.show(&[], &Term::implies(matches, goal), &action)
                })?;
                self.active.clear();
                if why.is_none() {
                    break;
                }
                self.used = kept;
            }
            if why.is_some() {
                return Ok(why);
            }
        }
        Ok(None)
    }

    // ---- Attempts ----

    /// Everyone who may attempt the effect does so in a world that satisfies the body. All that is
    /// known of that world is what was true when the actor was entered, less what it may change.
    /// The condition of a promised delivery is no help: the contract asks for one attempt that meets
    /// it and does not rule out others.
    fn attempts_of(&mut self, p: &Part, event: VarId, effect: EffectId, payload: &[VarId], body: &Expr) -> Tried {
        for a in self.auth.actors() {
            for d in self.auth.emits(a).into_iter().filter(|d| d.place.kind == PlaceKind::Effect(effect)) {
                let mut above = self.callers(a);
                if a == Actor::External {
                    above.insert(a);
                }
                let mut why = None;
                let mut fine = false;
                for entries in [Entries::Any, Entries::Reached] {
                    let kept = self.used.clone();
                    if entries == Entries::Reached {
                        self.reached_as_well(&above)?;
                    }
                    let action = format!("an attempt by {}", self.auth.actor_path(a));
                    let failed = self.apart(|s| {
                        let u = s.entry(entries)?;
                        let Some(agent) = s.entered(a, u)? else {
                            return Ok(failure(&*action, Some("it cannot be expressed".into())));
                        };
                        let method = if let Actor::Method(id) = a { Some(s.m.method(id)) } else { None };
                        let w = if a == Actor::External {
                            u
                        } else {
                            let change = s.change(&s.places(a), method, &agent, u, None);
                            s.after(u, change)?
                        };
                        let Some(mut vars) = s.identities(p, w, false)? else {
                            return Ok(failure("it cannot be expressed", None));
                        };
                        let mut row = vec![];
                        for v in payload {
                            let Some(x) = s.identity(*v, w, true)? else {
                                return Ok(failure("it cannot be expressed", None));
                            };
                            vars.insert(*v, x.clone());
                            row.push(x);
                        }
                        let around = Around::new(HashMap::from([(event, [(w, Past::None), (w, Past::None)])]));
                        let env = Env { world: w, past: Past::None, vars, givens: &s.givens, occurrences: &around };
                        let tr = Translator::new(&s.prover.enc);
                        let site = Site {
                            givens: &s.givens,
                            now: w,
                            reading: Reading::Possible,
                            any_state: false,
                            grown: None,
                        };
                        let may = allowed(&tr, &d.decision, &agent, &row, site);
                        let in_time = match a {
                            Actor::Method(id) => {
                                let t = Target::Effect(effect);
                                in_time(&tr, &s.auth, id, &agent, a, Verb::Generates, t, &row, site)
                            }
                            _ => vec![],
                        };
                        let Ok(goal) = tr.formula(body, &env) else {
                            return Ok(failure("it cannot be expressed", None));
                        };
                        for (id, t) in in_time {
                            s.assert_all(&[id], &t)?;
                        }
                        s.show(&[may], &goal, &action)
                    })?;
                    if entries == Entries::Reached && failed.is_some() {
                        self.used = kept;
                    }
                    self.active.clear();
                    if failed.is_none() {
                        fine = true;
                        break;
                    }
                    why = failed;
                }
                if !fine {
                    return Ok(why);
                }
            }
        }
        Ok(None)
    }

    // ---- Calls ----

    /// Every success of `a` made a call that its contract requires and that matches `b`, whichever
    /// arm accepted and whichever candidate ran.
    fn calls_of(&mut self, p: &Part, a: &Pattern, b: &Pattern) -> Tried {
        for x in self.auth.actors() {
            let Some(tests) = target_of(x).and_then(|t| p.chosen.selection(&self.auth, a, t, false)) else { continue };
            let action = format!("a success of {}", self.auth.actor_path(x));
            let Actor::Method(id) = x else { return Ok(failure(action, None)) };
            let method = self.m.method(id);
            let failed = self.apart(|s| {
                let u = s.entry(Entries::Any)?;
                let Some(agent) = s.entered(x, u)? else {
                    return Ok(failure(&*action, Some("it cannot be expressed".into())));
                };
                let Some(vars) = s.identities(p, u, false)? else { return Ok(failure("it cannot be expressed", None)) };
                let mut calls = vec![];
                for c in method.contract.calls.iter().filter(|c| !s.prover.off.contains(&c.id)) {
                    let mut own = Env::new(u, Past::None, &s.givens);
                    bind(Some(method), &agent, &mut own);
                    let tr = Translator::new(&s.prover.enc);
                    let env = Env { vars: vars.clone(), ..Env::new(u, Past::None, &s.givens) };
                    let mut all = vec![];
                    for call in [Some(&c.body.primary), c.body.backup.as_ref()].into_iter().flatten() {
                        let receiver = call.receiver.as_ref().map(|r| tr.object(r, &own)).transpose();
                        let args = call.args.iter().map(|e| tr.value(e, &own)).collect::<Res<Vec<Val>>>();
                        let targets = s.auth.dispatch(call);
                        let (Ok(receiver), Ok(args), false) = (receiver, args, targets.is_empty()) else {
                            all.push(Term::fals());
                            continue;
                        };
                        for t in targets {
                            let y = s.m.method(t);
                            let runs = match (receiver_classes(&s.prover.enc, y), &receiver) {
                                (Some((_, classes)), Some(o)) => s.prover.enc.in_classes(o, &classes),
                                _ => Term::tru(),
                            };
                            let object =
                                if matches!(y.receiver, Receiver::Instance(_)) { receiver.clone() } else { None };
                            let given = Agent { object, args: args.clone(), entry: None };
                            let matches = p
                                .chosen
                                .selection(&s.auth, b, Target::Method(t), false)
                                .map_or_else(Term::fals, |tests| selected(&tr, &tests, &values(&given), &env, false));
                            all.push(Term::implies(runs, matches));
                        }
                    }
                    calls.push((c.id.clone(), Term::and(all)));
                }
                let matches = {
                    let env = Env { vars, ..Env::new(u, Past::None, &s.givens) };
                    selected(&Translator::new(&s.prover.enc), &tests, &values(&agent), &env, true)
                };
                let mut some = vec![];
                for (id, t) in calls {
                    // It is made because the clause is in force.
                    let made = Term::bool_const(format!("made:{id}"));
                    s.assert_all(&[id], &made)?;
                    some.push(Term::and([made, t]));
                }
                s.show(&[matches], &Term::or(some), &action)
            })?;
            if failed.is_some() {
                return Ok(failed);
            }
        }
        Ok(None)
    }
}
