//! Formulas about histories (semantics.md, A8), read on one finite history.
//!
//! What a finite history says about such a formula is its value *so far*: `always`, `never`, `for
//! all step` and the like, and `A invokes B` hold until something breaks them, `reachable` and `for
//! some step` fail until something fulfills them. A longer history can only move the former to
//! false and the latter to true. So a formula made of the first kind is refuted by one history on
//! which it is false, a formula made of the second kind is witnessed by one on which it is true, and
//! nothing follows the other way. [`nature`] tells the kinds apart.
//!
//! The meaning exists twice: [`Reel`] writes it for the solver, over a history of the bounded
//! encoding, and [`Film`] computes it on a replayed history.

use crate::acts::{receiver_classes, same_value};
use crate::encode::*;
use crate::layout::Layout;
use crate::replay::{target_of, Confirmed, Sent};
use crate::trace::{Alt, History, Node, Sending};
use crate::translate::{construct, Env, Occurrences, Past, Translator, Val};
use crate::world::{settle, Before, Scene, WorldValue, V};
use pudding_sema::authority::{Actor, Authority, Part, Target, Test};
use pudding_sema::core::*;
use pudding_smt::Term;
use std::collections::{BTreeSet, HashMap};

/// What one history can show about a formula.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Nature {
    /// It says nothing about histories.
    Plain,
    /// About all histories: one history can refute it.
    Safety,
    /// About some history: one history can witness it.
    Reach,
    /// Both, or one inside the other.
    Mixed,
}

impl Nature {
    fn and(self, other: Nature) -> Nature {
        match (self, other) {
            (Nature::Plain, x) | (x, Nature::Plain) => x,
            (a, b) if a == b => a,
            _ => Nature::Mixed,
        }
    }
}

/// The formula speaks about histories, directly or through definitions.
pub fn is_behavioral(m: &Model, e: &Expr) -> bool {
    let mut found = e.flags.behavioral;
    e.walk(&mut |e| {
        found |= match &e.kind {
            ExprKind::Read(r, _) => m.relation(*r).behavioral,
            ExprKind::Temporal(..)
            | ExprKind::ForStep { .. }
            | ExprKind::ForEvent { .. }
            | ExprKind::ForMethod { .. }
            | ExprKind::Invokes(..) => true,
            _ => false,
        }
    });
    found
}

pub fn nature(m: &Model, e: &Expr) -> Nature {
    of(m, e, true, 0)
}

/// Definitions inside definitions are followed this far.
const DEPTH: usize = 16;

fn of(m: &Model, e: &Expr, positive: bool, depth: usize) -> Nature {
    if !is_behavioral(m, e) {
        return Nature::Plain;
    }
    if depth > DEPTH {
        return Nature::Mixed;
    }
    let atom = |safety: bool, inner: Option<&Expr>| match inner {
        Some(e) if is_behavioral(m, e) => Nature::Mixed,
        _ if safety == positive => Nature::Safety,
        _ => Nature::Reach,
    };
    let all = |items: &[Expr]| items.iter().fold(Nature::Plain, |n, e| n.and(of(m, e, positive, depth)));
    match &e.kind {
        ExprKind::Not(a) => of(m, a, !positive, depth),
        ExprKind::And(items) | ExprKind::Or(items) => all(items),
        ExprKind::Implies(a, b) => of(m, a, !positive, depth).and(of(m, b, positive, depth)),
        ExprKind::Quantified(Quantifier::All | Quantifier::Some, _, body) | ExprKind::ForMethod { body, .. } => {
            of(m, body, positive, depth)
        }
        ExprKind::Temporal(t, body) => atom(!matches!(t, Temporal::Reachable), Some(body)),
        ExprKind::ForStep { quantifier, body, .. } | ExprKind::ForEvent { quantifier, body, .. } => {
            atom(*quantifier == Quantifier::All, Some(body))
        }
        ExprKind::Invokes(..) => atom(true, None),
        ExprKind::Read(r, _) => {
            definitions(m, *r).into_iter().fold(Nature::Plain, |n, c| n.and(of(m, &c.body, positive, depth + 1)))
        }
        _ => Nature::Mixed,
    }
}

/// Every definition that reading the relation may lead to.
pub fn definitions(m: &Model, r: RelId) -> Vec<&Case> {
    match &m.relation(r).definition {
        Definition::Derived(cases) => cases.iter().collect(),
        Definition::Primitive(_) => vec![],
        Definition::Abstract => {
            let mut by: Vec<RelId> = m
                .types
                .iter()
                .filter_map(|t| m.entity(t.id))
                .flat_map(|e| &e.realizations)
                .filter(|(slot, by)| *slot == r && *by != r)
                .map(|x| x.1)
                .collect();
            by.sort();
            by.dedup();
            by.into_iter().flat_map(|r| definitions(m, r)).collect()
        }
    }
}

/// Clauses of an effect speak about its attempts; the same as a formula.
pub fn as_formula(m: &Model, c: &Claim) -> Claim {
    let (ClaimScope::Effect(effect), Timing::Attempt) = (c.scope, c.timing) else { return c.clone() };
    // The model has no such variable, and nothing asks for its name.
    let event = VarId(m.vars.len() as u32);
    let like = |kind: ExprKind| Expr { kind, ..c.formula.clone() };
    let body = Box::new(like(ExprKind::At(Side::Before, event, Box::new(c.formula.clone()))));
    let formula =
        like(ExprKind::ForEvent { quantifier: Quantifier::All, event, effect, payload: c.binders.clone(), body });
    Claim { formula, binders: vec![], ..c.clone() }
}

/// Values of method variables, with the object that has the method where the domain names one.
#[derive(Clone, Default)]
pub struct Chosen(pub HashMap<VarId, (MethodId, Option<Expr>)>);

impl Chosen {
    /// The tests by which a pattern selects an invocation. `None` if it never does.
    pub fn selection(&self, auth: &Authority, p: &Pattern, t: Target, is_static: bool) -> Option<Vec<Test>> {
        let PatternKind::Variable(v) = &p.kind else { return auth.selection(p, t, is_static) };
        let (id, on) = self.0.get(v)?;
        (t == Target::Method(*id)).then(|| on.iter().map(|e| Test::Is(Part::Arg(0), e.clone())).collect())
    }

    pub fn with(&self, v: VarId, x: MethodId, on: Option<Expr>) -> Chosen {
        let mut out = self.clone();
        out.0.insert(v, (x, on));
        out
    }
}

/// Methods that a method variable ranges over, and the object they are methods of. That object has to
/// be of the method's own type.
pub fn method_domain(auth: &Authority, d: &MethodDomain) -> Vec<(MethodId, Option<Expr>)> {
    let m = auth.model();
    let known =
        auth.actors().into_iter().filter_map(|a| if let Actor::Method(id) = a { Some(m.method(id)) } else { None });
    let fits = |x: &&Method| match d {
        MethodDomain::All => true,
        MethodDomain::Owner(o) => x.owner == *o,
        MethodDomain::Receiver(e) => {
            matches!(x.receiver, Receiver::Instance(_))
                && matches!((x.ty, &e.ty), (Some(t), Ty::Named(s)) if m.is_subtype(t, *s))
        }
    };
    let on = if let MethodDomain::Receiver(e) = d { Some((**e).clone()) } else { None };
    known.filter(fits).map(|x| (x.id, on.clone())).collect()
}

/// A part of a formula that speaks of successful invocations.
pub struct Spoken {
    /// The methods whose successes it may speak of.
    pub of: BTreeSet<MethodId>,
    /// Only of those that the outside caller makes, and not of calls inside of them.
    pub outer: bool,
}

/// All such parts. Those that may be about others are left out.
pub fn successes(auth: &Authority, e: &Expr) -> Vec<Spoken> {
    let m = auth.model();
    let (mut out, mut open, mut seen) = (vec![], vec![e], BTreeSet::new());
    let mut domains: HashMap<VarId, Vec<MethodId>> = HashMap::new();
    while let Some(e) = open.pop() {
        e.walk(&mut |e| match &e.kind {
            ExprKind::ForMethod { method, domain, .. } => {
                domains.insert(*method, method_domain(auth, domain).into_iter().map(|x| x.0).collect());
            }
            ExprKind::ForStep { pattern: p, .. } | ExprKind::Invokes(p, _) => {
                let of = match &p.kind {
                    PatternKind::Variable(v) => domains.get(v).map(|all| all.iter().copied().collect()),
                    _ => {
                        let selected = auth.actors().into_iter().filter(|a| {
                            target_of(*a).map_or(matches!(p.kind, PatternKind::Any), |t| {
                                [false, true].iter().any(|is_static| auth.selection(p, t, *is_static).is_some())
                            })
                        });
                        selected
                            .map(|a| if let Actor::Method(id) = a { Some(id) } else { None })
                            .collect::<Option<BTreeSet<_>>>()
                    }
                };
                out.extend(of.map(|of| Spoken { of, outer: matches!(e.kind, ExprKind::ForStep { .. }) }));
            }
            ExprKind::Read(r, _) if seen.insert(*r) => open.extend(definitions(m, *r).into_iter().map(|c| &c.body)),
            _ => {}
        });
    }
    out
}

/// The tests hold for an invocation with these values, receiver first. `unclear` stands for what
/// cannot be told.
pub fn selected(tr: &Translator, tests: &[Test], values: &[Val], env: &Env, unclear: bool) -> Term {
    let one = |t: &Test| match t {
        Test::Is(Part::Arg(i), e) => match (values.get(*i), tr.value(e, env)) {
            (Some(a), Ok(b)) => same_value(tr.enc, a, &b),
            (None, _) => Term::fals(),
            (_, Err(_)) => Term::bool(unclear),
        },
        Test::HasType(Part::Arg(i), t) => match values.get(*i) {
            Some(Val::Obj(x)) => tr.enc.in_classes(x, &tr.enc.layout().classes(*t)),
            _ => Term::fals(),
        },
        Test::Not(inner) => Term::not(selected(tr, inner, values, env, !unclear)),
        _ => Term::bool(unclear),
    };
    Term::and(tests.iter().map(one).collect::<Vec<_>>())
}

// ---- For the solver ----

/// The world before or after an occurrence.
#[derive(Clone)]
struct Moment<'h, 'm> {
    world: World,
    past: Past,
    at: Option<Ending<'h, 'm>>,
}

/// What ends at a moment, so that `generated` has a meaning there.
#[derive(Clone, Copy)]
enum Ending<'h, 'm> {
    /// The step before this boundary.
    Boundary(usize),
    /// An invocation that the outside caller made among others.
    Return(&'h Node<'m>),
}

/// A history up to its `end`-th world, read at a moment.
#[derive(Clone)]
pub struct Reel<'h, 'm> {
    h: &'h History<'m>,
    end: usize,
    at: Option<Ending<'h, 'm>>,
    chosen: Chosen,
    moments: HashMap<VarId, [Moment<'h, 'm>; 2]>,
}

impl<'h, 'm> Reel<'h, 'm> {
    pub fn new(h: &'h History<'m>, end: usize) -> Reel<'h, 'm> {
        Reel { h, end, at: Some(Ending::Boundary(end)), chosen: Chosen::default(), moments: HashMap::new() }
    }

    fn moment(&self, i: usize) -> Moment<'h, 'm> {
        Moment { world: self.h.world(i), past: self.h.past(i), at: Some(Ending::Boundary(i)) }
    }

    fn read(&self, tr: &Translator, m: &Moment<'h, 'm>, e: &Expr, env: &Env) -> Res<Term> {
        let there = Reel { at: m.at, ..self.clone() };
        tr.formula(
            e,
            &Env {
                world: m.world,
                past: m.past.clone(),
                vars: env.vars.clone(),
                givens: env.givens,
                occurrences: &there,
            },
        )
    }

    /// The formula at boundary `i`, if its participants live there: everybody whose identity is
    /// fixed, whether or not the formula mentions them (A8).
    fn boundary(&self, tr: &Translator, i: usize, e: &Expr, env: &Env) -> Res<(Term, Term)> {
        let at = self.moment(i);
        let mut vars: Vec<(&VarId, &Val)> = env.vars.iter().collect();
        vars.sort_by_key(|(v, _)| **v);
        let live = vars
            .into_iter()
            .filter_map(|(_, x)| if let Val::Obj(x) = x { Some(tr.enc.live(at.world, x)) } else { None });
        Ok((Term::and(live.collect::<Vec<_>>()), self.read(tr, &at, e, env)?))
    }

    fn values(&self, a: &Alt) -> Vec<Val> {
        a.agent.object.iter().cloned().map(Val::Obj).chain(a.agent.args.iter().cloned()).collect()
    }

    fn selects(&self, tr: &Translator, p: &Pattern, a: &Alt, env: &Env) -> Term {
        let tests =
            target_of(a.actor).and_then(|t| self.chosen.selection(&self.h.auth, p, t, a.agent.object.is_none()));
        // Not clear counts as selected for none of its uses; replay has the last word.
        tests.map_or_else(Term::fals, |t| selected(tr, &t, &self.values(a), env, false))
    }

    fn attempts<'n>(n: &'n Node<'m>, effect: EffectId, out: &mut Vec<&'n Sending>) {
        out.extend(n.sendings.iter().filter(|s| s.effect == effect));
        n.children.iter().for_each(|c| Self::attempts(c, effect, out));
    }

    /// Successful runs that match `a` and have no successful child that matches `b`.
    fn lacking(
        &self,
        tr: &Translator,
        n: &Node,
        a: &Pattern,
        b: &Pattern,
        path: &Term,
        env: &Env,
        out: &mut Vec<Term>,
    ) {
        let child = |c: &Node| Term::or(c.alts.iter().map(|x| Term::and([x.runs(), self.selects(tr, b, x, env)])));
        let has = Term::or(n.children.iter().map(child));
        for x in &n.alts {
            out.push(Term::and([path.clone(), x.runs(), self.selects(tr, a, x, env), Term::not(has.clone())]));
        }
        let path = Term::and([path.clone(), Term::or(n.alts.iter().map(|a| a.runs()))]);
        n.children.iter().for_each(|c| self.lacking(tr, c, a, b, &path, env, out));
    }
}

/// Deliveries of matching occurrences at or beneath a node, under a receiver if one is given.
#[allow(clippy::too_many_arguments)]
fn delivered(
    tr: &Translator,
    (alts, sendings, children): (&[Alt], &[Sending], &[Node]),
    effect: EffectId,
    row: &[Obj],
    local: Option<&Obj>,
    on_path: &Term,
    beneath: &Term,
    out: &mut Vec<Term>,
) {
    let own = local.map(|r| {
        Term::or(alts.iter().filter_map(|a| Some(Term::and([a.on.clone(), tr.enc.same(a.agent.object.as_ref()?, r)]))))
    });
    let beneath = own.map_or_else(|| beneath.clone(), |t| Term::or([beneath.clone(), t]));
    for s in sendings.iter().filter(|s| s.effect == effect) {
        let same = s.row.iter().zip(row).map(|(e, x)| tr.enc.same(&tr.enc.element(*e), x));
        out.push(Term::and([s.atom.clone(), on_path.clone(), beneath.clone()].into_iter().chain(same)));
    }
    for c in children {
        let path = Term::and([on_path.clone(), Term::or(c.alts.iter().map(|a| a.runs()))]);
        delivered(tr, (&c.alts, &c.sendings, &c.children), effect, row, local, &path, &beneath, out);
    }
}

/// What one invocation has delivered when it returns, itself or through successful calls. Nothing is
/// asked of whoever called it: a refusal further up comes later (D53).
pub(crate) struct Return<'a, 'm> {
    pub alts: &'a [Alt<'m>],
    pub sendings: &'a [Sending],
    pub children: &'a [Node<'m>],
}

impl<'a, 'm> Return<'a, 'm> {
    pub fn of(n: &'a Node<'m>) -> Return<'a, 'm> {
        Return { alts: &n.alts, sendings: &n.sendings, children: &n.children }
    }
}

impl Occurrences for Return<'_, '_> {
    fn formula(&self, tr: &Translator, e: &Expr, env: &Env) -> Res<Val> {
        let ExprKind::Generated { effect, args, local } = &e.kind else {
            return Err(Blocked::Construct { word: construct(e), span: e.span });
        };
        let row = args.iter().map(|a| tr.object(a, env)).collect::<Res<Vec<_>>>()?;
        let local = local.as_ref().map(|l| tr.object(l, env)).transpose()?;
        let mut out = vec![];
        let n = (self.alts, self.sendings, self.children);
        delivered(tr, n, *effect, &row, local.as_ref(), &Term::tru(), &Term::bool(local.is_none()), &mut out);
        Ok(Val::Bool(Term::or(out)))
    }
}

/// Successful steps of the last step that match a pattern under some values, for usability.
pub fn some_success(h: &History, k: usize, p: &Pattern, chosen: &Chosen, env: &Env, tr: &Translator) -> Term {
    let reel = Reel { chosen: chosen.clone(), ..Reel::new(h, k) };
    fn go(reel: &Reel, tr: &Translator, n: &Node, p: &Pattern, path: &Term, env: &Env, out: &mut Vec<Term>) {
        out.extend(n.alts.iter().map(|x| Term::and([path.clone(), x.runs(), reel.selects(tr, p, x, env)])));
        let path = Term::and([path.clone(), Term::or(n.alts.iter().map(|a| a.runs()))]);
        n.children.iter().for_each(|c| go(reel, tr, c, p, &path, env, out));
    }
    let mut out = vec![];
    go(&reel, tr, h.step(k), p, &Term::tru(), env, &mut out);
    Term::or(out)
}

fn quantified(q: Quantifier, cases: Vec<(Term, Term)>) -> Term {
    match q {
        Quantifier::All => Term::and(cases.into_iter().map(|(g, t)| Term::implies(g, t)).collect::<Vec<_>>()),
        _ => Term::or(cases.into_iter().map(|(g, t)| Term::and([g, t]))),
    }
}

impl Occurrences for Reel<'_, '_> {
    fn formula(&self, tr: &Translator, e: &Expr, env: &Env) -> Res<Val> {
        let blocked = || Err(Blocked::Construct { word: construct(e), span: e.span });
        Ok(Val::Bool(match &e.kind {
            ExprKind::Generated { effect, args, local } => {
                // Inside `old` it would be about the step before.
                let i = match self.at {
                    Some(Ending::Boundary(i)) if self.h.world(i) == env.world => i,
                    Some(Ending::Return(n)) if n.exit == env.world => return Return::of(n).formula(tr, e, env),
                    _ => return blocked(),
                };
                if i == 0 {
                    return Ok(Val::Bool(Term::fals()));
                }
                let row = args.iter().map(|a| tr.object(a, env)).collect::<Res<Vec<_>>>()?;
                let local = local.as_ref().map(|l| tr.object(l, env)).transpose()?;
                let mut out = vec![];
                let n = self.h.step(i);
                let path = Term::or(n.alts.iter().map(|a| a.runs()));
                let all = (&n.alts[..], &n.sendings[..], &n.children[..]);
                delivered(tr, all, *effect, &row, local.as_ref(), &path, &Term::bool(local.is_none()), &mut out);
                Term::or(out)
            }
            ExprKind::Temporal(t, body) => {
                let each = (0..=self.end).map(|i| self.boundary(tr, i, body, env)).collect::<Res<Vec<_>>>()?;
                match t {
                    Temporal::Always => quantified(Quantifier::All, each),
                    Temporal::Never => {
                        quantified(Quantifier::All, each.into_iter().map(|(g, t)| (g, Term::not(t))).collect())
                    }
                    Temporal::Reachable => quantified(Quantifier::Some, each),
                }
            }
            ExprKind::ForStep { quantifier, step, pattern, body } => {
                let mut cases = vec![];
                for j in 1..=self.end {
                    // Each invocation of the outside caller, from its own entry to its own exit. Where it is
                    // the whole step, these are the boundaries.
                    for (i, (on, n)) in self.h.step(j).outer().into_iter().enumerate() {
                        let some = n.alts.iter().map(|a| Term::and([a.runs(), self.selects(tr, pattern, a, env)]));
                        let matches = Term::and([on, Term::or(some.collect::<Vec<_>>())]);
                        if matches.is_false() {
                            continue;
                        }
                        let around = if i == 0 {
                            [self.moment(j - 1), self.moment(j)]
                        } else {
                            let entry = Moment { world: n.entry, past: Past::None, at: None };
                            [entry, Moment { world: n.exit, past: Past::Step(n.entry), at: Some(Ending::Return(n)) }]
                        };
                        let mut inner = self.clone();
                        inner.moments.insert(*step, around);
                        cases.push((matches, tr.formula(body, &Env { occurrences: &inner, ..env.clone() })?));
                    }
                }
                quantified(*quantifier, cases)
            }
            ExprKind::ForEvent { quantifier, event, effect, payload, body } => {
                let mut all = vec![];
                (1..=self.end).for_each(|j| Self::attempts(self.h.step(j), *effect, &mut all));
                let mut cases = vec![];
                for s in all {
                    let mut inner = self.clone();
                    // An attempt changes nothing.
                    let around = Moment { world: s.world, past: Past::None, at: None };
                    inner.moments.insert(*event, [around.clone(), around]);
                    let mut env = Env { occurrences: &inner, ..env.clone() };
                    env.vars.extend(payload.iter().zip(&s.row).map(|(v, e)| (*v, Val::Obj(tr.enc.element(*e)))));
                    cases.push((s.atom.clone(), tr.formula(body, &env)?));
                }
                quantified(*quantifier, cases)
            }
            ExprKind::ForMethod { quantifier, method, domain, body } => {
                let mut cases = vec![];
                for (x, on) in method_domain(&self.h.auth, domain) {
                    let fits = match (&on, receiver_classes(tr.enc, self.h.auth.model().method(x))) {
                        (Some(e), Some((_, classes))) => tr.enc.in_classes(&tr.object(e, env)?, &classes),
                        _ => Term::tru(),
                    };
                    let inner = Reel { chosen: self.chosen.with(*method, x, on), ..self.clone() };
                    cases.push((fits, tr.formula(body, &Env { occurrences: &inner, ..env.clone() })?));
                }
                quantified(*quantifier, cases)
            }
            ExprKind::At(side, v, body) => match self.moments.get(v) {
                Some(m) => self.read(tr, &m[usize::from(matches!(side, Side::After))], body, env)?,
                None => return blocked(),
            },
            ExprKind::Invokes(a, b) => {
                let mut out = vec![];
                (1..=self.end).for_each(|j| self.lacking(tr, self.h.step(j), a, b, &Term::tru(), env, &mut out));
                Term::not(Term::or(out))
            }
            _ => return blocked(),
        }))
    }
}

// ---- On a replayed history ----

#[derive(Clone)]
struct Still<'a> {
    now: &'a WorldValue,
    before: Before<'a>,
    at: Option<usize>,
    /// What an invocation that returned there had delivered.
    sent: Option<&'a [Sent]>,
}

/// A replayed history, read at boundary `at`.
#[derive(Clone)]
pub struct Film<'a> {
    history: &'a Confirmed,
    auth: &'a Authority<'a>,
    at: Option<usize>,
    chosen: Chosen,
    moments: HashMap<VarId, [Still<'a>; 2]>,
}

impl<'a> Film<'a> {
    /// The end of a history, with everything that happened before.
    pub fn scene(auth: &'a Authority<'a>, history: &'a Confirmed) -> Scene<'a> {
        let (now, before) = history.last();
        let film = Film {
            history,
            auth,
            at: Some(history.worlds().len() - 1),
            chosen: Chosen::default(),
            moments: HashMap::new(),
        };
        Scene { film: Some(Box::new(film)), ..Scene::new(Layout::new(auth.model()), now, before) }
    }

    fn still(&self, i: usize) -> Still<'a> {
        let worlds = self.history.worlds();
        Still {
            now: &worlds[i],
            before: if i == 0 { Before::Start } else { Before::World(&worlds[i - 1]) },
            at: Some(i),
            sent: None,
        }
    }

    fn read(&self, scene: &Scene<'a>, s: &Still<'a>, e: &Expr) -> Res<bool> {
        let film = Film { at: s.at, ..self.clone() };
        Scene {
            layout: scene.layout,
            now: s.now,
            before: s.before,
            vars: scene.vars.clone(),
            sent: s.sent,
            film: Some(Box::new(film)),
        }
        .truth(e)
    }

    fn with(&self, scene: &Scene<'a>, film: Film<'a>) -> Scene<'a> {
        Scene { film: Some(Box::new(film)), ..scene.clone() }
    }

    fn selects(&self, scene: &Scene<'a>, p: &Pattern, r: &crate::replay::Ran) -> Res<bool> {
        let Some(tests) = target_of(r.actor).and_then(|t| self.chosen.selection(self.auth, p, t, r.object.is_none()))
        else {
            return Ok(false);
        };
        let values: Vec<V> = r.object.iter().map(|x| V::Elem(Some(*x))).chain(r.args.iter().cloned()).collect();
        fn all(scene: &Scene, tests: &[Test], values: &[V]) -> Res<bool> {
            let unclear = || Err(Blocked::Internal("a pattern that cannot be evaluated".into()));
            for t in tests {
                let ok = match t {
                    Test::Is(Part::Arg(i), e) => match values.get(*i) {
                        Some(V::Elem(None)) | None => false,
                        Some(v) => scene.eval(e)? == *v,
                    },
                    Test::HasType(Part::Arg(i), t) => match values.get(*i) {
                        Some(V::Elem(Some(Elem::Object(c, _)))) => scene.layout.m.is_subtype(c.ty(), *t),
                        _ => false,
                    },
                    Test::Not(inner) => !all(scene, inner, values)?,
                    _ => return unclear(),
                };
                if !ok {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        all(scene, &tests, &values)
    }

    /// The attempts of an effect, each as a scene in which its event variable and payload have
    /// values.
    pub fn attempts(&self, scene: &Scene<'a>, event: VarId, effect: EffectId, payload: &[VarId]) -> Vec<Scene<'a>> {
        let all = self.history.tape().sent.iter().filter(|s| s.effect == effect);
        let one = |s: &'a Sent| {
            let around = Still { now: &s.world, before: Before::Nothing, at: None, sent: None };
            let mut film = self.clone();
            film.moments.insert(event, [around.clone(), around]);
            let mut inner = self.with(scene, film);
            inner.vars.extend(payload.iter().zip(&s.args).map(|(v, e)| (*v, V::Elem(Some(*e)))));
            inner
        };
        all.map(one).collect()
    }

    pub fn truth(&self, scene: &Scene<'a>, e: &Expr) -> Res<bool> {
        let blocked = || Err(Blocked::Construct { word: construct(e), span: e.span });
        let tape = self.history.tape();
        let judge = |q: Quantifier, cases: Vec<Res<bool>>| {
            if q == Quantifier::All {
                settle(cases, false).map(|b| !b)
            } else {
                settle(cases, true)
            }
        };
        Ok(match &e.kind {
            ExprKind::Generated { effect, args, local } => {
                let Some(i) = self.at.filter(|i| std::ptr::eq(&self.history.worlds()[*i], scene.now)) else {
                    return blocked();
                };
                let row = args.iter().map(|a| scene.elem(a)).collect::<Res<Vec<_>>>()?;
                let local = local.as_ref().map(|l| scene.elem(l)).transpose()?;
                let same = |s: &&Sent| {
                    s.step + 1 == i
                        && s.effect == *effect
                        && s.delivered
                        && s.args.iter().zip(&row).all(|(a, b)| Some(*a) == *b)
                };
                tape.sent.iter().filter(same).any(|s| local.is_none_or(|r| r.is_some_and(|r| s.beneath.contains(&r))))
            }
            ExprKind::Temporal(t, body) => {
                let mut cases = vec![];
                for i in 0..self.history.worlds().len() {
                    let s = self.still(i);
                    // The participants, mentioned or not.
                    if scene.vars.values().all(|x| !matches!(x, V::Elem(Some(x)) if !s.now.is_live(*x))) {
                        cases.push(self.read(scene, &s, body).map(|b| b != matches!(t, Temporal::Never)));
                    }
                }
                judge(if matches!(t, Temporal::Reachable) { Quantifier::Some } else { Quantifier::All }, cases)?
            }
            ExprKind::ForStep { quantifier, step, pattern, body } => {
                let mut cases = vec![];
                for r in tape.ran.iter().filter(|r| r.outer && !r.refused) {
                    if self.selects(scene, pattern, r)? {
                        let mut film = self.clone();
                        let around = if r.whole {
                            [self.still(r.step), self.still(r.step + 1)]
                        } else {
                            let entry = Still { now: &r.entry, before: Before::Nothing, at: None, sent: None };
                            let sent = Some(&r.delivered[..]);
                            [entry, Still { now: &r.exit, before: Before::World(&r.entry), at: None, sent }]
                        };
                        film.moments.insert(*step, around);
                        cases.push(self.with(scene, film).truth(body));
                    }
                }
                judge(*quantifier, cases)?
            }
            ExprKind::ForEvent { quantifier, event, effect, payload, body } => {
                let cases = self.attempts(scene, *event, *effect, payload).iter().map(|s| s.truth(body)).collect();
                judge(*quantifier, cases)?
            }
            ExprKind::ForMethod { quantifier, method, domain, body } => {
                let mut cases = vec![];
                for (x, on) in method_domain(self.auth, domain) {
                    if let Some(e) = &on {
                        let Some(Elem::Object(c, _)) = scene.elem(e)? else { continue };
                        let own = self.auth.model().method(x).ty;
                        // Every heir has an entry of its own.
                        if own != Some(c.ty()) {
                            continue;
                        }
                    }
                    let film = Film { chosen: self.chosen.with(*method, x, on), ..self.clone() };
                    cases.push(self.with(scene, film).truth(body));
                }
                judge(*quantifier, cases)?
            }
            ExprKind::At(side, v, body) => match self.moments.get(v) {
                Some(s) => self.read(scene, &s[usize::from(matches!(side, Side::After))], body)?,
                None => return blocked(),
            },
            ExprKind::Invokes(a, b) => {
                // What a refusal around it undid did not take place.
                let mut undone = vec![false; tape.ran.len()];
                for (i, r) in tape.ran.iter().enumerate().rev() {
                    for c in &r.calls {
                        undone[*c] = undone[i] || r.refused;
                    }
                }
                for (r, _) in tape.ran.iter().zip(&undone).filter(|(r, undone)| !r.refused && !**undone) {
                    if self.selects(scene, a, r)? {
                        let mut has = false;
                        for c in r.calls.iter().map(|c| &tape.ran[*c]).filter(|c| !c.refused) {
                            has |= self.selects(scene, b, c)?;
                        }
                        if !has {
                            return Ok(false);
                        }
                    }
                }
                true
            }
            _ => return blocked(),
        })
    }
}
