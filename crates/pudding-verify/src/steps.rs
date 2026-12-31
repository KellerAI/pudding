//! The step analysis: ties induction, histories and feasibility together.

use crate::acts::{bindings_in, tree_reach};
use crate::behavior::{as_formula, is_behavioral, nature, Film, Nature, Reel};
use crate::encode::{Elem, Encoding, Res};
use crate::engine::{blocked_text, Engine, Premises};
use crate::feasible::{feasible, owes_nothing, Entry, Feasible, Trap, HELP};
use crate::induct::{Entries, Failure, Induction, Kept, Subject};
use crate::judge::{givens_of, Base, Candidate, Feasibility, Settled, StepAnalysis};
use crate::layout::{Class, Openness};
use crate::observe::Observations;
use crate::occur::Fact;
use crate::parallel;
use crate::parts::Parts;
use crate::prover::{Coverage, Proof};
use crate::replay::{show, Confirmed};
use crate::result::{Check, *};
use crate::search::{Counterexample, Refutation};
use crate::session::Trouble;
use crate::shield::sized;
use crate::trace::{executable, History, Hunt, Hunted, Setting, ABSTRACT};
use crate::translate::{Env, Translator, Val};
use crate::world::{Hidden, V};
use pudding_sema::authority::{Actor, Authority, Finding, Obstacle, PlaceKind, Target};
use pudding_sema::core::*;
use pudding_smt::Term;
use pudding_util::profile;
use std::collections::BTreeSet;
use std::time::Duration;

/// Outer steps of histories, unless the options say otherwise.
pub const STEPS: u32 = 3;

/// Each query of an induction. What is not proved quickly is searched for instead.
const INDUCTION: Duration = Duration::from_secs(4);
/// Each query about a way to finish in worlds of any size. Without an answer the search still counts.
const UNBOUNDED: Duration = Duration::from_secs(1);
/// Each query of a search for a history.
const SEARCH: Duration = Duration::from_secs(5);

#[derive(Default)]
pub struct Steps {}

/// What histories have to respect, from the premises in force.
pub fn setting<'m>(e: &Engine<'m>) -> Setting<'m> {
    setting_of(&e.premises())
}

fn setting_of<'m>(e: &Premises<'m>) -> Setting<'m> {
    let (constraints, _) = e.constraints();
    Setting {
        m: e.m,
        policies: e.policies(),
        off: e.off.clone(),
        givens: e.givens.clone(),
        constraints,
        start: e.options.start.as_ref(),
        anywhere: None,
        only: None,
        loose: false,
        steady: vec![],
        wide: false,
        still: false,
        defined: false,
        brief: false,
        slice: None,
        order: 0,
        strict: false,
        handles: None,
        scope: e.options.scope,
        steps: e.options.steps.unwrap_or(STEPS) as usize,
        timeout: e.options.share(SEARCH),
        seed: e.options.seed,
    }
}

/// Kinds of identities that are tried for a claim that some history exists.
const KINDS: usize = 64;

impl Steps {
    /// A claim about histories or occurrences. `proved` are proofs that together settle it.
    fn histories<'m>(
        &self,
        e: &mut Engine<'m>,
        hunt: &mut Hunt<'m>,
        proofs: &mut Induction,
        claim: &Claim,
        proved: Option<Vec<Proof>>,
    ) -> Result<Settled, VerifyError> {
        let _phase = profile::span("claims about histories");
        let m = e.m;
        let c = as_formula(m, claim);
        let (_, omitted) = e.constraints();
        match nature(m, &c.formula) {
            Nature::Mixed => {
                return Ok(Settled::Open(Limitation::new(
                    Limit::Steps,
                    "it combines claims about all histories with claims about some history",
                )))
            }
            Nature::Reach => return self.witnesses(e, hunt, proofs, &c, &omitted),
            Nature::Plain | Nature::Safety => {}
        }
        let shown = match proved.and_then(Proof::joint) {
            Some(p) => Ok(p),
            None => proofs.every_history(&c)?,
        };
        let why = match shown {
            Ok(p) => {
                let parts = proofs.about_successes(&c);
                let mut used = None;
                if !parts.is_empty() {
                    let target = |h: &History<'m>, set: &Setting<'m>, k: usize| {
                        let env = Env::new(h.world(k), h.past(k), &set.givens);
                        parts
                            .iter()
                            .map(|p| p.is_used(h, k, &env, &Translator::new(&h.enc)))
                            .collect::<Res<Vec<_>>>()
                            .map(Term::or)
                    };
                    // The proof stands whether or not there is room to look for a use of it.
                    let seen = sized(|| hunt.reaches(1, &target)).unwrap_or(Ok(None))?;
                    used = Some(omitted.is_empty() && seen.is_some());
                }
                return Ok(Settled::Shown(p, "it holds of every history".into(), used));
            }
            Err(f) => f,
        };
        let gave_up = why.unknown.as_ref().map_or(String::new(), |u| format!(" (the solver gave up: {u})"));
        let action = format!("no proof: {} may break it{gave_up}", why.action);
        if !omitted.is_empty() {
            return Ok(Settled::Open(Limitation::new(
                Limit::Constraint,
                format!("{action}, and these constraints could not be used: {}", omitted.join(", ")),
            )));
        }
        let target = |h: &History<'m>, set: &Setting<'m>, k: usize| {
            let reel = Reel::new(h, k);
            let env = Env { occurrences: &reel, ..Env::new(h.world(k), h.past(k), &set.givens) };
            Ok(Term::not(Translator::new(&h.enc).claim(&c, &env)?))
        };
        let text = match hunt.find(0, &target)? {
            Hunted::Found(history) => {
                return Ok(match Refutation::trace(e.layout(), &history, claim) {
                    Ok(r) => Settled::Refuted(r),
                    Err(_) => Settled::Open(unconfirmed(e.m, &claim.formula)),
                });
            }
            Hunted::Blocked(b) => return Ok(Settled::Open(blocked(e, &b))),
            Hunted::Broken(why) => {
                return Ok(Settled::Open(Limitation::new(
                    Limit::Replay,
                    format!("a history was found, but running it failed: {why}"),
                )))
            }
            Hunted::Unknown(why) => format!("the search for a history was not finished: {why}"),
            Hunted::Nothing(k) => {
                format!("no history of up to {k} steps and {} objects per type does so", hunt.set.scope)
            }
        };
        let out = hunt.left_out();
        let left_out = if out.is_empty() { String::new() } else { format!("; not tried: {}", out.join(", ")) };
        Ok(Settled::Open(Limitation::new(Limit::Induction, format!("{action}, but {text}{left_out}"))))
    }

    /// For all identities, some history: replayed histories for each kind of choice of identities,
    /// and for each way in which what never changes can matter to them.
    ///
    /// Why these suffice. Renaming identities within a class turns a legal history into a legal
    /// history: nothing in a model names an identity, apart from participants, enum values and
    /// observed objects, and those are tried one by one. So a history found for some choice serves
    /// every choice of the same classes with the same ones equal.
    ///
    /// Identities are the same objects in every history, and facts that never change are not up to
    /// a history either. A history counts only for the values of such facts that it depends on,
    /// about whatever object, and the others are looked for one by one, see [`Fixed`]. Only what the
    /// constraints exclude is left out. Seals are kept by the bounded encoding.
    ///
    /// What nobody declared might not be there, so a history must not use it, and it might be
    /// there, so a history must not depend on its absence either. An identity of an undeclared type
    /// needs a proof, see [`Induction::is_forced`].
    ///
    /// The verdict rests on what makes this list of choices complete, and [`Coverage`] says what that
    /// is. What the constraints exclude is proved, with its own premises.
    fn witnesses<'m>(
        &self,
        e: &Engine<'m>,
        hunt: &mut Hunt<'m>,
        proofs: &mut Induction,
        c: &Claim,
        omitted: &[String],
    ) -> Result<Settled, VerifyError> {
        let m = e.m;
        let open = |code: Limit, text: String| Ok(Settled::Open(Limitation::new(code, text)));
        if !omitted.is_empty() {
            return open(Limit::Constraint, format!("these constraints could not be used: {}", omitted.join(", ")));
        }
        // The identities, and what has to come about for them.
        let mut binders = c.binders.clone();
        let mut wanted: Vec<(Vec<VarId>, Expr)> = vec![];
        fn split(m: &Model, e: &Expr, over: Vec<VarId>, out: &mut Vec<(Vec<VarId>, Expr)>) -> Result<(), &'static str> {
            match &e.kind {
                ExprKind::And(items) => items.iter().try_for_each(|e| split(m, e, over.clone(), out)),
                ExprKind::Quantified(Quantifier::All, v, body) => split(m, body, [over, vec![*v]].concat(), out),
                // Without its condition it says more.
                ExprKind::Implies(guard, rest) if !is_behavioral(m, guard) => split(m, rest, over, out),
                _ => {
                    // What is true at the end of one history need not be true elsewhere.
                    let mut state = false;
                    fn look(m: &Model, e: &Expr, state: &mut bool) {
                        match &e.kind {
                            ExprKind::And(items) | ExprKind::Or(items) => items.iter().for_each(|e| look(m, e, state)),
                            ExprKind::Not(a) | ExprKind::Quantified(Quantifier::Some, _, a) => look(m, a, state),
                            ExprKind::Quantified(..) => *state = true,
                            _ => *state |= !is_behavioral(m, e) || matches!(e.kind, ExprKind::Implies(..)),
                        }
                    }
                    look(m, e, &mut state);
                    if chooses_object(m, e) {
                        return Err(
                            "it asks for an object that something can happen to, and a start need not have one",
                        );
                    }
                    if state {
                        return Err("it mixes what some history reaches with what is true at the moment");
                    }
                    out.push((over, e.clone()));
                    Ok(())
                }
            }
        }
        if let Err(why) = split(m, &c.formula, vec![], &mut wanted) {
            return open(Limit::Steps, why.into());
        }
        let mut found = vec![];
        let mut coverage = Coverage::default();
        let mut forced: Vec<Proof> = vec![];
        let mut undeclared = false;
        for (more, body) in wanted {
            binders.truncate(c.binders.len());
            binders.extend(more);
            for kind in self.kinds(e, c, &binders, &mut coverage) {
                let Some(kind) = kind else {
                    return open(Limit::Bound, "there are too many kinds of identities to try".into());
                };
                if kind.iter().any(|x| matches!(x, Elem::Object(Class::Unknown(_), _))) {
                    let shown = match (&binders[..], &kind[..]) {
                        ([v], [Elem::Object(class, _)]) => proofs.is_forced(&body, *v, *class)?,
                        _ => None,
                    };
                    let Some(p) = shown else {
                        return open(Limit::Bound, "an undeclared descendant may narrow what its actions do, and no action was found that promises this for every descendant and is proved to finish in worlds of any size; close the family or add such a promise".into());
                    };
                    forced.push(p);
                    undeclared = true;
                    continue;
                }
                let whom = binders
                    .iter()
                    .zip(&kind)
                    .map(|(v, x)| format!("{} = {}", m.var(*v).name, name_of(e, *x)))
                    .collect::<Vec<_>>()
                    .join(", ");
                let whom = if whom.is_empty() { String::new() } else { format!(" for {whom}") };
                let mut fixed = Fixed {
                    e,
                    binders: &binders,
                    kind: &kind,
                    body: &body,
                    whom,
                    tries: 0,
                    found: vec![],
                    excluded: vec![],
                    coverage: &mut coverage,
                };
                let seen = e.options.start.as_ref().map(|s| fixed_by(m, s)).unwrap_or_default();
                if let Err(why) = fixed.cover(hunt, proofs, seen, None)? {
                    return Ok(Settled::Open(why));
                }
                found.append(&mut fixed.found);
                forced.append(&mut fixed.excluded);
            }
        }
        let promised = if !undeclared { "" } else { ", and it is certain for undeclared descendants" };
        let facts = coverage.facts.iter().cloned().collect::<Vec<_>>().join(", ");
        let split = if facts.is_empty() { String::new() } else { format!(", and for each possible value of {facts}") };
        let how = format!(
            "a route that every implementation takes was found for every kind of declared identity ({}){split}{promised}",
            found.len()
        );
        forced.push(Proof::by_witnesses(&found, coverage));
        Ok(Settled::Shown(Proof::joint(forced).expect("at least one"), how, None))
    }

    /// Choices of identities that differ in classes, in which are equal or in which are observed.
    /// The last is `None` if they are not all.
    fn kinds(&self, e: &Engine, c: &Claim, binders: &[VarId], coverage: &mut Coverage) -> Vec<Option<Vec<Elem>>> {
        let (m, layout) = (e.m, e.layout());
        let auth = Authority::with(m, e.policies());
        // Observed objects come first among those of their class.
        let start = e.options.start.as_ref();
        let named = |class: Class| match class {
            Class::Exact(t) => start.and_then(|s| s.populations.get(&t)).map_or(0, |p| p.instances.len() as u32),
            Class::Unknown(_) => 0,
        };
        let complete = |class: Class| {
            let create = |a: &Actor| !auth.possible(*a, Verb::Creates, Target::New(class.ty())).is_never();
            start.is_some_and(|s| s.closes(class)) && !auth.actors().iter().any(create)
        };
        let mut full: BTreeSet<TypeId> = BTreeSet::new();
        let mut out: Vec<Vec<Elem>> = vec![vec![]];
        for (i, v) in binders.iter().enumerate() {
            let Ty::Named(t) = &m.var(*v).ty else { return vec![None] };
            let mut next = vec![];
            for row in &out {
                if let TypeKind::Enum(names) = &m.ty(*t).kind {
                    next.extend((0..names.len()).map(|n| [row.clone(), vec![Elem::Variant(*t, n)]].concat()));
                    continue;
                }
                let classes = match layout.receiver(*v) {
                    Some(t) if i == 0 && c.binders.first() == Some(v) => layout.covered(t, &c.covers),
                    _ => layout.classes(*t),
                };
                for class in classes {
                    if let Class::Unknown(t) = class {
                        if !may_be_undeclared(e, t) {
                            coverage.rests_on.extend(seal_of(e, t));
                            continue;
                        }
                    }
                    if matches!(class, Class::Exact(t) if layout.is_finite(t)) {
                        next.push([row.clone(), vec![Elem::Object(class, 0)]].concat());
                        continue;
                    }
                    // An observed one, one that is chosen already, or a new one.
                    let known = row
                        .iter()
                        .filter_map(|x| if let Elem::Object(k, n) = x { (*k == class).then_some(*n + 1) } else { None })
                        .max()
                        .unwrap_or(0)
                        .max(named(class));
                    if complete(class) {
                        full.insert(class.ty());
                    }
                    let n = known + u32::from(!complete(class));
                    if n > hunt_scope(e).max(named(class)) {
                        return vec![None];
                    }
                    next.extend((0..n).map(|n| [row.clone(), vec![Elem::Object(class, n)]].concat()));
                }
            }
            out = next;
            if out.len() > KINDS {
                return vec![None];
            }
        }
        full.into_iter().for_each(|t| coverage.rests_on.extend(keeps_out(e, t)));
        out.into_iter().map(Some).collect()
    }

    /// Look for a history that breaks the goal; otherwise say why the proof fails.
    fn classify<'m>(
        &self,
        e: &Engine<'m>,
        hunt: &mut Hunt<'m>,
        c: &'m Claim,
        why: &Failure,
    ) -> Result<Settled, VerifyError> {
        let _phase = profile::span("refutation or limit");
        let gave_up = why.unknown.as_ref().map_or(String::new(), |u| format!(" (the solver gave up: {u})"));
        let action = format!("{} may break it{gave_up}", why.action);
        let (_, omitted) = e.constraints();
        if !omitted.is_empty() {
            return Ok(Settled::Open(Limitation::new(
                Limit::Constraint,
                format!("{action}, and these constraints could not be used: {}", omitted.join(", ")),
            )));
        }
        let target = |h: &History<'m>, set: &Setting<'m>, k: usize| {
            let env = Env::new(h.world(k), h.past(k), &set.givens);
            Ok(Term::not(Translator::new(&h.enc).claim(c, &env)?))
        };
        hunt.about(Some(c));
        let found = sized(|| hunt.find(1, &target));
        hunt.about(None);
        let found = match found {
            Ok(found) => found?,
            Err(why) => return Ok(Settled::Open(Limitation::new(why.code, format!("{action}, but {}", why.text)))),
        };
        let limitation = match found {
            Hunted::Found(history) => {
                return Ok(match Refutation::trace(e.layout(), &history, c) {
                    Ok(r) => Settled::Refuted(r),
                    Err(_) => Settled::Open(unconfirmed(e.m, &c.formula)),
                });
            }
            Hunted::Blocked(b) => return Ok(Settled::Open(blocked(e, &b))),
            Hunted::Broken(why) => {
                return Ok(Settled::Open(Limitation::new(
                    Limit::Replay,
                    format!("a history was found, but running it failed: {why}"),
                )))
            }
            Hunted::Unknown(why) => format!("the search for a history was not finished: {why}"),
            Hunted::Nothing(k) => {
                format!("no history of up to {k} steps and {} objects per type does so", hunt.set.scope)
            }
        };
        let out = hunt.left_out();
        let left_out = if out.is_empty() { String::new() } else { format!("; not tried: {}", out.join(", ")) };
        let limitation = Limitation::new(Limit::Induction, format!("{action}, but {limitation}{left_out}"));
        // One step from anywhere, to show what is missing.
        let mut goals: Vec<&Claim> = e.proven.iter().map(|(c, _)| *c).collect();
        goals.push(c);
        let mut near = Hunt::new(Setting { anywhere: Some(goals), steps: 1, ..setting(e) });
        // It only illustrates, so nothing depends on whether it fits into memory.
        if let Hunted::Found(history) = if_it_fits(|| near.find(1, &target))? {
            if let Some(shown) = Counterexample::at_end(e.layout(), &history, c) {
                let note = Some("the first world meets the constraints, but it is not known to be reachable".into());
                return Ok(Settled::Unreached(limitation, Box::new(Counterexample { note, ..shown })));
            }
        }
        Ok(Settled::Open(limitation))
    }
}

/// Do one piece of work. A search in it that is too large, or a solver that was lost, is the inner
/// error: what depends on this piece stays open, and everything else is as if it had not been tried.
/// The caller must not use again what the piece worked on with a solver.
fn alone<T>(work: impl FnOnce() -> Result<T, VerifyError>) -> Result<Result<T, Limitation>, VerifyError> {
    match sized(work) {
        Err(why) => Ok(Err(why)),
        Ok(Err(VerifyError::Solver(e))) if e.is_lost() => {
            Ok(Err(Limitation::new(Limit::Solver, format!("the solver could not decide: {e}"))))
        }
        Ok(done) => done.map(Ok),
    }
}

/// The same histories, not built yet.
fn renew<'m>(e: &mut Engine<'m>, hunt: &mut Hunt<'m>) {
    e.other_checks += hunt.checks();
    let set = crate::trace::copy(&hunt.set);
    *hunt = Hunt::new(set);
}

/// A search that only adds to what is known already.
fn if_it_fits(search: impl FnOnce() -> Result<Hunted, Trouble>) -> Result<Hunted, Trouble> {
    sized(search).unwrap_or_else(|why| Ok(Hunted::Unknown(why.text)))
}

/// Whether the formula asks, outside of `reachable` and the like, for some object of a type that may
/// have none. One history with such an object says nothing about the starts without any.
fn chooses_object(m: &Model, e: &Expr) -> bool {
    match &e.kind {
        ExprKind::And(items) | ExprKind::Or(items) => items.iter().any(|e| chooses_object(m, e)),
        ExprKind::Not(a) => chooses_object(m, a),
        ExprKind::Quantified(Quantifier::Some, v, body) => {
            let always = matches!(&m.var(*v).ty, Ty::Named(t) if m.entity(*t).is_none() || crate::layout::Layout::new(m).is_finite(*t));
            !always || chooses_object(m, body)
        }
        _ => false,
    }
}

/// There may be types directly below `t` that nobody declared.
fn may_be_undeclared(e: &Engine, t: TypeId) -> bool {
    match e.layout().openness(t) {
        Openness::Open => true,
        Openness::Sealed(all) => all.iter().all(|i| e.off.contains(&e.m.seals[*i].id)),
        Openness::Never => false,
    }
}

/// The seal in force without which undeclared types directly below `t` would be possible.
fn seal_of(e: &Engine, t: TypeId) -> Option<String> {
    match e.layout().openness(t) {
        Openness::Sealed(all) => all.iter().map(|i| &e.m.seals[*i].id).find(|id| !e.off.contains(*id)).cloned(),
        _ => None,
    }
}

/// Rules that together keep everyone from creating objects of a type that nobody can create. Each is
/// needed if the others are all there is.
fn keeps_out(e: &Engine, t: TypeId) -> Vec<String> {
    let mut options = e.policies();
    let mut needed = vec![];
    for id in crate::induct::bounding(e.m).into_iter().filter(|id| !e.off.contains(id)) {
        let without = options.without.clone();
        options.without.insert(id.clone());
        let auth = Authority::with(e.m, options.clone());
        if auth.actors().iter().any(|a| !auth.possible(*a, Verb::Creates, Target::New(t)).is_never()) {
            options.without = without;
            needed.push(id);
        }
    }
    needed
}

fn name_of(e: &Engine, x: Elem) -> String {
    match x {
        Elem::Variant(t, i) => match &e.m.ty(t).kind {
            TypeKind::Enum(names) => format!("{}.{}", e.m.ty(t).path, names[i]),
            TypeKind::Entity(_) => unreachable!("an enum value"),
        },
        Elem::Object(class, _) if e.layout().is_finite(class.ty()) => e.m.ty(class.ty()).path.clone(),
        Elem::Object(class, i) => {
            let seen = e.options.start.as_ref().and_then(|s| s.names().remove(&x));
            seen.unwrap_or_else(|| format!("{}{}", e.layout().short_name(class), i + 1))
        }
    }
}

/// Relations whose values are the same in all worlds and that no definition gives.
fn is_fixed(m: &Model, r: RelId) -> bool {
    let r = m.relation(r);
    !r.mutable && !matches!(r.definition, Definition::Derived(_))
}

/// The values that an observed start gives to what never changes.
fn fixed_by(m: &Model, seen: &Observations) -> Vec<Fact> {
    let all = seen.relations.iter().filter(|(r, _)| is_fixed(m, **r));
    all.flat_map(|(r, rows)| rows.rows.iter().map(|(row, value)| ((*r, row.clone()), *value))).collect()
}

/// Ways that are tried before giving up on finding one that every implementation goes.
const ROUTES: usize = 6;

/// Why other implementations need not do what this history shows.
fn who_may_refuse(m: &Model, h: &Confirmed) -> String {
    let mut all: Vec<String> = vec![];
    for inv in &h.script().1 {
        let text = match inv.actor {
            Actor::Method(id) => {
                let x = m.method(id);
                if x.contract.accepts.is_empty() {
                    format!("{} may refuse, because it has no `accepts if`", x.path)
                } else {
                    format!("{} may refuse, because no `accepts if` holds at its entry", x.path)
                }
            }
            _ => "a step of it is something that the outside caller does by itself".to_string(),
        };
        if !all.contains(&text) {
            all.push(text);
        }
    }
    all.join(", and ")
}

/// Histories that are tried for one kind of identities.
const TRIES: usize = 64;

/// Looks for a history for every way in which facts that never change can matter, for one choice of
/// identities.
///
/// A replayed history is evaluated again with all such facts left open. What it cannot do without
/// is what it depends on: it serves every configuration that agrees with it there. The others
/// differ from it in a first such fact, and are looked for with that fact and those before it
/// settled. Objects of a class are interchangeable apart from such facts, and there are always more
/// of them, so that a configuration can be matched with the objects of a history in any way.
struct Fixed<'a, 'm> {
    e: &'a Engine<'m>,
    binders: &'a [VarId],
    kind: &'a [Elem],
    body: &'a Expr,
    /// The choice, for people.
    whom: String,
    tries: usize,
    found: Vec<Confirmed>,
    /// Why some values are impossible.
    excluded: Vec<Proof>,
    coverage: &'a mut Coverage,
}

impl<'m> Fixed<'_, 'm> {
    /// Histories for every configuration in which `known` holds. `near` is one for others.
    fn cover(
        &mut self,
        hunt: &mut Hunt<'m>,
        proofs: &mut Induction,
        known: Vec<Fact>,
        near: Option<&str>,
    ) -> Result<Result<(), Limitation>, VerifyError> {
        let given = match near {
            None => String::new(),
            Some(_) => format!(" if {}", known.iter().map(|f| self.text(f)).collect::<Vec<_>>().join(" and ")),
        };
        let open = |code: Limit, text: String| {
            let near = near.map_or(String::new(), |h| format!("; each value of what never changes needs a history of its own, and the one that was found is for other values: {h}"));
            Ok(Err(Limitation::new(code, format!("{text}{near}"))))
        };
        self.tries += 1;
        if self.tries > TRIES {
            return open(
                Limit::Bound,
                format!("there are too many combinations of facts that never change{}", self.whom),
            );
        }
        let (binders, kind, body) = (self.binders, self.kind, self.body);
        let target = |h: &History<'m>, set: &Setting<'m>, k: usize| {
            let reel = Reel::new(h, k);
            let mut env = Env { occurrences: &reel, ..Env::new(h.world(k), h.past(k), &set.givens) };
            let mut all = vec![h.is_declared(k)];
            for (v, x) in binders.iter().zip(kind) {
                let x = h.enc.element(*x);
                all.push(h.enc.live(h.world(k), &x));
                env.vars.insert(*v, Val::Obj(x));
            }
            for ((r, row), value) in &known {
                let t = h.enc.tuple(*r, h.world(k), &row.iter().map(|x| h.enc.element(*x)).collect::<Vec<_>>());
                all.push(if *value { t } else { Term::not(t) });
            }
            all.push(Translator::new(&h.enc).formula(body, &env)?);
            Ok(Term::and(all))
        };
        // Ways that some implementations do not go, by the actions in them.
        let mut unsure: Vec<Vec<MethodId>> = vec![];
        let mut why_unsure = String::new();
        let text_of = |h: &Confirmed| {
            let steps = h.steps().iter().map(|s| s.title.clone()).collect::<Vec<_>>().join(", then ");
            if steps.is_empty() {
                "the start itself".to_string()
            } else {
                steps
            }
        };
        let mut found = None;
        while found.is_none() && unsure.len() < ROUTES {
            let sure = |h: &History<'m>, set: &Setting<'m>, k: usize| {
                let others = unsure.iter().map(|ids| Term::not(h.runs(ids)));
                Ok(Term::and([target(h, set, k)?, h.is_owed()].into_iter().chain(others)))
            };
            let h = match hunt.find(0, &sure)? {
                Hunted::Found(h) => h,
                // The same question without the restriction says what is wrong.
                _ => break,
            };
            if !h.from_start() || !self.serves(&h) {
                return open(Limit::Replay, "evaluation does not confirm the history that was found".into());
            }
            let whom = format!("{}{given}", self.whom);
            let needs = match self.needs(hunt, &h, &known) {
                Ok(needs) => needs,
                Err(why) => {
                    return open(
                        Limit::Bound,
                        format!("the history that was found{whom} does not serve every implementation: {why}"),
                    )
                }
            };
            if h.steps().is_empty() {
                found = Some((h, needs));
                break;
            }
            // What was observed is so in every implementation that counts here.
            let fixed = h.last().0.facts.iter().filter(|(row, _)| is_fixed(self.e.m, row.0) && self.is_seen(row));
            let seen = fixed
                .map(|(row, v)| (row.clone(), *v == Some(true)))
                .filter(|(row, _)| !known.iter().any(|k| k.0 == *row));
            let facts: Vec<Fact> = known.iter().chain(&needs).cloned().chain(seen).collect();
            let who: Vec<(VarId, Elem)> = binders.iter().copied().zip(kind.iter().copied()).collect();
            match proofs.is_sure(&h, &facts, body, &who)? {
                Ok(p) => {
                    self.excluded.push(p);
                    found = Some((h, needs));
                }
                Err(why) => {
                    if why_unsure.is_empty() {
                        why_unsure = format!("{}: {why}", text_of(&h));
                    }
                    let of = |i: &crate::replay::Invocation| match i.actor {
                        Actor::Method(id) => Some(id),
                        _ => None,
                    };
                    let Some(ids) = h.script().1.iter().map(of).collect() else { break };
                    unsure.push(ids);
                }
            }
        }
        let whom = format!("{}{given}", self.whom);
        if let Some((h, needs)) = found {
            let shown = text_of(&h);
            self.found.push(*h);
            let mut before = known;
            for (row, value) in needs {
                let fact = self.text(&(row.clone(), true));
                self.coverage.facts.insert(fact);
                let others = [before.clone(), vec![(row.clone(), !value)]].concat();
                if let Err(why) = self.cover(hunt, proofs, others, Some(&shown))? {
                    return Ok(Err(why));
                }
                before.push((row, value));
            }
            return Ok(Ok(()));
        }
        // Some implementation may get there, but nothing says that each one does.
        let hypothetical = |shown: &str| {
            open(
                Limit::Steps,
                format!("some implementations get there{whom}, but nothing was found that makes all of them: {shown}"),
            )
        };
        if !why_unsure.is_empty() {
            return hypothetical(&why_unsure);
        }
        let missing = match hunt.find(0, &target)? {
            Hunted::Found(h) => return hypothetical(&format!("{}: {}", text_of(&h), who_may_refuse(self.e.m, &h))),
            Hunted::Blocked(b) => return Ok(Err(blocked(self.e, &b))),
            Hunted::Broken(why) => (Limit::Replay, format!("a history was found{whom}, but running it failed: {why}")),
            Hunted::Unknown(why) => (Limit::Solver, format!("the search for a history{whom} was not finished: {why}")),
            Hunted::Nothing(k) => (Limit::Bound, format!("no history of up to {k} steps and {} objects per type was found{whom}; this is no proof that there is none", hunt.set.scope)),
        };
        if near.is_some() {
            if let Some(p) = self.is_excluded(proofs, &known)? {
                self.excluded.push(p);
                return Ok(Ok(()));
            }
        }
        open(missing.0, missing.1)
    }

    fn text(&self, ((r, row), value): &Fact) -> String {
        let args = row.iter().map(|x| name_of(self.e, *x)).collect::<Vec<_>>().join(", ");
        format!("{}{}({args})", if *value { "" } else { "!" }, self.e.m.relation(*r).path)
    }

    /// Evaluation agrees that the history does what is asked.
    fn serves(&self, h: &Confirmed) -> bool {
        let auth = Authority::with(self.e.m, self.e.policies());
        let mut scene = Film::scene(&auth, h);
        scene.vars.extend(self.binders.iter().zip(self.kind).map(|(v, x)| (*v, V::Elem(Some(*x)))));
        scene.truth(self.body) == Ok(true)
    }

    /// Facts that never change, besides the `known` ones, without which the history would not be
    /// legal or would not do what is asked.
    fn needs(&mut self, hunt: &Hunt<'m>, h: &Confirmed, known: &[Fact]) -> Result<Vec<Fact>, String> {
        let m = self.e.m;
        let finite = m.types.iter().map(|t| t.id).filter(|t| m.entity(*t).is_some_and(|e| e.is_finite));
        let (open, closed): (BTreeSet<TypeId>, BTreeSet<TypeId>) = finite.partition(|t| may_be_undeclared(self.e, *t));
        let mut hidden = Hidden { rows: BTreeSet::new(), families: open.into_iter().collect() };
        let does = |hidden: &Hidden| match hunt.again(h, hidden.clone()) {
            Ok(h) if self.serves(&h) => Ok(()),
            Ok(_) => Err("what it reaches is not certain".to_string()),
            Err(why) => Err(why),
        };
        does(&hidden)?;
        // A history that also does without a seal of participants does not rest on it.
        let mut rests_on = vec![];
        for (t, seal) in closed.into_iter().filter_map(|t| Some((t, seal_of(self.e, t)?))) {
            let more = Hidden { families: hidden.families.iter().copied().chain([t]).collect(), ..hidden.clone() };
            if does(&more).is_ok() {
                hidden = more;
            } else {
                rests_on.push(seal);
            }
        }
        let facts = &h.last().0.facts;
        let open: Vec<&(RelId, Vec<Elem>)> = facts
            .keys()
            .filter(|row| is_fixed(m, row.0) && !known.iter().any(|(k, _)| k == *row) && !self.is_seen(row))
            .collect();
        // Hide what can be hidden: everything, or each relation, or each row.
        let mut hide = |rows: Vec<&(RelId, Vec<Elem>)>| {
            let more = Hidden { rows: hidden.rows.iter().chain(rows).cloned().collect(), ..hidden.clone() };
            let fine = does(&more).is_ok();
            if fine {
                hidden = more;
            }
            fine
        };
        let mut needs = vec![];
        if !hide(open.clone()) {
            for r in open.iter().map(|row| row.0).collect::<BTreeSet<_>>() {
                let own: Vec<_> = open.iter().copied().filter(|row| row.0 == r).collect();
                if own.len() == 1 || !hide(own.clone()) {
                    needs.extend(own.into_iter().filter(|row| !hide(vec![*row])));
                }
            }
        }
        self.coverage.rests_on.extend(rests_on);
        Ok(needs.into_iter().map(|row| (row.clone(), facts[row] == Some(true))).collect())
    }

    /// A complete export tells about every tuple of things that it names.
    fn is_seen(&self, (r, row): &(RelId, Vec<Elem>)) -> bool {
        let Some(start) =
            self.e.options.start.as_ref().filter(|s| s.relations.get(r).is_some_and(|rows| rows.complete))
        else {
            return false;
        };
        let names = start.names();
        row.iter().all(|x| match x {
            Elem::Object(Class::Exact(t), _) => self.e.layout().is_finite(*t) || names.contains_key(x),
            Elem::Object(..) => false,
            Elem::Variant(..) => true,
        })
    }

    /// The constraints rule out that these facts hold together, of observed objects and at most one
    /// other. Others need not be there at the same time.
    fn is_excluded(&self, proofs: &mut Induction, known: &[Fact]) -> Result<Option<Proof>, VerifyError> {
        let seen: BTreeSet<Elem> = self.e.options.start.iter().flat_map(|s| s.names().into_keys()).collect();
        let ordinary = |x: &&Elem| matches!(x, Elem::Object(c, _) if !self.e.layout().is_finite(c.ty()));
        let all: BTreeSet<Elem> = known.iter().flat_map(|((_, row), _)| row.iter().filter(ordinary).copied()).collect();
        for other in [None].into_iter().chain(all.difference(&seen).map(|x| Some(*x))) {
            let live: Vec<Elem> = seen.iter().copied().chain(other).collect();
            let about: Vec<Fact> = known
                .iter()
                .filter(|((_, row), _)| row.iter().filter(ordinary).all(|x| live.contains(x)))
                .cloned()
                .collect();
            if let Some(p) = proofs.is_excluded(&about, &live)? {
                return Ok(Some(p));
            }
        }
        Ok(None)
    }
}

/// A formula reads bindings at an instant at which they need not have a unique match.
fn unmatched(m: &Model, read: &BTreeSet<GivenId>, at: &str) -> Limitation {
    let names = read.iter().map(|g| format!("`{0}` ({0}#given)", m.given(*g).path)).collect::<Vec<_>>().join(", ");
    Limitation::new(Limit::Binding, format!("it reads {names}, which has no unique match {at}"))
}

/// A history was found that seems to break the goal, but evaluation does not say so.
fn unconfirmed(m: &Model, goal: &Expr) -> Limitation {
    let read = givens_of(m, goal);
    if read.is_empty() {
        return Limitation::new(Limit::Replay, "evaluation does not confirm that the history breaks it");
    }
    unmatched(m, &read, "at some instant of the history that was found")
}

fn blocked(e: &Engine, why: &crate::encode::Blocked) -> Limitation {
    let code = match why {
        crate::encode::Blocked::Given(_) | crate::encode::Blocked::NoMatch(_) => Limit::Binding,
        crate::encode::Blocked::Open(_) | crate::encode::Blocked::Others(_) => Limit::Bound,
        crate::encode::Blocked::Internal(_) => Limit::Internal,
        crate::encode::Blocked::Large(_) => Limit::Scope,
        crate::encode::Blocked::Construct { .. } => Limit::Steps,
    };
    Limitation::new(code, blocked_text(e.m, why))
}

/// Heirs share the ids of inherited clauses, but each has its own variables.
pub fn own_goal<'m>(x: &'m Method, id: &str) -> &'m Clause<Expr> {
    x.contract.requires.iter().find(|c| c.id == id).expect("an action that carries the goal")
}

fn hunt_scope(e: &Engine) -> u32 {
    e.options.scope
}

impl StepAnalysis for Steps {
    fn preserve(&self, engine: &mut Engine, candidates: &[Candidate]) -> Result<Vec<Settled>, VerifyError> {
        let mut out: Vec<Option<Settled>> = vec![None; candidates.len()];
        let mut goals = vec![];
        let mut at = vec![];
        for (claim, on) in &engine.proven {
            goals.push(Subject { claim, base: None, lemma: Some(on.clone()) });
        }
        let lemmas = goals.len();
        // Claims that every boundary has to satisfy take part as claims about worlds.
        let (constraints, _) = engine.constraints();
        let timeout = engine.options.share(INDUCTION);
        let behavioral = |c: &Candidate| matches!(c.claim.timing, Timing::Behavior | Timing::Attempt);
        let mut arena: Vec<Vec<Claim>> = candidates.iter().map(|_| vec![]).collect();
        if candidates.iter().any(behavioral) {
            let reader = Induction::new(
                engine.m,
                engine.shared.clone(),
                engine.policies(),
                engine.off.clone(),
                engine.everywhere(),
                vec![],
                vec![],
                timeout,
                None,
            )?;
            for (i, c) in candidates.iter().enumerate().filter(|(_, c)| behavioral(c)) {
                arena[i] = reader.as_worlds(&as_formula(engine.m, c.claim)).unwrap_or_default();
            }
        }
        let arena = arena;
        // Where the goals for a candidate begin, and how many they are.
        let mut pieces: Vec<(usize, std::ops::Range<usize>)> = vec![];
        for (i, c) in candidates.iter().enumerate() {
            if behavioral(c) {
                let first = goals.len();
                for piece in &arena[i] {
                    // Without a proof for the start there is none at all.
                    let Some(base) = engine.holds_at_start(piece)? else {
                        goals.truncate(first);
                        break;
                    };
                    goals.push(Subject { claim: piece, base: Some(base), lemma: None });
                }
                pieces.push((i, first..goals.len()));
                continue;
            }
            let base = match &c.base {
                Base::Holds(p) => Some(p.clone()),
                Base::NotAtStart => None,
            };
            goals.push(Subject { claim: c.claim, base, lemma: None });
            at.push(i);
        }
        if candidates.is_empty() {
            return Ok(vec![]);
        }
        let all: Vec<&Claim> = goals.iter().map(|g| g.claim).collect();
        let premises = engine.premises();
        let groups = separate(engine.m, &goals);
        profile::add("proof groups", groups.len());
        let phase = profile::span("induction");
        let prove = |group: &Vec<usize>| -> Result<(Vec<Kept>, usize), VerifyError> {
            let _item =
                profile::item(|| group.iter().map(|k| goals[*k].claim.id.as_str()).collect::<Vec<_>>().join(" "));
            let (e, some) = (&premises, group.iter().map(|k| goals[*k].clone()).collect());
            let mut induction = Induction::new(
                e.m,
                e.shared.clone(),
                e.policies(),
                e.off.clone(),
                e.givens.clone(),
                constraints.clone(),
                some,
                timeout,
                e.options.seed,
            )?;
            Ok((induction.run()?, induction.checks()))
        };
        // What one group needs too much for is not lost for the others.
        let found = parallel::map(engine.options.jobs, &groups, |group| alone(|| prove(group)));
        drop(phase);
        let mut kept: Vec<Option<Kept>> = vec![None; goals.len()];
        for (group, part) in groups.iter().zip(found) {
            let (some, checks) = part?.unwrap_or_else(|why| {
                let failure = Failure { action: "a step".into(), unknown: Some(why.text) };
                (vec![Err(failure); group.len()], 0)
            });
            engine.other_checks += checks;
            group.iter().zip(some).for_each(|(k, one)| kept[*k] = Some(one));
        }
        let mut hunt = Hunt::new(setting(engine));
        let place = |claim: &Claim| {
            lemmas + all[lemmas..].iter().position(|c| std::ptr::eq(*c, claim)).expect("a goal of this induction")
        };
        for i in &at {
            out[*i] = Some(match kept[place(candidates[*i].claim)].as_ref().expect("in some group") {
                Ok(p) => Settled::Proved(p.clone()),
                Err(why) => {
                    let c =
                        engine.m.claims.iter().find(|c| c.id == candidates[*i].claim.id).expect("a claim of the model");
                    alone(|| self.classify(engine, &mut hunt, c, why))?.unwrap_or_else(|why| {
                        if why.code == Limit::Solver {
                            renew(engine, &mut hunt);
                        }
                        Settled::Open(why)
                    })
                }
            });
        }
        if !pieces.is_empty() {
            // Whatever is proved by now holds at every boundary.
            let mut lemmas_now: Vec<Subject> = engine
                .proven
                .iter()
                .map(|(claim, on)| Subject { claim, base: None, lemma: Some(on.clone()) })
                .collect();
            for (k, claim) in all.iter().enumerate().skip(lemmas) {
                if let Some(Ok(p)) = &kept[k] {
                    lemmas_now.push(Subject { claim, base: None, lemma: Some(p.premises().to_vec()) });
                }
            }
            let known = || {
                let e = &premises;
                Induction::new(
                    e.m,
                    e.shared.clone(),
                    e.policies(),
                    e.off.clone(),
                    e.givens.clone(),
                    constraints.clone(),
                    lemmas_now.clone(),
                    timeout,
                    e.options.seed,
                )
            };
            let mut proofs = known()?;
            for (i, range) in pieces {
                let complete = !range.is_empty() && range.len() == arena[i].len();
                let done = complete.then(|| range.map(|k| kept[k].clone()?.ok()).collect::<Option<Vec<_>>>()).flatten();
                let c = candidates[i].claim;
                out[i] = Some(match alone(|| self.histories(engine, &mut hunt, &mut proofs, c, done))? {
                    Ok(settled) => settled,
                    Err(why) => {
                        if why.code == Limit::Solver {
                            renew(engine, &mut hunt);
                        }
                        engine.other_checks += proofs.checks();
                        proofs = known()?;
                        Settled::Open(why)
                    }
                });
            }
            engine.other_checks += proofs.checks();
        }
        engine.other_checks += hunt.checks();
        saw(engine, &hunt);
        Ok(out.into_iter().map(|s| s.expect("settled")).collect())
    }

    fn method_goal(
        &self,
        engine: &mut Engine,
        methods: &[&Method],
        goal: &Clause<Expr>,
    ) -> Result<Settled, VerifyError> {
        let _phase = profile::span("action goal");
        let m = engine.m;
        let ids: Vec<MethodId> = methods.iter().map(|x| x.id).collect();
        let goals =
            engine.proven.iter().map(|(claim, on)| Subject { claim, base: None, lemma: Some(on.clone()) }).collect();
        let (constraints, omitted) = engine.constraints();
        let timeout = engine.options.share(INDUCTION);
        let mut induction = Induction::new(
            engine.m,
            engine.shared.clone(),
            engine.policies(),
            engine.off.clone(),
            engine.everywhere(),
            constraints,
            goals,
            timeout,
            engine.options.seed,
        )?;
        let (mut proofs, mut worst, mut why) = (vec![], Entries::Any, None);
        for id in &ids {
            match induction.method_goal(*id, own_goal(m.method(*id), &goal.id))? {
                Ok((p, entries)) => {
                    proofs.push(p);
                    worst = worst.max(entries);
                }
                Err(f) => why = why.or(Some(f)),
            }
        }
        engine.other_checks += induction.checks();
        if why.is_none() && worst != Entries::Committed {
            return Ok(Settled::ProvedFor(Proof::joint(proofs).expect("the goal has a carrier"), worst));
        }
        let action = match &why {
            Some(f) => format!("{} may break it", f.action),
            None => "it holds at committed entries, but not provably inside other operations".to_string(),
        };
        if !omitted.is_empty() {
            return Ok(Settled::Open(Limitation::new(
                Limit::Constraint,
                format!("{action}, and these constraints could not be used: {}", omitted.join(", ")),
            )));
        }
        let target = |h: &History, set: &Setting, k: usize| h.some_visit(set, k, &ids, Some(&goal.id), true);
        let mut hunt = Hunt::new(setting(engine));
        let found = match sized(|| hunt.find(1, &target)) {
            Ok(found) => found?,
            Err(why) => {
                engine.other_checks += hunt.checks();
                return Ok(Settled::Open(Limitation::new(why.code, format!("{action}, but {}", why.text))));
            }
        };
        let read = givens_of(m, &goal.body);
        if !matches!(found, Hunted::Found(_) | Hunted::Blocked(_)) && !read.is_empty() {
            // Where the binding has no match the clause has no value: neither true nor broken.
            let open = |h: &History, set: &Setting, k: usize| h.some_visit(set, k, &ids, Some(&goal.id), false);
            if matches!(if_it_fits(|| hunt.search(1, &open))?, Hunted::Found(_)) {
                engine.other_checks += hunt.checks();
                return Ok(Settled::Open(unmatched(
                    m,
                    &read,
                    "at the entry or exit of some success inside another operation",
                )));
            }
        }
        engine.other_checks += hunt.checks();
        saw(engine, &hunt);
        let text = match found {
            Hunted::Found(history) => {
                return Ok(match Refutation::invocation(engine.layout(), &history, &ids, &goal.id) {
                    Ok(r) => Settled::Refuted(r),
                    Err(_) => Settled::Open(unconfirmed(m, &goal.body)),
                });
            }
            Hunted::Blocked(b) => return Ok(Settled::Open(blocked(engine, &b))),
            Hunted::Broken(why) => {
                return Ok(Settled::Open(Limitation::new(
                    Limit::Replay,
                    format!("a history was found, but running it failed: {why}"),
                )))
            }
            Hunted::Unknown(why) => format!("the search for a history was not finished: {why}"),
            Hunted::Nothing(k) => {
                format!("no history of up to {k} steps and {} objects per type does so", hunt.set.scope)
            }
        };
        let out = hunt.left_out();
        let left_out = if out.is_empty() { String::new() } else { format!("; not tried: {}", out.join(", ")) };
        Ok(Settled::Open(Limitation::new(Limit::Induction, format!("{action}, but {text}{left_out}"))))
    }

    fn feasibility(&self, engine: &mut Engine, open: &[&Claim]) -> Result<Feasibility, VerifyError> {
        self.feasible(engine, open, None)
    }

    fn has_no_conflict(&self, engine: &mut Engine, open: &[&Claim], x: MethodId) -> Result<bool, VerifyError> {
        Ok(self.feasible(engine, open, Some(x))?.conflicts.is_empty())
    }

    fn is_feasible(&self, engine: &mut Engine, open: &[&Claim], x: MethodId) -> Result<bool, VerifyError> {
        let found = self.feasible(engine, open, Some(x))?;
        Ok(found.check.status == Status::Passed)
    }
}

impl Steps {
    /// Nobody can run this method, because its abstract owner has no implementation and allows no
    /// others. What would be wrong with its contract if somebody could?
    fn unkeepable(&self, engine: &mut Engine, open: &[&Claim], x: &Method) -> Result<Option<String>, VerifyError> {
        let mut m = engine.m.clone();
        let mut off = engine.off.clone();
        match (x.receiver, x.ty) {
            (Receiver::Instance(_), Some(t)) => {
                off.extend(
                    m.seals
                        .iter()
                        .filter(|s| s.kind.family().is_some_and(|family| m.is_subtype(t, family)))
                        .map(|s| s.id.clone()),
                );
            }
            _ => m.methods.iter_mut().filter(|y| y.id == x.id).for_each(|y| y.is_abstract = false),
        }
        let mut other = Engine::new(&m, engine.options, off)?;
        let all: Vec<&Claim> = open.iter().copied().chain(engine.proven.iter().map(|(c, _)| *c)).collect();
        if is_nobodys(&Authority::with(&m, other.policies()), m.method(x.id)) {
            return Ok(None);
        }
        let found = self.feasible(&mut other, &all, Some(x.id))?;
        engine.other_checks += other.checks();
        Ok(match (found.conflicts.first(), found.check.status) {
            (Some(r), _) => {
                let why = r
                    .judgments
                    .iter()
                    .find(|j| j.check.status == Status::Failed)
                    .and_then(|j| j.check.detail.clone())
                    .unwrap_or_default();
                Some(format!("no implementation could keep its contract: {why}. There is none so far"))
            }
            (None, Status::Passed) => None,
            _ => found
                .check
                .detail
                .map(|why| format!("it was not decided whether an implementation could keep its contract: {why}")),
        })
    }

    /// Whether every method, or `only` this one, can keep its promises.
    fn feasible(
        &self,
        engine: &mut Engine,
        open: &[&Claim],
        only: Option<MethodId>,
    ) -> Result<Feasibility, VerifyError> {
        let _phase = profile::span("feasibility");
        let m = engine.m;
        let auth = Authority::with(m, engine.policies());
        // What an abstract method promises, every implementation has to keep: declared ones are
        // checked with what they inherit, and its own entry stands for undeclared ones. The same goes
        // for a method with a body on an abstract entity: nothing is an object of that entity alone.
        let (known, nobodys): (Vec<&Method>, Vec<&Method>) = m
            .methods
            .iter()
            .filter(|x| only.is_none_or(|id| x.id == id) && !m.is_of_undeclared(x))
            .filter(|x| !is_nobodys(&auth, x) || !is_implemented(&auth, x))
            .partition(|x| !is_nobodys(&auth, x));
        let mut undecided: Vec<String> = vec![];
        for x in nobodys {
            if let Some(why) = self.unkeepable(engine, open, x)? {
                undecided.push(format!("{}: {why} ({})", x.path, Limit::Scope.code()));
            }
        }
        if known.is_empty() {
            return Ok(Feasibility::new(match undecided.is_empty() {
                true => Check::new(Status::Passed, "no actions"),
                false => Check::new(Status::Inconclusive, undecided.join("; ")),
            }));
        }
        let (constraints, omitted) = engine.constraints();
        let established: Vec<&Claim> = engine.proven.iter().map(|(c, _)| *c).collect();
        let unproven: Vec<&Claim> = m.claims.iter().filter(|c| open.iter().any(|o| o.id == c.id)).collect();
        // Before a goal is known to fail, methods get the benefit of it.
        let hopeful: Vec<&Claim> = established.iter().chain(&unproven).copied().collect();
        // Neighbours share what they have built for searches and proofs.
        let premises = engine.premises();
        let groups: Vec<&[&Method]> = known.chunks(known.len().div_ceil(GROUPS).max(TOGETHER)).collect();
        let found = parallel::map(engine.options.jobs, &groups, |methods| {
            let run = |some: &[&Method]| {
                sized(|| methods_can_finish(&premises, &auth, &constraints, &omitted, &hopeful, some))
            };
            // A search that is too large for one method says nothing about the others.
            run(methods).map_or_else(
                |_| methods.iter().map(|x| run(&[x]).unwrap_or_else(|l| Ok(Finished::unknown(x, &l)))).collect(),
                |done| vec![done],
            )
        });
        let mut out = Feasibility::new(Check::new(Status::Passed, ""));
        let (mut wanted, mut finishing) = (vec![], BTreeSet::new());
        for part in found.into_iter().flatten() {
            let Finished { found: some, undecided: unsure, checks, invoked, succeeded } = part?;
            engine.succeeded.extend(succeeded);
            finishing.extend(invoked.iter().filter(|(_, finishes)| *finishes).map(|(x, _)| *x));
            wanted.extend(invoked.into_iter().map(|(x, _)| x));
            out.conflicts.extend(some.conflicts);
            out.stuck.extend(some.stuck);
            out.no_success.extend(some.no_success);
            out.succeeds.extend(some.succeeds);
            out.unbounded.extend(some.unbounded);
            out.usability.extend(some.usability);
            undecided.extend(unsure);
            engine.other_checks += checks;
        }
        // Asked about one method, nobody wants to know whether it has a success.
        if only.is_none() {
            undecided.extend(successes(engine, &wanted, &finishing, &constraints, &mut out)?);
            let place = |path: &String| known.iter().position(|x| x.path == *path);
            out.no_success.sort_by_key(place);
        }
        out.open = known.iter().filter_map(|x| unsettled(x, &undecided, &out)).collect();
        let names = |list: Vec<&str>| list.join(", ");
        out.check = if !out.conflicts.is_empty() || !out.stuck.is_empty() {
            let who: Vec<&str> =
                out.conflicts.iter().map(|c| c.id.as_str()).chain(out.stuck.iter().map(String::as_str)).collect();
            Check::new(
                Status::Failed,
                format!(
                    "no legal result for some input of {}{}",
                    names(who),
                    undecided.iter().map(|u| format!("; {u}")).collect::<String>()
                ),
            )
        } else if !undecided.is_empty() {
            Check::new(
                if undecided.len() == known.len() && undecided.iter().all(|u| u.ends_with("(L-steps)")) {
                    Status::NotRun
                } else {
                    Status::Inconclusive
                },
                undecided.join("; "),
            )
        } else {
            let idle: Vec<&str> = known
                .iter()
                .map(|x| x.path.as_str())
                .filter(|p| !out.succeeds.contains(*p) && !out.no_success.iter().any(|n| n == p))
                .collect();
            let rest = if idle.is_empty() {
                String::new()
            } else {
                format!("; no history with a success of {} was found", names(idle))
            };
            let always = |x: &&&Method| out.unbounded.contains(&x.path) || out.no_success.contains(&x.path);
            let how = if known.iter().all(|x| always(&x)) {
                ": proved for any number of objects".to_string()
            } else {
                out.bound = Some(engine.options.room_before());
                let proved = match out.unbounded.is_empty() {
                    true => String::new(),
                    false => format!(
                        "; proved for any number of objects: {}",
                        names(out.unbounded.iter().map(String::as_str).collect())
                    ),
                };
                format!("{} (a bounded search, not a proof){proved}", scope_text(engine.options))
            };
            Check::new(
                Status::Passed,
                format!("{} actions have a legal outcome for every input{how}{rest}", known.len()),
            )
        };
        Ok(out)
    }
}

/// Goals that have to be proved together, as indices. What is known about one part of the model says
/// nothing about another (see [`Parts`]), so each part gets a proof of its own, with the lemmas that
/// belong to it. Every group with a goal is a complete induction: a step by anybody keeps its goals.
fn separate(m: &Model, goals: &[Subject]) -> Vec<Vec<usize>> {
    let parts = Parts::new(m);
    let of: Vec<BTreeSet<usize>> = goals.iter().map(|g| parts.find(&parts.of_claim(g.claim))).collect();
    let open = |k: &usize| goals[*k].lemma.is_none();
    // A goal that belongs nowhere may matter to any other.
    if (0..goals.len()).filter(open).any(|k| of[k].is_empty()) {
        return vec![(0..goals.len()).collect()];
    }
    let mut groups: Vec<BTreeSet<usize>> = vec![];
    for k in (0..goals.len()).filter(open) {
        let mut own = of[k].clone();
        groups.retain(|g| {
            g.is_disjoint(&own) || {
                own.extend(g);
                false
            }
        });
        groups.push(own);
    }
    let members =
        |g: &BTreeSet<usize>| (0..goals.len()).filter(|k| of[*k].is_empty() || !of[*k].is_disjoint(g)).collect();
    groups.iter().map(members).collect()
}

/// The result of a method that was not decided: nobody has shown that it can finish for every input, and
/// nobody has found an input for which it cannot.
fn unsettled(x: &Method, undecided: &[String], out: &Feasibility) -> Option<ClaimResult> {
    if out.stuck.contains(&x.path) || out.conflicts.iter().any(|c| c.id == x.path) {
        return None;
    }
    let why = undecided.iter().find_map(|u| u.strip_prefix(&x.path)?.strip_prefix([':', ' ']))?.trim_start();
    let ends = |c: &&Limit| why.ends_with(&format!(" ({})", c.code()));
    let code = Limit::ALL.iter().find(ends).copied();
    let why = code.map_or(why, |c| &why[..why.len() - c.code().len() - 3]);
    let text = format!("{} has a legal outcome for every input", x.path);
    let mut r = ClaimResult::new(&x.path, Kind::Method, &text, x.span);
    r.judge("feasible", Status::Inconclusive, "neither proved nor refuted, so the model is not accepted");
    r.unsupported(Limitation::new(code.unwrap_or(Limit::Induction), why));
    Some(r)
}

/// Feasibility is decided for groups of methods. Those in one share solver sessions, so there are
/// not many groups, however many methods there are.
const GROUPS: usize = 8;
const TOGETHER: usize = 2;

/// What was found about some methods.
struct Finished {
    /// Without an overall status.
    found: Feasibility,
    undecided: Vec<String>,
    checks: usize,
    /// Methods that may have a success, and whether they can finish for every input.
    invoked: Vec<(MethodId, bool)>,
    /// Methods with a success in a history found on the way.
    succeeded: BTreeSet<MethodId>,
}

impl Finished {
    fn unknown(x: &Method, why: &Limitation) -> Finished {
        let undecided = vec![format!("{}: {} ({})", x.path, why.text, why.code.code())];
        let found = Feasibility::new(Check::new(Status::Passed, ""));
        Finished { found, undecided, checks: 0, invoked: vec![], succeeded: BTreeSet::new() }
    }
}

/// Whether some methods can keep their promises.
fn methods_can_finish<'m>(
    engine: &Premises<'m>,
    auth: &Authority<'m>,
    constraints: &[&'m Claim],
    omitted: &[String],
    hopeful: &[&'m Claim],
    methods: &[&'m Method],
) -> Result<Finished, VerifyError> {
    let m = engine.m;
    let established: Vec<&Claim> = engine.proven.iter().map(|(c, _)| *c).collect();
    let unproven = &hopeful[established.len()..];
    let mut undecided: Vec<String> = vec![];
    let mut all = 0;
    let mut out = Feasibility::new(Check::new(Status::Passed, ""));
    let mut hunt = Hunt::new(setting_of(engine));
    let mut invoked = vec![];
    let mut induction: Option<Induction> = None;
    for x in methods {
        let _item = profile::item(|| x.path.clone());
        let mut result =
            ClaimResult::new(&x.path, Kind::Method, &format!("{} has a legal outcome for every input", x.path), x.span);
        let findings: Vec<_> = auth.findings().into_iter().filter(|f| f.method() == x.id).collect();
        if induction.is_none() {
            let goals = engine
                .proven
                .iter()
                .map(|(claim, on)| Subject { claim, base: None, lemma: Some(on.clone()) })
                .collect();
            let timeout = engine.options.share(INDUCTION);
            induction = Some(Induction::new(
                engine.m,
                engine.shared.clone(),
                engine.policies(),
                engine.off.clone(),
                engine.givens.clone(),
                constraints.to_vec(),
                goals,
                timeout,
                engine.options.seed,
            )?);
        }
        let excluded = findings.iter().find(|f| f.is_certain());
        // An override keeps every clause of its parent, so its own contract says all that it owes (D82).
        if owes_nothing(auth, &engine.off, x) {
            out.unbounded.insert(x.path.clone());
            if excluded.is_some() {
                out.no_success.push(x.path.clone());
            } else if executable(auth, x).is_ok() {
                invoked.push((x.id, true));
            }
            continue;
        }
        if !omitted.is_empty() {
            undecided.push(format!(
                "{}: these constraints could not be used: {} ({})",
                x.path,
                omitted.join(", "),
                Limit::Constraint.code()
            ));
            continue;
        }
        if let Err(why) = executable(&auth, x) {
            undecided.push(format!("{}: {why} ({})", x.path, Limit::Steps.code()));
            continue;
        }
        let with = |goals: &[&'_ Claim]| -> Vec<&'_ Claim> {
            m.claims.iter().filter(|c| goals.iter().any(|g| g.id == c.id)).collect()
        };
        let set = |goals: &[&Claim]| Setting {
            anywhere: Some(with(goals)),
            only: Some(x.id),
            steps: 1,
            ..setting_of(engine)
        };
        let mut checks = 0;
        let mut last = feasible(&set(&hopeful), false, &mut checks)?;
        let mut steady = vec![];
        if matches!(&last, Feasible::Unknown(why) if why == HELP) {
            // Others might do it, unless what they promise says that they never do.
            steady = steady_rows(engine, x.id, &constraints)?;
            if !steady.is_empty() {
                last = feasible(&Setting { steady: steady.clone(), ..set(&hopeful) }, false, &mut checks)?;
            }
        }
        let set = |goals: &[&Claim]| Setting { steady: steady.clone(), ..set(goals) };
        if let Feasible::Stuck(at) = &last {
            let start = feasible(&set(&hopeful), true, &mut checks)?;
            let what = match (&at.trouble, excluded) {
                (Trap::Success, Some(f)) => finding(auth, f),
                (trouble, _) => describe_trouble(m, x, &engine.off, trouble),
            };
            // The entries searched include worlds that no history reaches, and a method owes
            // nothing there. Only an input that can come about makes a conflict.
            let reached = match start {
                Feasible::Stuck(at) => Some((at, "at a start".to_string())),
                _ => reach_some(&mut hunt, at, &set(&hopeful), &mut checks)?
                    .map(|(at, k)| (at, format!("after {k} steps"))),
            };
            let entered = induction.as_ref().expect("just made").is_enterable(x.id);
            match reached {
                // An input is one that somebody gives it (answer 19).
                Some((at, _)) if !entered => undecided.push(format!(
                    "{}: {what}, but nobody can invoke it, so no such input comes about: {} ({})",
                    x.path,
                    describe_input(m, x, &at),
                    Limit::Induction.code()
                )),
                Some((at, when)) => {
                    result.judge(
                        "feasible",
                        Status::Failed,
                        format!("{what}{}; such an input comes about {when}", scope_text(engine.options)),
                    );
                    result.unreached = Some(shown(m, x, &at, note_of(&at.trouble)));
                    result.verdict = Some(Verdict::Conflicted);
                    out.conflicts.push(result);
                }
                None => undecided.push(format!(
                    "{}: {what} for one input, but no history was found that leads to it: {} ({})",
                    x.path,
                    describe_input(m, x, at),
                    Limit::Induction.code()
                )),
            }
        } else if !unproven.is_empty() && !matches!(last, Feasible::Unknown(_) | Feasible::Unanswered(_)) {
            let names = unproven.iter().map(|c| c.id.as_str()).collect::<Vec<_>>().join(", ");
            last = feasible(&set(&established), false, &mut checks)?;
            if let Feasible::Stuck(at) = &last {
                // Such an entry matters only if it can come about.
                let reached = match feasible(&set(&[]), true, &mut checks)? {
                    Feasible::Stuck(at) => Some(describe_input(m, x, &at)),
                    _ => reach_some(&mut hunt, at, &set(&established), &mut checks)?
                        .map(|(at, k)| format!("{} after {k} steps", describe_input(m, x, &at))),
                };
                match reached {
                    Some(input) => {
                        out.stuck.push(x.path.clone());
                        undecided.push(format!(
                            "{} has an input that it cannot finish, because {names} is not established: {input}",
                            x.path
                        ));
                    }
                    None => undecided.push(format!(
                        "{} needs {names}, which is not established ({})",
                        x.path,
                        Limit::Induction.code()
                    )),
                }
            }
        }
        if let Feasible::Unknown(why) = &last {
            undecided.push(format!("{}: {why} ({})", x.path, Limit::Bound.code()));
        }
        if let Feasible::Unanswered(why) = &last {
            undecided.push(format!("{}: the solver could not decide: {why} ({})", x.path, Limit::Solver.code()));
        }
        all += checks;
        let mut unbounded = false;
        if matches!(last, Feasible::Yes | Feasible::NeverOwes) {
            let proofs = induction.as_mut().expect("just made");
            proofs.forget();
            unbounded = proofs.hurried(engine.options.share(UNBOUNDED), |i| i.always_finishes(x.id))?;
            if unbounded {
                out.unbounded.insert(x.path.clone());
            }
        }
        if matches!(last, Feasible::NeverOwes) {
            // The proof also covers an acceptance that cannot hold.
            if !unbounded {
                undecided.push(format!(
                    "{}: no input was found that its `accepts if` speaks of{} ({})",
                    x.path,
                    scope_text(engine.options),
                    Limit::Scope.code()
                ));
                continue;
            }
            last = Feasible::Yes;
        }
        if excluded.is_some() && matches!(last, Feasible::Yes) {
            out.no_success.push(x.path.clone());
            continue;
        }
        invoked.push((x.id, matches!(last, Feasible::Yes)));
    }
    all += hunt.checks() + induction.map_or(0, |i| i.checks());
    Ok(Finished { found: out, undecided, checks: all, invoked, succeeded: hunt.succeeded() })
}

/// Histories found with the premises in force show more than what they were looked for.
fn saw(engine: &mut Engine, hunt: &Hunt) {
    if engine.constraints().1.is_empty() {
        engine.succeeded.extend(hunt.succeeded());
    }
}

/// Which of these methods have a success in some history, and which of those that can finish refuse
/// every input. Returns what was not decided for lack of room.
fn successes(
    engine: &mut Engine,
    methods: &[MethodId],
    finishing: &BTreeSet<MethodId>,
    constraints: &[&Claim],
    out: &mut Feasibility,
) -> Result<Vec<String>, VerifyError> {
    let m = engine.m;
    let left = |seen: &BTreeSet<MethodId>| methods.iter().copied().filter(|x| !seen.contains(x)).collect::<Vec<_>>();
    let mut large = None;
    if !left(&engine.succeeded).is_empty() {
        let _phase = profile::span("successful visit");
        let mut hunt = Hunt::new(setting(engine));
        // Everything else is settled by now, and stays so if this is too large or its solver is lost.
        large = alone(|| Ok(hunt.successes(&left(&engine.succeeded))?))?.unwrap_or_else(Some);
        engine.other_checks += hunt.checks();
        saw(engine, &hunt);
    }
    let left = left(&engine.succeeded);
    out.succeeds.extend(methods.iter().filter(|x| !left.contains(x)).map(|x| m.method(*x).path.clone()));
    if let Some(why) = large {
        return Ok(left.iter().map(|x| format!("{}: {} ({})", m.method(*x).path, why.text, why.code.code())).collect());
    }
    let mut proofs: Option<Induction> = None;
    for x in left.iter().filter(|x| finishing.contains(x)) {
        if proofs.is_none() {
            proofs = Some(Induction::new(
                engine.m,
                engine.shared.clone(),
                engine.policies(),
                engine.off.clone(),
                engine.everywhere(),
                constraints.to_vec(),
                engine
                    .proven
                    .iter()
                    .map(|(claim, on)| Subject { claim, base: None, lemma: Some(on.clone()) })
                    .collect(),
                engine.options.share(INDUCTION),
                engine.options.seed,
            )?);
        }
        if proofs.as_mut().expect("just made").has_no_success(*x)? {
            out.no_success.push(m.method(*x).path.clone());
        }
    }
    engine.other_checks += proofs.map_or(0, |p| p.checks());
    Ok(vec![])
}

/// No object, declared or not, runs this entry of a method: its entity is abstract, and only declared
/// descendants exist.
fn is_nobodys(auth: &Authority, x: &Method) -> bool {
    let instance = matches!(x.receiver, Receiver::Instance(_)) && x.ty.is_some();
    if x.is_abstract {
        executable(auth, x) == Err(ABSTRACT)
    } else {
        instance && !auth.is_runnable(x.id)
    }
}

/// Some entry that can run is an implementation of a method that is nobody's.
fn is_implemented(auth: &Authority, x: &Method) -> bool {
    let m = auth.model();
    let of = |i: &&MethodId| {
        let y = m.method(**i);
        !y.is_abstract
            && auth.is_runnable(y.id)
            && (x.ty.is_none() || matches!((x.ty, y.ty), (Some(t), Some(u)) if m.is_subtype(u, t)))
    };
    m.slot(x.slot).implementations.iter().any(|i| of(&i))
}

/// Relations of which tuples that are true, or false, stay so throughout an invocation of the
/// method, whatever it does and calls and whether or not it keeps its own promises.
fn steady_rows(e: &Premises, x: MethodId, constraints: &[&Claim]) -> Result<Vec<(RelId, bool)>, VerifyError> {
    let _phase = profile::span("steady rows");
    let auth = Authority::with(e.m, e.policies().for_proofs());
    let kinds: BTreeSet<RelId> = tree_reach(&auth, Actor::Method(x))
        .into_iter()
        .filter_map(|p| if let PlaceKind::Relation(r) = p.kind { Some(r) } else { None })
        .collect();
    // The claims need variables of their own.
    let mut m = e.m.clone();
    let mut about = vec![];
    let mut claims = vec![];
    for r in kinds {
        let relation = e.m.relation(r);
        let vars: Vec<VarId> = relation
            .params
            .iter()
            .map(|ty| {
                m.vars.push(Var { name: "x".into(), ty: ty.clone(), role: VarRole::Bound });
                VarId(m.vars.len() as u32 - 1)
            })
            .collect();
        let flags = Flags { state: true, two_state: true, ..Flags::default() };
        let make = |kind: ExprKind, ty: Ty| Expr { kind, ty, flags, span: relation.span };
        let var = |v: &VarId, ty: &Ty| make(ExprKind::Var(*v), ty.clone());
        let read =
            || make(ExprKind::Read(r, vars.iter().zip(&relation.params).map(|(v, t)| var(v, t)).collect()), Ty::Bool);
        let not = |e: Expr| make(ExprKind::Not(Box::new(e)), Ty::Bool);
        let old = || make(ExprKind::Old(Box::new(read())), Ty::Bool);
        for value in [true, false] {
            let formula = if value {
                make(ExprKind::Implies(Box::new(old()), Box::new(read())), Ty::Bool)
            } else {
                let before = vars
                    .iter()
                    .zip(&relation.params)
                    .filter(|(_, t)| matches!(t, Ty::Named(t) if e.m.entity(*t).is_some()))
                    .map(|(v, t)| not(make(ExprKind::New(Box::new(var(v, t))), Ty::Bool)));
                let when = make(ExprKind::And(before.chain([not(old())]).collect()), Ty::Bool);
                make(ExprKind::Implies(Box::new(when), Box::new(not(read()))), Ty::Bool)
            };
            let id = format!("steady:{}:{value}", relation.path);
            about.push((r, value));
            claims.push(Claim {
                declaration: id.clone(),
                id,
                kind: ClaimKind::Requires,
                owner: relation.owner,
                scope: ClaimScope::File,
                binders: vars.clone(),
                covers: Covers::default(),
                formula,
                timing: Timing::Step,
                mutable: true,
                assumption: None,
                text: String::new(),
                span: relation.span,
            });
        }
    }
    let same = |c: &Claim| m.claims.iter().find(|d| d.id == c.id).expect("a claim of the copy");
    let mut goals: Vec<Subject> = claims.iter().map(|claim| Subject { claim, base: None, lemma: None }).collect();
    goals.extend(e.proven.iter().map(|(c, on)| Subject { claim: same(c), base: None, lemma: Some(on.clone()) }));
    let constraints = constraints.iter().map(|c| same(c)).collect();
    let mut induction = Induction::new(
        &m,
        Default::default(),
        e.policies(),
        e.off.clone(),
        e.givens.clone(),
        constraints,
        goals,
        e.options.share(INDUCTION),
        e.options.seed,
    )?;
    let mut out = vec![];
    for (i, fact) in about.into_iter().enumerate() {
        if induction.is_steady(x, i)? {
            out.push(fact);
        }
    }
    Ok(out)
}

/// A stuck input that some history leads to, `at` or one among fewer objects. The larger the scope,
/// the more stuck inputs there are that never come about, and the solver shows any of them.
fn reach_some(
    hunt: &mut Hunt,
    at: &Entry,
    set: &Setting,
    checks: &mut usize,
) -> Result<Option<(Box<Entry>, usize)>, VerifyError> {
    let _phase = profile::span("reach an entry");
    if let Some(k) = reach(hunt, at)? {
        return Ok(Some((Box::new(at.clone()), k)));
    }
    for scope in (2..set.scope).rev() {
        if let Feasible::Stuck(at) = feasible(&Setting { scope, ..crate::trace::copy(set) }, false, checks)? {
            if let Some(k) = reach(hunt, &at)? {
                return Ok(Some((at, k)));
            }
        }
    }
    Ok(None)
}

/// The length of a replayed history that ends in the world of the entry.
fn reach(hunt: &mut Hunt, at: &Entry) -> Result<Option<usize>, VerifyError> {
    Ok(hunt.reaches(0, &|h: &History, _: &Setting, k: usize| Ok(at.world.literals(&h.enc, h.world(k))))?)
}

fn scope_text(options: &Options) -> String {
    format!(", with up to {} objects per type before", options.room_before())
}

/// Why nothing is left for the action to do.
fn describe_trouble(m: &Model, x: &Method, off: &BTreeSet<String>, trouble: &Trap) -> String {
    let ids = |list: &[Clause<Expr>]| {
        let early = list.iter().filter(|c| !off.contains(&c.id) && bindings_in(m, &c.body).is_empty());
        early.map(|c| c.id.as_str()).collect::<Vec<_>>().join(" or ")
    };
    match trouble {
        Trap::Clash => {
            format!("it must succeed by {} and must refuse by {}", ids(&x.contract.accepts), ids(&x.contract.rejects))
        }
        Trap::Success => "it must succeed, and nothing it may do meets all promises and constraints".into(),
        Trap::Outcome => "neither a success nor a refusal is open to it once its calls are answered".into(),
        Trap::Unhandled(call) => {
            format!("{call} may be refused, and that is neither ruled out nor handled (`otherwise`, `fallible`)")
        }
    }
}

fn note_of(trouble: &Trap) -> &'static str {
    match trouble {
        Trap::Clash => "it must succeed and must refuse with this input",
        Trap::Success => "it must succeed with this input and cannot",
        Trap::Outcome => "it has no legal outcome with this input",
        Trap::Unhandled(_) => "a required call may be refused with this input, and nothing handles that",
    }
}

fn finding(auth: &Authority, f: &Finding) -> String {
    match f {
        Finding::ForbiddenRequiredAction { clause, target, obstacle, .. } => {
            let by = match obstacle {
                Obstacle::Authority => "policy",
                Obstacle::Inventory => "an inventory",
                Obstacle::OwnBound => "the action's own bounds",
            };
            format!("{clause} requires {}, which {by} excludes", auth.target_path(*target))
        }
    }
}

fn inputs(m: &Model, x: &Method, at: &Entry) -> Vec<(String, String)> {
    let own = match (x.receiver, at.object) {
        (Receiver::Instance(v), Some(e)) => Some((m.var(v).name.clone(), at.world.show(m, e))),
        _ => None,
    };
    own.into_iter()
        .chain(x.params.iter().zip(&at.args).map(|(p, v)| (m.var(*p).name.clone(), show(m, &at.world, v))))
        .collect()
}

fn describe_input(m: &Model, x: &Method, at: &Entry) -> String {
    inputs(m, x, at).into_iter().map(|(n, v)| format!("{n} = {v}")).collect::<Vec<_>>().join(", ")
}

fn shown(m: &Model, x: &Method, at: &Entry, note: &str) -> Counterexample {
    Counterexample {
        bindings: inputs(m, x, at),
        worlds: vec![at.world.clone()],
        steps: vec![],
        note: Some(note.into()),
    }
}
