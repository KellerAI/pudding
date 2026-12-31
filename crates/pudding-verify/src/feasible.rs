//! Can every method keep its promises (semantics.md, A7 and B5)?
//!
//! For all entries and inputs for which a method owes a success (`accepts if`) there has to be a legal
//! way to finish with one. For the others a refusal is enough, but it may not come before every call is
//! answered on which a guard or a propagated refusal depends, and whatever a required call answers has
//! to be handled wherever the call can be made (D81, D82). One
//! solver proposes an entry, another finds a way to finish from there, and that way, read as a
//! recipe, is excluded for all entries that it serves. When no entry is left, every one within the
//! scope is served. An entry without a way to finish is checked again with everything allowed that
//! the method or anyone it might call could do, so that a conflict never rests on a restriction of
//! the encoding.
//!
//! What the action chooses may depend on the whole entry: a contract speaks of facts, and mentioning one
//! takes no authority (D72). What an action could find out is a question about knowledge, which nothing
//! here asks. The search that did is in `tests/archive/observation/README.md`.

use crate::acts::tree_reach;
use crate::bounded::Bounded;
use crate::encode::*;
use crate::layout::Class;
use crate::session::{undecided, Answer, Definitions, Kind, Session, Trouble};
use crate::trace::{
    concrete, copy, guaranteed_effects, orders, undone, Block, History, Node, Part, Sending, Setting, Unroll,
};
use crate::translate::{Env, Past, Translator, Val};
use crate::world::{WorldValue, V};
use pudding_sema::authority::{Actor, Authority, Target};
use pudding_sema::core::*;
use pudding_smt::{Term, TermKind};
use pudding_util::profile;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::time::{Duration, Instant};

/// An entry and input with which a method may be invoked.
#[derive(Clone, Debug)]
pub struct Entry {
    pub world: WorldValue,
    pub object: Option<Elem>,
    pub args: Vec<V>,
    pub trouble: Trap,
}

/// What a method cannot do at an entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Trap {
    /// Its guards ask for a success and for a refusal.
    Clash,
    /// It has to succeed and cannot.
    Success,
    /// It owes no success, but it cannot finish what has to come before a refusal.
    Outcome,
    /// It owes no success, but this required call may refuse, and nobody handles that.
    Unhandled(String),
}

#[derive(Clone, Debug)]
pub enum Feasible {
    /// Every entry within the scope can be finished.
    Yes,
    /// There is no entry within the scope at which it owes anything.
    NeverOwes,
    /// Nobody can finish this one.
    Stuck(Box<Entry>),
    Unknown(String),
    /// The solver gave no answer.
    Unanswered(String),
}

/// Why nothing follows if the method could not finish on its own.
pub const HELP: &str =
    "some inputs can only be finished with the help of other actions, whose outcomes are not the action's to choose";

/// Why nothing follows if the method could only finish after what its calls do by themselves.
pub const BELOW: &str =
    "a call may, through further calls, change something after which it cannot finish, as far as the contracts tell";

/// Why nothing follows if it might have to act before its last call.
const FIRST: &str = "a call may answer in a way after which it cannot finish, unless it acts before the call";

/// Why nothing follows if only an undeclared heir could let the method finish.
pub const FUTURE: &str =
    "whether it can finish depends on how an undeclared heir realizes an abstract attribute, and on which of its actions change that";

/// Why nothing follows if only the overrides that come with an implementation could let it finish.
pub const OVERRIDES: &str =
    "whether it can finish depends on what an undeclared heir that implements it overrides or adds besides";

const ROUNDS: usize = 400;
const TIME: Duration = Duration::from_secs(10);

/// Replaces constants, also inside named conditions. What comes out is named by its meaning, so what
/// two rewritings have in common has one name, and a solver gets it once.
struct Rewriting<'a> {
    map: &'a HashMap<Term, Term>,
    /// What came out so far.
    done: HashMap<Term, Term>,
    enc: &'a Bounded<'a>,
}

impl<'a> Rewriting<'a> {
    fn new(map: &'a HashMap<Term, Term>, enc: &'a Bounded<'a>) -> Rewriting<'a> {
        Rewriting { map, done: HashMap::new(), enc }
    }

    fn apply(&mut self, t: &Term) -> Term {
        if let Some(out) = self.map.get(t).or_else(|| self.done.get(t)) {
            return out.clone();
        }
        let out = match t.kind() {
            TermKind::App(f, args) if args.is_empty() => {
                let meaning = self.enc.definitions().borrow().get(f.name()).cloned();
                match meaning {
                    None => t.clone(),
                    Some(meaning) => {
                        let new = self.apply(&meaning);
                        if new == meaning {
                            t.clone()
                        } else {
                            self.enc.named(new)
                        }
                    }
                }
            }
            TermKind::Not(a) => Term::not(self.apply(a)),
            TermKind::And(items) => Term::and(items.iter().map(|a| self.apply(a)).collect::<Vec<_>>()),
            TermKind::Or(items) => Term::or(items.iter().map(|a| self.apply(a)).collect::<Vec<_>>()),
            TermKind::Implies(a, b) => Term::implies(self.apply(a), self.apply(b)),
            TermKind::Eq(a, b) => Term::iff(self.apply(a), self.apply(b)),
            TermKind::Xor(a, b) => Term::xor(self.apply(a), self.apply(b)),
            TermKind::Ite(a, b, c) => Term::ite(self.apply(a), self.apply(b), self.apply(c)),
            TermKind::True | TermKind::False => t.clone(),
            other => unreachable!("not in the bounded encoding: {other:?}"),
        };
        self.done.insert(t.clone(), out.clone());
        out
    }
}

const ALONE: Unroll = Unroll::new(0, 0);

/// Entries have one slot fewer than there are, so that something can be introduced.
fn room(enc: &Bounded, w: World, scope: u32) -> Vec<Term> {
    let of = |c: &Class| match c {
        Class::Exact(_) => scope.saturating_sub(1).max(1),
        Class::Unknown(_) => 1,
    };
    enc.sizes().keys().flat_map(|c| enc.at_most_of(w, *c, of(c))).collect()
}

/// One step of the method.
struct Problem<'m> {
    h: History<'m>,
    /// What a finished step cannot be compared with here, as a reason to conclude nothing.
    missing: Option<String>,
    given: Vec<Term>,
    legal: Term,
    /// Constants that say what the methods below did, where that is given.
    outcome: Vec<Term>,
    /// The call in question, if the method owes no success.
    handles: Option<String>,
}

/// The constants on which a term depends, also through names.
fn constants(t: &Term, definitions: &Definitions, seen: &mut HashSet<Term>, out: &mut Vec<Term>) {
    let mut open = vec![t.clone()];
    while let Some(t) = open.pop() {
        if !seen.insert(t.clone()) {
            continue;
        }
        match t.kind() {
            TermKind::App(f, args) if args.is_empty() => match definitions.borrow().get(f.name()).cloned() {
                Some(meaning) => open.push(meaning),
                None => out.push(t.clone()),
            },
            _ => open.extend(t.kind().children().into_iter().cloned()),
        }
    }
}

fn literal(t: Term, value: bool) -> Term {
    if value {
        t
    } else {
        Term::not(t)
    }
}

impl<'m> Problem<'m> {
    /// With `answers`, what the methods below do is given; otherwise it may be chosen.
    fn new(set: &Setting<'m>, answers: bool) -> Result<Option<Problem<'m>>, Trouble> {
        let _phase = profile::span("problem");
        let mut h = History::new(set, ALONE)?;
        h.extend(set)?;
        if h.step(1).alts.is_empty() || !h.left_out.is_empty() {
            return Ok(None);
        }
        let is_given = |p: Part| p == Part::Input || answers && p == Part::Outcome;
        let of = |given: bool| {
            h.log().iter().filter(|(p, _)| is_given(*p) == given).map(|(_, t)| t.clone()).collect::<Vec<Term>>()
        };
        let (given, legal) = (of(true), Term::and(of(false)));
        let mut outcome = vec![];
        if answers {
            outcome.extend(h.declined.iter().cloned());
            let (definitions, mut seen) = (h.enc.definitions(), h.declined.iter().cloned().collect());
            h.log()
                .iter()
                .filter(|(p, _)| *p == Part::Outcome)
                .for_each(|(_, t)| constants(t, &definitions, &mut seen, &mut outcome));
        }
        let missing = if !h.skipped.is_empty() {
            Some(format!(
                "these constraints on steps cannot be expressed: {}",
                h.skipped.iter().cloned().collect::<Vec<_>>().join(", ")
            ))
        } else if !h.unseen.is_empty() {
            let names: Vec<&str> = h.unseen.iter().map(|e| set.m.effect(*e).path.as_str()).collect();
            Some(format!(
                "a promise or constraint depends on whether {} is delivered, which may happen through further calls",
                names.join(", ")
            ))
        } else {
            None
        };
        let handles = set.handles.map(|c| set.m.method(set.only.expect("an action")).contract.calls[c].id.clone());
        Ok(Some(Problem { h, missing, given, legal, outcome, handles }))
    }

    /// The entry in the current model of `session`, and what fixes it.
    fn read(&self, session: &mut Session, s0: World) -> Result<(Entry, Vec<Term>), Trouble> {
        let (entry, mut fixed) = read(&self.h, session, s0, self.handles.as_deref())?;
        for (t, v) in self.outcome.iter().zip(session.truth(&self.outcome)?) {
            // A constant that no assertion mentions has no value, and none is needed.
            fixed.extend(v.map(|v| literal(t.clone(), v)));
        }
        Ok((entry, fixed))
    }

    /// Finish like the current model does.
    fn recipe(&mut self, entry: &WorldValue, keep: bool) -> Result<Recipe, Trouble> {
        let answers = !self.outcome.is_empty();
        Ok(Recipe { map: recipe(&mut self.h, entry, keep, answers)? })
    }

    /// Entries that a recipe finishes.
    fn served(&self, r: &Recipe) -> Term {
        let enc = &self.h.enc;
        let mut finishing = Rewriting::new(&r.map, enc);
        match self.legal.kind() {
            TermKind::And(all) => Term::and(all.iter().map(|t| enc.named(finishing.apply(t))).collect::<Vec<_>>()),
            _ => finishing.apply(&self.legal),
        }
    }
}

/// A way to finish: what every choice of the method is, in terms of the entry.
struct Recipe {
    map: HashMap<Term, Term>,
}

/// `set` names the method. With `at_start`, only entries that are admitted starts count.
///
/// First someone has to be able to finish at all, with the methods below doing what suits. Then
/// what they do is given, whatever their contracts allow, and the method has to finish from there.
/// It is taken to do nothing of its own before its last call, so failing the second question is a
/// conflict only if it could do nothing else.
///
/// Nobody declared can change what an undeclared heir puts in the place of an abstract attribute. That a
/// method is stuck for want of such a change says something about that heir only, so it is a conflict only
/// if the change would not help either. The same goes for calls to what an heir that implements an abstract
/// method may override besides.
pub fn feasible(set: &Setting, at_start: bool, checks: &mut usize) -> Result<Feasible, Trouble> {
    let x = set.m.method(set.only.expect("an action"));
    let states = x.contract.accepts.iter().any(|c| !set.off.contains(&c.id));
    let mut out = Feasible::Yes;
    for handles in std::iter::once(None).chain(unhandled(set, x).into_iter().map(Some)) {
        match feasible_with(&Setting { strict: true, handles, ..copy(set) }, at_start, checks)? {
            // It says that it accepts something, and that may be nothing.
            Feasible::NeverOwes if handles.is_none() && states => out = Feasible::NeverOwes,
            Feasible::Yes | Feasible::NeverOwes => {}
            stuck @ Feasible::Stuck(_) => return Ok(stuck),
            // Another call may still show a conflict.
            unsure => out = unsure,
        }
    }
    Ok(out)
}

/// Its contract asks for nothing that could go wrong: it may refuse whatever it is given, and no required
/// call keeps it from that.
pub fn owes_nothing(auth: &Authority, off: &BTreeSet<String>, x: &Method) -> bool {
    let on = |id: &str| !off.contains(id);
    !x.contract.accepts.iter().any(|c| on(&c.id))
        && x.contract.calls.iter().filter(|c| on(&c.id)).all(|c| !c.body.fallible && is_met(auth, off, &c.body))
}

/// Some arm of the call can never refuse.
fn is_met(auth: &Authority, off: &BTreeSet<String>, c: &RequiredCall) -> bool {
    [Some(&c.primary), c.backup.as_ref()].into_iter().flatten().any(|c| {
        let all = auth.dispatch(c);
        !all.is_empty() && all.iter().all(|id| always_accepts(auth.model().method(*id), off))
    })
}

fn always_accepts(x: &Method, off: &BTreeSet<String>) -> bool {
    x.contract.accepts.iter().any(|c| !off.contains(&c.id) && matches!(c.body.kind, ExprKind::Bool(true)))
}

/// Required calls of which a refusal might leave `x` without a legal outcome although it owes no success.
fn unhandled(set: &Setting, x: &Method) -> Vec<usize> {
    if always_accepts(x, &set.off) {
        return vec![];
    }
    let auth = Authority::with(set.m, set.policies.clone());
    let mut calls = orders(x, &set.off)[0].clone();
    calls.sort();
    calls.retain(|i| {
        let c = &x.contract.calls[*i].body;
        !c.fallible && !is_met(&auth, &set.off, c)
    });
    calls
}

fn feasible_with(set: &Setting, at_start: bool, checks: &mut usize) -> Result<Feasible, Trouble> {
    let found = feasible_as_declared(set, at_start, checks)?;
    let auth = Authority::with(set.m, set.policies.clone());
    let announced = set.m.relations.iter().any(|r| auth.is_announced(r.id));
    let to_come = auth.to_come(Actor::Method(set.only.expect("an action"))).is_some();
    if !matches!(found, Feasible::Stuck(_)) || !announced && !to_come {
        return Ok(found);
    }
    let mut helped = copy(set);
    helped.policies = helped.policies.for_proofs();
    helped.policies.futures = announced;
    match feasible_as_declared(&helped, at_start, checks)? {
        stuck @ Feasible::Stuck(_) => Ok(stuck),
        _ if announced => Ok(Feasible::Unknown(FUTURE.into())),
        _ => Ok(Feasible::Unknown(OVERRIDES.into())),
    }
}

fn feasible_as_declared(set: &Setting, at_start: bool, checks: &mut usize) -> Result<Feasible, Trouble> {
    let _phase = profile::span("can it finish");
    let x = set.m.method(set.only.expect("an action"));
    let orders = orders(x, &set.off);
    let first = search(set, at_start, false, checks)?;
    if !matches!(first, Feasible::Yes) || orders[0].is_empty() {
        return Ok(first);
    }
    for order in 0..orders.len() {
        let given = Setting { still: true, order, ..copy(set) };
        // Calls that deliver only what this action's `only while` admits count as given below. So there
        // has to be such a way for every entry without acting first.
        let watches = |c: &Clause<Restriction>| c.body.verb == ContractVerb::Generates && !set.off.contains(&c.id);
        if x.contract.restrictions.iter().any(watches)
            && !matches!(search(&given, at_start, false, checks)?, Feasible::Yes | Feasible::NeverOwes)
        {
            return Ok(Feasible::Unknown(FIRST.into()));
        }
        // A contract also allows what a call brings about through further calls. An answer from which
        // the method can finish is one for all of that; a restriction of the encoding is none.
        match search(&Setting { wide: true, ..copy(&given) }, at_start, true, checks)? {
            Feasible::Yes | Feasible::NeverOwes => continue,
            Feasible::Stuck(_) | Feasible::Unknown(_) | Feasible::Unanswered(_) => {}
        }
        // What a call does by itself it can do for sure.
        match search(&given, at_start, true, checks)? {
            Feasible::Yes | Feasible::NeverOwes => return Ok(Feasible::Unknown(BELOW.into())),
            Feasible::Stuck(_) if !is_passive(set, x) => {
                return Ok(Feasible::Unknown(FIRST.into()));
            }
            other => return Ok(other),
        }
    }
    Ok(Feasible::Yes)
}

/// Around its required calls, the method can change nothing.
fn is_passive(set: &Setting, x: &Method) -> bool {
    let auth = Authority::with(set.m, set.policies.clone().for_proofs());
    let me = Actor::Method(x.id);
    let frame = auth.frame(x.id);
    let framed = |k| frame.as_ref().is_none_or(|f| f.iter().any(|p| p.kind == k));
    let acts = auth.changes(me).into_iter().chain(auth.creates(me)).any(|d| framed(d.place.kind));
    let calls = x.contract.calls.iter().flat_map(|c| [Some(&c.body.primary), c.body.backup.as_ref()]).flatten();
    let required: BTreeSet<MethodId> = calls.flat_map(|c| auth.dispatch(c)).collect();
    let more = auth.calls(me).iter().any(|c| !matches!(c.callee, Target::Method(id) if required.contains(&id)));
    !acts && (!more || tree_reach(&auth, me).is_empty())
}

fn search(set: &Setting, at_start: bool, answers: bool, checks: &mut usize) -> Result<Feasible, Trouble> {
    undecided(searched(set, at_start, answers, checks), Feasible::Unanswered)
}

fn searched(set: &Setting, at_start: bool, answers: bool, checks: &mut usize) -> Result<Feasible, Trouble> {
    let _phase = profile::span("search");
    let deadline = Instant::now() + TIME.max(set.timeout);
    let Some(mut exits) = Problem::new(set, answers)? else {
        return Ok(Feasible::Unknown("not every action that it needs can be run".into()));
    };
    if let Some(why) = &exits.missing {
        return Ok(Feasible::Unknown(why.clone()));
    }
    let s0 = exits.h.world(0);
    let mut entries = Session::new(Kind::Finite, set.timeout, set.seed)?.with(exits.h.enc.definitions());
    for t in exits.given.iter().chain(&room(&exits.h.enc, s0, set.scope)) {
        entries.assert(t)?;
    }
    if at_start {
        let env = Env::new(s0, Past::Start, &set.givens);
        for c in &set.constraints {
            // Without all of them nothing is known to be a start.
            let Ok(t) = Translator::new(&exits.h.enc).claim(c, &env) else {
                return Ok(Feasible::Unknown(format!("{} cannot be expressed at a start", c.id)));
            };
            entries.assert(&t)?;
        }
        for t in set.start.iter().flat_map(|seen| seen.facts(&exits.h.enc, s0)) {
            entries.assert(&t)?;
        }
    }
    {
        let one = &exits.h.step(1).alts[0];
        entries.assert(&one.on)?;
        // Whoever owes no success still has to get as far as this call.
        let waits = exits.h.waited.as_ref().map(|(n, made)| {
            let before = exits.h.log()[..*n].iter().filter(|(p, _)| *p != Part::Input).map(|(_, t)| t.clone());
            Term::and([Term::not(one.guard.clone())].into_iter().chain(before).chain([made.clone()]))
        });
        let waits = waits.unwrap_or_else(Term::fals);
        let entry = &one.owed;
        entries.assert(&match set.handles {
            Some(_) => Term::and([Term::not(entry.clone()), waits]),
            None => Term::or([entry.clone(), waits]),
        })?;
    }

    let mut out = Feasible::Unknown("too many kinds of entries".into());
    let mut last = None;
    for round in 0..ROUNDS {
        if Instant::now() > deadline {
            out = Feasible::Unknown("time ran out".into());
            break;
        }
        match entries.check(&|_| false, &[])? {
            Answer::Unsat => {
                out = if round == 0 { Feasible::NeverOwes } else { Feasible::Yes };
                break;
            }
            Answer::Unknown(why) => {
                out = Feasible::Unanswered(why);
                break;
            }
            Answer::Sat => {}
        }
        let (entry, fixed) = exits.read(&mut entries, s0)?;
        match exits.h.session().check(&|_| false, &fixed)? {
            Answer::Sat => {}
            Answer::Unknown(why) => {
                out = Feasible::Unanswered(why);
                break;
            }
            Answer::Unsat => {
                out = if answers { Feasible::Stuck(Box::new(entry)) } else { confirm(set, entry, &fixed, checks)? };
                break;
            }
        }
        if last.replace(fixed.clone()) == Some(fixed) {
            out = Feasible::Unknown("a way to finish was found that does not fit its own entry".into());
            break;
        }
        for r in [exits.recipe(&entry.world, true)?, exits.recipe(&entry.world, false)?] {
            let served = exits.served(&r);
            entries.assert(&Term::not(served))?;
        }
    }
    *checks += entries.checks + exits.h.checks();
    Ok(out)
}

/// Allow everything that anyone below could do, with room for more objects, in any order.
fn confirm(set: &Setting, entry: Entry, fixed: &[Term], checks: &mut usize) -> Result<Feasible, Trouble> {
    let _phase = profile::span("confirm");
    let x = set.m.method(set.only.expect("an action"));
    let all = orders(x, &set.off);
    for order in 0..all.len() {
        let wide = Setting { loose: true, order, scope: set.scope + 1 + all[0].len() as u32, ..copy(set) };
        let Some(mut any) = Problem::new(&wide, false)? else {
            return Ok(Feasible::Unknown("not every action that it needs can be run".into()));
        };
        if let Some(why) = any.missing {
            return Ok(Feasible::Unknown(why));
        }
        let used: Vec<Elem> = entry.world.objects.iter().map(|o| o.elem).collect();
        let more = any.h.enc.unused(any.h.world(0), &used).into_iter().filter(|t| !t.is_true()).map(Term::not);
        let all: Vec<Term> = fixed.iter().cloned().chain(more).collect();
        let mut stays = vec![];
        let (enc, from, to) = (&any.h.enc, any.h.world(0), any.h.world(1));
        for (r, value) in &wide.steady {
            for row in enc.rows(*r) {
                let xs: Vec<Obj> = row.iter().map(|e| enc.element(*e)).collect();
                let of = |w| literal(enc.tuple(*r, w, &xs), *value);
                stays.push(Term::implies(Term::and([all_live(enc, from, &xs), of(from)]), of(to)));
            }
        }
        for t in stays {
            any.h.session().assert(&t)?;
        }
        let answer = any.h.session().check(&|_| false, &all)?;
        *checks += any.h.checks();
        match answer {
            Answer::Unsat => {}
            Answer::Sat => return Ok(Feasible::Unknown(HELP.into())),
            Answer::Unknown(why) => return Ok(Feasible::Unanswered(why)),
        }
    }
    Ok(Feasible::Stuck(Box::new(entry)))
}

/// The entry in the current model, and the literals that fix it.
fn read(h: &History, session: &mut Session, s0: World, handles: Option<&str>) -> Result<(Entry, Vec<Term>), Trouble> {
    let enc = &h.enc;
    let one = &h.step(1).alts[0];
    let world = enc.extract(session, s0)?;
    let mut fixed = vec![];
    let mut fix = |t: Term, value: bool| {
        if !t.is_true() && !t.is_false() {
            fixed.push(if value { t } else { Term::not(t) });
        }
    };
    let live: Vec<Elem> = world.objects.iter().map(|o| o.elem).collect();
    for e in enc.all_slots() {
        fix(enc.live(s0, &enc.element(e)), live.contains(&e));
    }
    for ((r, args), v) in &world.facts {
        let xs: Vec<Obj> = args.iter().map(|e| enc.element(*e)).collect();
        fix(enc.tuple(*r, s0, &xs), *v == Some(true));
    }
    let object = match &one.agent.object {
        Some(o) => match concrete(session, &Val::Obj(o.clone()))? {
            V::Elem(e) => e,
            _ => None,
        },
        None => None,
    };
    let mut args = vec![];
    for a in &one.agent.args {
        args.push(concrete(session, a)?);
    }
    for (v, value) in one
        .agent
        .object
        .iter()
        .map(|o| (Val::Obj(o.clone()), V::Elem(object)))
        .chain(one.agent.args.iter().cloned().zip(args.iter().cloned()))
    {
        match (v, value) {
            (Val::Obj(o), V::Elem(e)) => Bounded::options(&o).into_iter().for_each(|(c, x)| fix(c, Some(x) == e)),
            (Val::Set(Set::Table(rows)), V::Set(s)) => rows.into_iter().for_each(|(x, c)| fix(c, s.contains(&x))),
            _ => {}
        }
    }
    fix(one.on.clone(), true);
    let mut holds = |t: &Term| if t.is_true() || t.is_false() { Ok(t.is_true()) } else { session.holds(t) };
    let trouble = match (handles, holds(&one.owed)?) {
        (Some(call), _) => Trap::Unhandled(call.into()),
        (None, false) => Trap::Outcome,
        (None, true) if holds(&one.guard)? => Trap::Clash,
        _ => Trap::Success,
    };
    Ok((Entry { world, object, args, trouble }, fixed))
}

fn all_live(enc: &Bounded, w: World, xs: &[Obj]) -> Term {
    Term::and(xs.iter().map(|x| enc.live(w, x)))
}

struct Row {
    term: Term,
    prior: Term,
    fixed: bool,
    /// Everything in the row exists afterwards. Without that its value means nothing.
    real: Term,
    /// There is a value to keep: everything in it existed before, or it is about a write.
    old: Term,
    right: Option<Term>,
}

/// One part of a step, in the order in which they happen.
enum Piece {
    /// Names with what they stand for.
    Names(Vec<(Term, Term)>),
    Rows(Vec<Row>),
    /// Attempts at one moment of one effect by one invocation, each with the deliveries it meets. If
    /// `asked`, a guarantee may also ask for them some other way.
    Attempts {
        all: Vec<(Term, Vec<(usize, Term)>)>,
        asked: bool,
    },
}

/// How the current model of `h` finishes, in terms of the entry. With `keep`, a tuple whose value
/// did not change is left alone; otherwise it is given that value wherever the method may write.
/// With `answers`, only the outer method's part counts, and that is all after the last call.
fn recipe(h: &mut History, entry: &WorldValue, keep: bool, answers: bool) -> Result<HashMap<Term, Term>, Trouble> {
    fn results(n: &Node, below: bool, out: &mut Vec<Term>) {
        for a in &n.alts {
            match &a.result {
                Some(Val::Obj(o)) => out.extend(Bounded::options(o).into_iter().map(|(c, _)| c)),
                Some(Val::Set(Set::Table(all))) => out.extend(all.iter().map(|(_, c)| c.clone())),
                _ => {}
            }
            out.extend(a.declines.iter().cloned());
        }
        if below {
            n.children.iter().for_each(|c| results(c, below, out));
        }
    }
    fn attempts(n: &Node, block: usize, late: bool, read: &BTreeSet<EffectId>, out: &mut Vec<Piece>) {
        let mut groups: BTreeMap<(usize, EffectId), Vec<&Sending>> = BTreeMap::new();
        for s in n.sendings.iter().filter(|s| s.block == block && s.late == late) {
            groups.entry((s.alt, s.effect)).or_default().push(s);
        }
        out.extend(groups.into_iter().map(|((_, effect), g)| Piece::Attempts {
            all: g.into_iter().map(|s| (s.atom.clone(), s.meets.clone())).collect(),
            asked: read.contains(&effect),
        }));
    }
    fn rows(enc: &Bounded, b: &Block, keep: bool) -> Vec<Row> {
        let of = |e: &Elem| enc.element(*e);
        let mut rows = vec![];
        for e in enc.all_slots() {
            rows.push(Row {
                term: enc.live(b.grown, &of(&e)),
                prior: enc.live(b.before, &of(&e)),
                fixed: false,
                real: Term::tru(),
                old: Term::tru(),
                right: None,
            });
        }
        for r in &b.initial {
            for row in enc.rows(*r) {
                let xs: Vec<Obj> = row.iter().map(of).collect();
                rows.push(Row {
                    term: enc.tuple(*r, b.grown, &xs),
                    prior: enc.tuple(*r, b.before, &xs),
                    fixed: false,
                    real: all_live(enc, b.grown, &xs),
                    old: all_live(enc, b.before, &xs),
                    right: None,
                });
            }
        }
        for ((_, r, row), right) in b.writes.iter().zip(&b.rights) {
            let xs: Vec<Obj> = row.iter().map(of).collect();
            rows.push(Row {
                term: enc.tuple(*r, b.after, &xs),
                prior: enc.tuple(*r, b.grown, &xs),
                fixed: !keep,
                real: all_live(enc, b.grown, &xs),
                old: Term::tru(),
                right: Some(right.clone()),
            });
        }
        rows
    }
    fn walk(enc: &Bounded, n: &Node, keep: bool, below: bool, read: &BTreeSet<EffectId>, out: &mut Vec<Piece>) {
        if below {
            out.push(Piece::Names(n.meaning.clone()));
        }
        for (i, b) in n.blocks.iter().enumerate() {
            attempts(n, i, false, read, out);
            out.push(Piece::Rows(rows(enc, b, keep)));
            out.push(Piece::Names(b.meaning.clone()));
            attempts(n, i, true, read, out);
            if let Some(c) = n.children.get(i).filter(|_| below) {
                walk(enc, c, keep, below, read, out);
            }
        }
        if let Some(u) = &n.undo {
            let all = undone(enc, n.entry, u.end, n.exit, &u.relations, u.grew);
            out.push(Piece::Names(
                all.into_iter().map(|(t, back, on)| (t, Term::ite(u.when.clone(), back, on))).collect(),
            ));
        }
    }
    let mut map: HashMap<Term, Term> = HashMap::new();
    let (mut pieces, mut ask, mut choices) = (vec![], vec![], vec![]);
    {
        let enc = &h.enc;
        let n = h.step(1);
        let read = guaranteed_effects(enc.layout().m);
        results(n, !answers, &mut choices);
        walk(enc, n, keep, !answers, &read, &mut pieces);
        // A stable row counts from the moment at which everything in it exists.
        for r in
            enc.layout().m.relations.iter().filter(|r| !r.mutable && !matches!(r.definition, Definition::Derived(_)))
        {
            for row in enc.rows(r.id).iter().filter(|row| !answers && !row.iter().all(|e| entry.is_live(*e))) {
                let xs: Vec<Obj> = row.iter().map(|e| enc.element(*e)).collect();
                ask.push((enc.tuple(r.id, n.entry, &xs), all_live(enc, n.entry, &xs)));
            }
        }
    }
    let (enc, session) = h.parts();
    for c in choices {
        let v = session.holds(&c)?;
        map.insert(c, Term::bool(v));
    }
    for (t, old) in ask {
        let v = session.holds(&t)?;
        map.insert(t.clone(), Term::ite(old, t, Term::bool(v)));
    }
    for piece in pieces {
        let mut named: Vec<(Term, Term)> = vec![];
        match piece {
            Piece::Rows(rows) => {
                // Who existed before, in terms of the entry.
                let mut before = Rewriting::new(&map, enc);
                let olds: Vec<Term> = rows.iter().map(|r| before.apply(&r.old)).collect();
                for (row, was_there) in rows.into_iter().zip(olds) {
                    if row.term == row.prior || row.term.is_true() || row.term.is_false() {
                        continue;
                    }
                    let (v, was) = (session.holds(&row.term)?, session.holds(&row.prior)?);
                    let moved = v != was;
                    let right = match &row.right {
                        Some(r) if row.fixed => session.holds(r)?,
                        _ => false,
                    };
                    let set = moved && session.holds(&row.real)? || right;
                    let before = map.get(&row.prior).cloned().unwrap_or(row.prior);
                    // A row of a newcomer has nothing to keep.
                    let old = !moved && session.holds(&row.old)?;
                    map.insert(
                        row.term,
                        if set {
                            Term::bool(v)
                        } else if old {
                            before
                        } else {
                            Term::ite(was_there, before, Term::bool(v))
                        },
                    );
                }
            }
            // These follow from the values.
            Piece::Names(all) => named = all,
            Piece::Attempts { all: group, asked } => {
                let mut met: BTreeSet<usize> = BTreeSet::new();
                for (atom, meets) in &group {
                    if session.holds(atom)? {
                        for (clause, when) in meets {
                            if session.holds(when)? {
                                met.insert(*clause);
                            }
                        }
                    }
                }
                for (atom, meets) in group {
                    if asked && session.holds(&atom)? && !meets.iter().any(|(c, _)| met.contains(c)) {
                        named.push((atom, Term::tru()));
                        continue;
                    }
                    // Attempts that no promise asks for are left out.
                    named.push((atom, Term::or(meets.into_iter().filter(|(c, _)| met.contains(c)).map(|(_, t)| t))));
                }
            }
        }
        if !named.is_empty() {
            let mut rewriting = Rewriting::new(&map, enc);
            let named: Vec<(Term, Term)> = named
                .into_iter()
                .filter(|(t, _)| !t.is_true() && !t.is_false())
                .map(|(name, t)| (name, rewriting.apply(&t)))
                .collect();
            map.extend(named);
        }
    }
    Ok(map)
}
