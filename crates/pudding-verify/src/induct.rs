//! Preservation by every step, in the unbounded encoding (semantics.md, B3).
//!
//! A step is a tree of direct actions. Goals are therefore read at internal instants too, as an
//! invariant `J` with two worlds: `e`, the committed entry of the step, says which objects are
//! old, and the instant itself gives the values. `J` is asked only of old objects; quantifiers
//! inside a goal still range over newcomers. Newcomers are settled at commit, where the
//! constraints on arrivals hold.
//!
//! A step is one operation of the outside caller: any number of the actions that it is admitted to, one
//! after the other, with one commit at the end (D57). So every action begins at an internal instant,
//! also those that nobody in the model calls, and what holds at commits only is no help to it.
//! Constraints on committed worlds are tried as invariants inside like goals that are proved.
//!
//! An actor is *safe* if it keeps `J` whenever and for whomever it runs, by its contract or by its
//! direct actions together with the safety of everything it may call. Trees are finite, so
//! safety may be assumed of callees while it is shown for callers. A whole outer step can also be
//! handled by what it may change in total and the constraints at both ends.
//!
//! Candidates that fail are dropped and the rest is tried again, so no survivor rests on a goal
//! that failed. Every obligation lists the goals it used, and a survivor's support is what
//! those need in turn.

use crate::acts::*;
use crate::encode::*;
use crate::observe::dependencies;
use crate::occur::{values, Around};
use crate::parts::Parts;
use crate::prover::{Attempt, Proof, Prover};
use crate::session::Trouble;
use crate::translate::{Binding, Env, Past, Translator, Val};
use pudding_sema::authority::{self, Actor, Authority, Decision, Direct, PlaceKind, Target};
use pudding_sema::core::*;
use pudding_smt::{Quantifier as Q, Term};
use pudding_util::profile;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Duration;

/// A goal in the induction.
#[derive(Clone)]
pub struct Subject<'m> {
    pub claim: &'m Claim,
    /// The proof that it holds at the start, if it says something there.
    pub base: Option<Proof>,
    /// Established before: it holds at every boundary for sure, and here it is only tried as an
    /// invariant at internal instants. The ids are what its proof rests on.
    pub lemma: Option<Vec<String>>,
}

/// A name of its own for each goal. A claim that is taken apart gives several goals with one id, and a proof
/// that used one of them says nothing about the others. The first has the id of the claim for its name.
/// Ids have no spaces, so no name is the id of another claim.
fn names(goals: &[Subject]) -> (Vec<String>, HashMap<String, usize>) {
    let mut met: HashMap<&str, usize> = HashMap::new();
    let mut name = |id| {
        let n = met.entry(id).and_modify(|n| *n += 1).or_insert(1);
        if *n == 1 {
            id.to_string()
        } else {
            format!("{id} part {n}")
        }
    };
    let names: Vec<String> = goals.iter().map(|g| name(&g.claim.id)).collect();
    let places: HashMap<String, usize> = names.iter().cloned().enumerate().map(|(i, name)| (name, i)).collect();
    assert_eq!(places.len(), names.len(), "each goal of an induction has a name of its own");
    (names, places)
}

/// The entries for which a clause about a method was proved.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Entries {
    /// Whatever the world is.
    Any,
    /// Every entry that a history has, given the proved goals.
    Reached,
    /// Entries at committed worlds. Invocations inside other operations, which include the later ones
    /// of an outside caller, are not covered.
    Committed,
}

/// An invocation as a whole.
pub(crate) struct Whole {
    pub exit: World,
    pub agent: Agent,
    pub result: Option<Val>,
    /// What its required calls answered.
    pub answers: Answers,
    /// What contracts say about its deliveries.
    pub told: Vec<Told>,
}

/// Something that the contract of an invocation, or of a call that it has to make, says about what
/// was delivered at its return.
pub(crate) struct Told {
    /// The invocation runs and succeeds.
    pub when: Term,
    /// It was delivered; without a name it was for certain.
    pub name: Option<Term>,
    pub effect: EffectId,
    pub row: Vec<Obj>,
    /// Only what was delivered beneath an invocation on this object is meant.
    pub local: Option<Obj>,
    /// Receivers of the invocation and of those above it.
    pub around: Vec<Obj>,
    /// It speaks of the whole invocation and not of a call beneath it.
    pub whole: bool,
    pub ids: Vec<String>,
}

/// A method that a required call enters, and what became of it.
struct Answer {
    /// Where it was made.
    at: World,
    /// It accepted.
    accepted: Term,
    result: Option<Val>,
}

/// A proof was found once, and not again when it was asked what it rests on. Then it does not count.
pub(crate) const UNREPEATED: &str = "a proof was found and could not be repeated";

/// Why a goal was dropped.
#[derive(Clone, Debug)]
pub struct Failure {
    /// The step or part of a step that may break it.
    pub action: String,
    /// The solver gave up, rather than finding a countermodel.
    pub unknown: Option<String>,
}

impl Failure {
    pub(crate) fn unrepeated() -> Failure {
        Failure { action: "it was not shown a second time".into(), unknown: Some(UNREPEATED.into()) }
    }
}

/// What was found out about an obligation before.
#[derive(Clone, Debug)]
enum Found {
    /// This counts as long as all its premises are in force.
    Proved(Proof),
    Failed(Failed),
}

/// Nothing was proved from these premises. That says something only where there are no others.
#[derive(Clone, Debug)]
struct Failed {
    unknown: Option<String>,
    /// Goals in force.
    active: BTreeSet<usize>,
    /// Limits that were withdrawn, of those that are premises: see [`Induction::withdrawn_premises`].
    off: BTreeSet<String>,
}

/// The result for one goal: what the proof that steps keep it rests on, or why there is none.
pub type Kept = Result<Proof, Failure>;

type Fails = BTreeMap<usize, Failure>;

/// Required calls of required calls are followed this far. Leaving some out keeps proofs valid.
const CALL_DEPTH: usize = 3;

/// Work for finding out which policies, seals and frames one proof needs: trials, and attempts to
/// prove something in them. Not measured in time, so that the answer is the same on every machine.
const SUPPORT_WORK: usize = 5000;
/// An attempt that the solver gives up takes as long as many others.
const UNANSWERED: usize = 20;

/// Authorities with something withdrawn that are kept at a time.
const MOST_TRIED: usize = 8;

pub struct Induction<'m> {
    pub(crate) m: &'m Model,
    options: authority::Options,
    pub(crate) auth: Arc<Authority<'m>>,
    /// What follows from `auth`.
    facts: Arc<Facts>,
    shared: Arc<Shared>,
    /// The authority with something withdrawn, under the last few sets of options.
    known: HashMap<RulesKey, Rules<'m>>,
    /// The part of the model to which a trial is confined.
    slice: Option<Slice>,
    /// Results of [`Induction::never_succeeds`] within one search for a support.
    never: HashMap<Never, Option<Proof>>,
    /// Trials so far, and attempts to prove something.
    work: usize,
    pub(crate) prover: Prover<'m>,
    pub(crate) givens: HashMap<GivenId, Binding>,
    /// For instants inside a step, where a binding may have no unique match: any value stands for one
    /// that is missing, so that nothing proved depends on it.
    pub(crate) inside_givens: HashMap<GivenId, Binding>,
    pub(crate) constraints: Vec<&'m Claim>,
    pub(crate) goals: Vec<Subject<'m>>,
    /// What premises call each goal, and the same the other way round. See [`names`].
    names: Vec<String>,
    places: HashMap<String, usize>,
    /// How many of the goals somebody asked for. The rest are constraints on committed worlds, which are
    /// tried as invariants inside steps.
    asked: usize,
    /// What each goal reads, and the same the other way round.
    reads: Vec<Footprint>,
    readers: Readers,
    /// The parts to which each goal belongs.
    own_parts: Vec<BTreeSet<usize>>,
    /// Goals in force as hypotheses.
    pub(crate) active: BTreeSet<usize>,
    /// Of whom goals are required inside a step.
    whom: Whom,
    /// Results by obligation. Its text determines the obligation, whatever policies led to it: what has no premise
    /// of its own has to be in the text, see [`Induction::terms_of`].
    cache: HashMap<(String, usize), Found>,
    pub(crate) used: BTreeMap<usize, Vec<Proof>>,
    counter: usize,
    parts: Parts<'m>,
    /// The parts whose claims are hypotheses; all without it.
    focus: Option<BTreeSet<usize>>,
    /// Within one round over all actors: what each part of a step may break. Goals, hypotheses and
    /// policies are the same throughout, but one actor is met below many others.
    round: Option<Round>,
    /// What the contracts met so far in one invocation say about deliveries.
    told: Vec<Told>,
}

/// All that the answer of [`Induction::never_succeeds`] depends on, besides what stays as it is throughout a
/// search for a support: the slice, the lemmas and the bindings.
#[derive(PartialEq, Eq, Hash)]
struct Never {
    method: MethodId,
    /// It is a step of its own.
    outer: bool,
    active: BTreeSet<usize>,
    whom: Whom,
    rules: RulesKey,
    off: BTreeSet<String>,
}

/// All that a search for the support of some goals has to look at.
///
/// It is made of whole [`Parts`]: no claim, contract or definition that mentions something in it
/// mentions anything outside. So what an actor from outside (a *stranger*) promises says nothing
/// about the goals, and all strangers that may cause the same changes in here are alike. See
/// `docs/semantics.md`, B3.
struct Slice {
    parts: BTreeSet<usize>,
    /// Everything in these parts that can change.
    kinds: Arc<BTreeSet<PlaceKind>>,
}

#[derive(Default)]
struct Round {
    deeds: HashMap<Deed, Fails>,
    /// Results of [`Induction::safety`].
    safety: HashMap<Actor, Fails>,
}

/// A part of a step that is judged by itself.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Deed {
    Contract(MethodId),
    Own(Actor),
    Commit,
}

/// Of whom a goal is required at an instant inside a step. Each is a different invariant, and any of
/// them will do.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Whom {
    /// Objects that existed at the entry, wherever the goal speaks for all objects.
    Old,
    /// Everyone, but only as a receiver if they existed at the entry.
    OldReceivers,
    /// Everyone from the moment they are introduced.
    Everyone,
    /// For goals about pairs of worlds: everyone, comparing the instant with the entry of the step.
    Pairs,
    /// The same for receivers that existed at the entry. Newcomers are settled at commit.
    OldPairs,
}

impl Whom {
    fn is_pairs(self) -> bool {
        matches!(self, Whom::Pairs | Whom::OldPairs)
    }
}

type PerActor<T> = Mutex<HashMap<Actor, Arc<Vec<T>>>>;

/// What follows from an authority and is asked for with every obligation: whom somebody may
/// introduce, and the write footprint of each actor (see `docs/semantics.md`, B3).
struct Facts {
    /// Families of which somebody may introduce members.
    growing: BTreeSet<TypeId>,
    /// Everything that somebody may introduce.
    born: Vec<authority::Place>,
    /// Actors whose invocation or action can be a step.
    outer: Vec<Actor>,
    places: PerActor<authority::Place>,
    writes: PerActor<Direct>,
    creates: PerActor<Direct>,
    callees: PerActor<Actor>,
}

fn remember<T>(known: &PerActor<T>, a: Actor, find: impl FnOnce() -> Vec<T>) -> Arc<Vec<T>> {
    let there = |known: &PerActor<T>| known.lock().unwrap_or_else(|e| e.into_inner()).get(&a).cloned();
    there(known).unwrap_or_else(|| {
        let found = Arc::new(find());
        known.lock().unwrap_or_else(|e| e.into_inner()).entry(a).or_insert(found).clone()
    })
}

/// The policies under one set of options, with what follows from them.
type Rules<'m> = (Arc<Authority<'m>>, Arc<Facts>);
/// Whether all inventories are open, and the ids of withdrawn rules.
type RulesKey = (bool, BTreeSet<String>);

/// More sets of options than this are not kept for others.
const MOST_KNOWN: usize = 16;

/// What the inductions about one model have in common. Most of them ask about the same policies.
#[derive(Default)]
pub struct Shared(Mutex<HashMap<RulesKey, Arc<Known>>>);

#[derive(Default)]
struct Known {
    tables: Arc<authority::Tables>,
    facts: OnceLock<Arc<Facts>>,
}

impl Shared {
    /// The same whoever asks first.
    fn rules<'m>(&self, m: &'m Model, options: &authority::Options) -> Rules<'m> {
        let place = {
            let mut known = self.0.lock().unwrap_or_else(|e| e.into_inner());
            let key = (options.open_inventories, options.without.clone());
            if known.len() >= MOST_KNOWN && !known.contains_key(&key) {
                known.clear();
            }
            known.entry(key).or_default().clone()
        };
        let auth = Arc::new(Authority::sharing(m, options.clone(), place.tables.clone()));
        let facts = place.facts.get_or_init(|| Arc::new(Facts::new(m, &auth))).clone();
        (auth, facts)
    }
}

/// What a goal reads, for [`Induction::affected`]. Anything that is not understood makes the goal
/// one that everything affects.
struct Footprint {
    /// Any change may matter.
    everything: bool,
    relations: BTreeSet<RelId>,
    /// Families whose populations it speaks about.
    ranges: BTreeSet<TypeId>,
}

impl Footprint {
    fn of(m: &Model, claim: &Claim) -> Footprint {
        let (mut relations, mut types) = (BTreeSet::new(), BTreeSet::new());
        dependencies(m, &claim.formula, &mut relations, &mut types);
        types.extend(claim.binders.iter().filter_map(|v| ordinary(m, &m.var(*v).ty)));
        let layout = crate::layout::Layout::new(m);
        // A finite type has no newcomers.
        let ranges = types.into_iter().filter(|t| m.entity(*t).is_some()).map(|t| layout.family(t)).collect();
        // Any change may be one for undeclared descendants, and a goal about two worlds may read when
        // somebody was introduced.
        let everything = !matches!(claim.timing, Timing::World | Timing::Stable)
            || relations.iter().any(|r| layout.is_left_open(*r));
        Footprint { everything, relations, ranges }
    }

    fn is_clear_of(&self, m: &Model, c: &Effectives) -> bool {
        let family = |t: &TypeId| crate::layout::Layout::new(m).family(*t);
        !self.everything
            && self.relations.is_disjoint(&c.relations)
            && !c.born.iter().any(|t| self.ranges.contains(&family(t)))
    }
}

/// The goals by what they read.
#[derive(Default)]
struct Readers {
    of_everything: BTreeSet<usize>,
    of_relation: HashMap<RelId, Vec<usize>>,
    of_family: HashMap<TypeId, Vec<usize>>,
}

impl Readers {
    fn new(reads: &[Footprint]) -> Readers {
        let mut out = Readers::default();
        for (i, f) in reads.iter().enumerate() {
            if f.everything {
                out.of_everything.insert(i);
                continue;
            }
            f.relations.iter().for_each(|r| out.of_relation.entry(*r).or_default().push(i));
            f.ranges.iter().for_each(|t| out.of_family.entry(*t).or_default().push(i));
        }
        out
    }
}

impl Facts {
    fn new(m: &Model, auth: &Authority) -> Facts {
        let _phase = profile::span("facts about actors");
        let born: Vec<authority::Place> =
            auth.actors().into_iter().flat_map(|a| auth.creates(a)).map(|d| d.place).collect();
        let layout = crate::layout::Layout::new(m);
        let growing = born
            .iter()
            .filter_map(|p| if let PlaceKind::New(t) = p.kind { Some(layout.family(t)) } else { None })
            .collect();
        Facts {
            growing,
            born,
            outer: outer_actors(auth),
            places: Mutex::default(),
            writes: Mutex::default(),
            creates: Mutex::default(),
            callees: Mutex::default(),
        }
    }
}

/// Worlds of one obligation.
#[derive(Clone, Copy)]
struct Scene {
    e: World,
    v: World,
    /// `v` is a commit.
    outer: bool,
}

/// What an obligation lets change, to leave out goals that cannot be affected.
struct Effectives {
    relations: BTreeSet<RelId>,
    born: Vec<TypeId>,
}

impl Effectives {
    fn of(bounds: &[authority::Place]) -> Effectives {
        let mut out = Effectives { relations: BTreeSet::new(), born: vec![] };
        for p in bounds {
            match p.kind {
                PlaceKind::Relation(r) => drop(out.relations.insert(r)),
                PlaceKind::New(t) => out.born.push(t),
                PlaceKind::Effect(_) => {}
            }
        }
        out
    }
}

impl<'m> Induction<'m> {
    /// `shared` is for this model only. `givens` are readable at every boundary. `constraints` are those in force there.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        m: &'m Model,
        shared: Arc<Shared>,
        options: authority::Options,
        off: BTreeSet<String>,
        givens: HashMap<GivenId, Binding>,
        constraints: Vec<&'m Claim>,
        goals: Vec<Subject<'m>>,
        timeout: Duration,
        seed: Option<u32>,
    ) -> Result<Induction<'m>, Trouble> {
        let _phase = profile::span("setup");
        profile::add("inductions", 1);
        let parts = Parts::new(m);
        let asked = goals.len();
        let mut goals = goals;
        {
            // Those that have nothing to do with what is to be shown are left out.
            let open = goals.iter().filter(|g| g.lemma.is_none());
            let near: Vec<BTreeSet<usize>> = open.map(|g| parts.find(&parts.of_claim(g.claim))).collect();
            let matters = |c: &Claim| {
                let own = parts.find(&parts.of_claim(c));
                near.is_empty() || own.is_empty() || near.iter().any(|p| p.is_empty() || !p.is_disjoint(&own))
            };
            for c in constraints.iter().copied().filter(|c| c.timing == Timing::World && matters(c)) {
                goals.push(Subject { claim: c, base: None, lemma: Some(vec![c.id.clone()]) });
            }
        }
        let reads: Vec<Footprint> = goals.iter().map(|g| Footprint::of(m, g.claim)).collect();
        // A value of a finite type always exists, so it cannot stand for a missing match.
        let (inside_givens, mut givens) = (givens.clone(), givens);
        for (g, b) in &mut givens {
            if *b == Binding::Established && ordinary(m, &m.given(*g).ty).is_none() {
                *b = Binding::Exact;
            }
        }
        let options = options.for_proofs();
        let (names, places) = names(&goals);
        let (auth, facts) = shared.rules(m, &options);
        Ok(Induction {
            m,
            own_parts: goals.iter().map(|g| parts.find(&parts.of_claim(g.claim))).collect(),
            parts,
            focus: None,
            facts,
            shared,
            told: vec![],
            round: None,
            auth,
            known: HashMap::new(),
            slice: None,
            never: HashMap::new(),
            work: 0,
            options,
            prover: Prover::new(m, off, timeout, seed)?,
            givens,
            inside_givens,
            constraints,
            readers: Readers::new(&reads),
            reads,
            goals,
            names,
            places,
            asked,
            active: BTreeSet::new(),
            whom: Whom::Old,
            cache: HashMap::new(),
            used: BTreeMap::new(),
            counter: 0,
        })
    }

    pub fn checks(&self) -> usize {
        self.prover.session.checks
    }

    /// Follow a change of `options`.
    fn reauthorize(&mut self) {
        let (m, options) = (self.m, &self.options);
        let Some(slice) = &self.slice else {
            (self.auth, self.facts) = self.shared.rules(m, options);
            return;
        };
        let key = (options.open_inventories, options.without.clone());
        if self.known.len() >= MOST_TRIED && !self.known.contains_key(&key) {
            self.known.clear();
        }
        let known = self.known.entry(key).or_insert_with(|| {
            let auth = Arc::new(Authority::about(m, options.clone(), slice.kinds.clone()));
            let facts = Arc::new(Facts::new(m, &auth));
            (auth, facts)
        });
        (self.auth, self.facts) = known.clone();
    }

    /// The slice for a search about these goals. `None` if it cannot be told apart from the rest.
    fn slice(&self, goals: &[usize]) -> Option<Slice> {
        let mut parts = BTreeSet::new();
        for i in goals {
            let own = &self.own_parts[*i];
            if own.is_empty() || self.reads[*i].everything {
                return None;
            }
            parts.extend(own);
        }
        // What a method that has to be called promises may be about anything.
        let calls = |x: &&Method| !x.contract.calls.is_empty();
        if self.m.methods.iter().filter(calls).any(|x| !self.parts_of(Actor::Method(x.id)).is_disjoint(&parts)) {
            return None;
        }
        let kinds = Arc::new(self.kinds_in(&parts).collect());
        Some(Slice { parts, kinds })
    }

    /// Whether nothing but these changes, all in the slice, matters of an actor.
    fn is_stranger(&self, a: Actor, places: &[authority::Place]) -> bool {
        let Some(slice) = &self.slice else { return false };
        let free = |p: &authority::Place| p.args.iter().all(authority::Pin::is_any);
        a != Actor::External && self.parts_of(a).is_disjoint(&slice.parts) && places.iter().all(free)
    }

    /// A proof that a method cannot succeed, whatever it may change. Then it breaks nothing, not even
    /// what it says nothing about.
    ///
    /// What the methods below it do is not looked at, so nothing is found of one that has to call.
    fn never_succeeds(&mut self, a: Actor, outer: bool) -> Result<Option<Proof>, Trouble> {
        let Actor::Method(id) = a else { return Ok(None) };
        if !self.m.method(id).contract.calls.is_empty() {
            return Ok(None);
        }
        let key = Never {
            method: id,
            outer,
            active: self.active.clone(),
            whom: self.whom,
            rules: (self.options.open_inventories, self.options.without.clone()),
            off: self.prover.off.clone(),
        };
        if let Some(known) = self.never.get(&key) {
            return Ok(known.clone());
        }
        let parts = self.parts_of(a);
        let places: Vec<authority::Place> = self
            .kinds_in(&parts)
            .map(|kind| {
                let count = if let PlaceKind::Relation(r) = kind { self.m.relation(r).params.len() } else { 1 };
                authority::Place { kind, args: vec![authority::Pin::Any; count] }
            })
            .collect();
        self.prover.enc.near = Some(self.parts.families(&parts));
        self.focus = Some(parts);
        self.prover.session.push()?;
        let u = if outer { self.commit_world()? } else { self.instant()?.1 };
        let mut out = None;
        if let Some(run) = self.run_within(a, u, &places)? {
            if outer {
                self.committed(run.exit, Some(u))?;
                self.invariants(run.exit, false)?;
            }
            let assumed = self.assumed();
            self.work += 1;
            if let Attempt::Proved(p) = self.prover.entails(&[], &Term::fals(), &|id| assumed.contains(id))? {
                out = Some(p);
            }
        }
        self.prover.session.pop()?;
        self.focus = None;
        self.prover.enc.near = None;
        self.never.insert(key, out.clone());
        Ok(out)
    }

    /// Everything in these parts that can change.
    fn kinds_in<'a>(&'a self, parts: &'a BTreeSet<usize>) -> impl Iterator<Item = PlaceKind> + 'a {
        let relations =
            self.m.relations.iter().map(|r| (PlaceKind::Relation(r.id), (BTreeSet::from([r.id]), BTreeSet::new())));
        let types = self.m.types.iter().map(|t| (PlaceKind::New(t.id), (BTreeSet::new(), BTreeSet::from([t.id]))));
        relations.chain(types).filter(|(_, x)| !self.parts.find(x).is_disjoint(parts)).map(|(kind, _)| kind)
    }

    /// Forget about failures of a stranger that never succeeds.
    fn unless_never(&mut self, a: Actor, outer: bool, fails: Fails) -> Result<Fails, Trouble> {
        if fails.is_empty() {
            return Ok(fails);
        }
        let Some(p) = self.never_succeeds(a, outer)? else { return Ok(fails) };
        for i in fails.keys() {
            self.used.entry(*i).or_default().push(p.clone());
        }
        Ok(Fails::new())
    }

    /// An invocation by a stranger that entered at `u`.
    fn run_stranger(&mut self, a: Actor, u: World) -> Result<World, Trouble> {
        let method = if let Actor::Method(id) = a { Some(self.m.method(id)) } else { None };
        let change = self.change(&self.places(a), method, &Agent::default(), u, None);
        self.after(u, change)
    }

    /// Whether a claim is a hypothesis now.
    ///
    /// What is known about one part of the model says nothing about another (see [`Parts`]), and
    /// with all of it in every query, independent entities multiply each other's cost. Leaving out
    /// hypotheses is always sound: what follows from fewer follows from all.
    fn is_relevant(&self, c: &Claim) -> bool {
        let Some(focus) = &self.focus else { return true };
        let parts = self.parts.find(&self.parts.of_claim(c));
        parts.is_empty() || !parts.is_disjoint(focus)
    }

    /// The parts to which an action belongs.
    fn parts_of(&self, a: Actor) -> BTreeSet<usize> {
        match a {
            Actor::Method(id) => self.parts.of(id).clone(),
            _ => BTreeSet::new(),
        }
    }

    fn two_state(&self, i: usize) -> bool {
        !matches!(self.goals[i].claim.timing, Timing::World | Timing::Stable)
    }

    pub(crate) fn name(&mut self, what: &str) -> String {
        self.counter += 1;
        format!("{what}{}", self.counter)
    }

    // ---- Decisions ----

    /// Decide all goals together.
    pub fn run(&mut self) -> Result<Vec<Kept>, Trouble> {
        let mut out: Vec<Option<Kept>> = self.goals.iter().map(|_| None).collect();
        let persistent: Vec<usize> = (0..self.goals.len()).filter(|i| !self.two_state(*i)).collect();
        let mut open = persistent.clone();
        // First exempt newcomers wherever a goal speaks for all objects, then less. After
        // each round survivors stay as lemmas, and what failed beside others is tried again.
        for whom in [Whom::Old, Whom::OldReceivers, Whom::Everyone] {
            if open.iter().all(|i| self.goals[*i].lemma.is_some()) {
                break;
            }
            self.whom = whom;
            self.cache.clear();
            let _phase = profile::span(match whom {
                Whom::Old => "round 1: old objects",
                Whom::OldReceivers => "round 2: old receivers",
                _ => "round 3: everyone",
            });
            loop {
                let phase = profile::span("proof");
                let (kept, failed) = self.survivors(&open)?;
                drop(phase);
                profile::add("candidates dropped", failed.len());
                let news: Vec<usize> = kept.iter().copied().filter(|i| self.goals[*i].lemma.is_none()).collect();
                // The proofs of all that was kept, from the last round.
                let proofs = std::mem::take(&mut self.used);
                for i in &news {
                    out[*i] = Some(self.support(*i, &proofs)?.ok_or_else(Failure::unrepeated));
                }
                for i in &news {
                    if let Some(Ok(p)) = &out[*i] {
                        self.goals[*i].lemma = Some(p.premises().to_vec());
                    }
                }
                self.cache.clear();
                let left: Vec<usize> = failed.keys().copied().filter(|i| self.goals[*i].lemma.is_none()).collect();
                for (i, why) in failed {
                    if self.goals[i].lemma.is_none() {
                        out[i] = Some(Err(why));
                    }
                }
                let again = !news.is_empty() && !left.is_empty();
                open =
                    persistent.iter().copied().filter(|i| self.goals[*i].lemma.is_some() || left.contains(i)).collect();
                if !again {
                    break;
                }
            }
        }
        self.whom = Whom::Old;
        self.cache.clear();
        self.active = BTreeSet::new();
        let pairs: Vec<usize> = (0..self.goals.len()).filter(|i| self.two_state(*i)).collect();
        for i in pairs {
            out[i] = Some(self.over_steps(i)?);
        }
        out.truncate(self.asked);
        Ok(out.into_iter().enumerate().map(|(i, r)| r.unwrap_or_else(|| self.known(i))).collect())
    }

    fn known(&self, _i: usize) -> Kept {
        Err(Failure { action: "not needed".into(), unknown: None })
    }

    /// The largest set found that every step keeps, and why the others fell out.
    fn survivors(&mut self, among: &[usize]) -> Result<(Vec<usize>, Fails), Trouble> {
        let mut dropped = Fails::new();
        loop {
            let set: Vec<usize> = among.iter().copied().filter(|i| !dropped.contains_key(i)).collect();
            if set.iter().all(|i| self.goals[*i].lemma.is_some()) {
                return Ok((vec![], dropped));
            }
            let fails = self.breaks(&set)?;
            if fails.is_empty() {
                return Ok((set, dropped));
            }
            dropped.extend(fails);
        }
    }

    /// Goals of the set to give up, because some step may break them. Empty if every step keeps
    /// all of them.
    fn breaks(&mut self, set: &[usize]) -> Result<Fails, Trouble> {
        self.round = Some(Round::default());
        let out = self.breaks_all(set);
        self.round = None;
        out
    }

    /// Every step is an operation by the outside caller. Its parts keep the goals and the constraints
    /// settle newcomers at commit, or whatever it may change in total does not matter.
    fn breaks_all(&mut self, set: &[usize]) -> Result<Fails, Trouble> {
        self.active = set.iter().copied().collect();
        self.used.clear();
        profile::add("rounds over all actors", 1);
        let a = Actor::External;
        let inside = self.safety(vec![a], set, &BTreeSet::new())?.remove(&a).unwrap_or_default();
        let commit = self.commit(set)?;
        if inside.is_empty() && commit.is_empty() {
            return Ok(Fails::new());
        }
        let whole = self.whole(a, set, false)?;
        let bad: BTreeSet<usize> =
            whole.keys().copied().filter(|i| !inside.is_empty() || commit.contains_key(i)).collect();
        let cause = if inside.is_empty() { &commit } else { &inside };
        let first: Vec<usize> = bad.iter().copied().filter(|i| cause.contains_key(i)).collect();
        // Lemmas are only given up as invariants inside steps.
        let lemmas: Vec<usize> = cause.keys().copied().filter(|i| self.goals[*i].lemma.is_some()).collect();
        let blamed = match (bad.is_empty(), first.is_empty(), lemmas.is_empty()) {
            (true, ..) => return Ok(Fails::new()),
            (_, false, _) => first,
            (_, _, false) => lemmas,
            _ => bad.into_iter().collect(),
        };
        let why = |i: &usize| cause.get(i).or(whole.get(i)).expect("it failed").clone();
        Ok(blamed.into_iter().map(|i| (i, why(&i))).collect())
    }

    /// Which goals each of these actors, and every actor below, may break at some instant after
    /// which `J` is needed. Those in `direct` have to keep it at every instant of their own.
    fn safety(
        &mut self,
        mut need: Vec<Actor>,
        set: &[usize],
        direct: &BTreeSet<Actor>,
    ) -> Result<BTreeMap<Actor, Fails>, Trouble> {
        struct Part {
            /// What the contract does not keep.
            open: Option<Fails>,
            /// What its own actions and everyone below may break.
            inside: Fails,
            callees: Arc<Vec<Actor>>,
        }
        impl Part {
            fn fails(&self) -> &Fails {
                match &self.open {
                    // An invariant that breaks inside is no hypothesis for the rest, so the
                    // contract alone decides.
                    Some(open) if !self.inside.is_empty() => open,
                    _ => &self.inside,
                }
            }
        }
        // Within a round, what was found of an actor stays: it was found with everyone below it.
        let mut settled = self.round.as_mut().filter(|_| direct.is_empty()).map(|r| std::mem::take(&mut r.safety));
        let is_settled = |a: &Actor, s: &Option<HashMap<Actor, Fails>>| s.as_ref().is_some_and(|s| s.contains_key(a));
        let asked = need.clone();
        let mut parts: BTreeMap<Actor, Part> = BTreeMap::new();
        let mut at = 0;
        while at < need.len() {
            let a = need[at];
            at += 1;
            if parts.contains_key(&a) || is_settled(&a, &settled) {
                continue;
            }
            let open = match a {
                Actor::Method(id) if !direct.contains(&a) => Some(self.by_contract(id, set)?),
                _ => None,
            };
            if open.as_ref().is_some_and(BTreeMap::is_empty) {
                parts.insert(a, Part { open, inside: Fails::new(), callees: Arc::default() });
                continue;
            }
            let inside = self.directly(a, set)?;
            let callees = self.callees(a);
            need.extend(callees.iter().filter(|c| !parts.contains_key(c) && !is_settled(c, &settled)));
            parts.insert(a, Part { open, inside, callees });
        }
        let known = |a: &Actor| settled.as_ref().and_then(|s| s.get(a));
        // Most actors break nothing, and then nobody above them does because of them.
        let mut bad: BTreeSet<Actor> = parts.iter().filter(|(_, p)| !p.fails().is_empty()).map(|(a, _)| *a).collect();
        bad.extend(settled.iter().flatten().filter(|(_, fails)| !fails.is_empty()).map(|(a, _)| *a));
        loop {
            let mut grown = false;
            for a in parts.keys().copied().collect::<Vec<_>>() {
                if bad.is_empty() {
                    break;
                }
                let below: Fails = parts[&a]
                    .callees
                    .iter()
                    .filter(|c| **c != a && bad.contains(c))
                    .flat_map(|c| parts.get(c).map(Part::fails).or_else(|| known(c)).expect("looked at").clone())
                    .collect();
                let own = parts.get_mut(&a).expect("just listed");
                for (i, why) in below {
                    grown |= own.inside.insert(i, why).is_none();
                }
                if !own.fails().is_empty() {
                    bad.insert(a);
                }
            }
            if !grown {
                break;
            }
        }
        let found = parts.iter().map(|(a, p)| (*a, p.fails().clone()));
        let Some(mut settled) = settled.take() else { return Ok(found.collect()) };
        settled.extend(found);
        let out = asked.iter().filter_map(|a| Some((*a, settled.get(a)?.clone()))).collect();
        if let Some(r) = &mut self.round {
            r.safety = settled;
        }
        Ok(out)
    }

    pub(crate) fn callees(&self, a: Actor) -> Arc<Vec<Actor>> {
        let find = || self.auth.calls(a).iter().filter_map(|c| target_actor(c.callee)).collect();
        remember(&self.facts.callees, a, find)
    }

    // ---- Clauses about invocations ----

    /// Prove a clause for every successful exit of a method.
    pub fn method_goal(
        &mut self,
        id: MethodId,
        goal: &Clause<Expr>,
    ) -> Result<Result<(Proof, Entries), Failure>, Trouble> {
        self.whom = Whom::Old;
        self.active = BTreeSet::new();
        let established = self.givens.clone();
        // At an instant inside a step a binding may have no match. A success needs its promises to be
        // true, so an undefined promise is not kept. The goal has to hold whatever stands for it.
        let exact: HashMap<GivenId, Binding> = established.keys().map(|g| (*g, Binding::Exact)).collect();
        let mut why = None;
        for entries in [Entries::Any, Entries::Reached, Entries::Committed] {
            let above = self.above(id);
            let full = above.is_empty();
            // Without callers, nobody outside included, it never runs.
            if full && entries == Entries::Reached {
                continue;
            }
            self.givens = if entries == Entries::Committed { established.clone() } else { exact.clone() };
            let failed = self.invocation(id, goal, entries, &above)?;
            if let Some(f) = failed {
                self.givens = established.clone();
                why = Some(f);
                continue;
            }
            let p = self.needed(None, &goal.body, |s| {
                let above = s.above(id);
                Ok((entries != Entries::Committed || !full || above.is_empty())
                    && s.invocation(id, goal, entries, &above)?.is_none())
            })?;
            self.givens = established;
            let Some(p) = p else { return Ok(Err(Failure::unrepeated())) };
            let entries = if full && entries == Entries::Committed { Entries::Reached } else { entries };
            return Ok(Ok((p, entries)));
        }
        Ok(Err(why.expect("some attempt failed")))
    }

    /// Whether the guards of a method hold for every input at every entry that a history has.
    pub fn always_refuses(&mut self, id: MethodId) -> Result<bool, Trouble> {
        let _phase = profile::span("always refuses");
        self.refuses(id, CALL_DEPTH)
    }

    fn refuses(&mut self, id: MethodId, depth: usize) -> Result<bool, Trouble> {
        // Whoever has to pass on a refusal that always comes refuses too. But a call that is or may
        // be forbidden cannot be made, and then its refusal is no way out.
        let forbidden = self
            .auth
            .findings()
            .iter()
            .any(|f| f.method() == id && matches!(f, authority::Finding::ForbiddenRequiredAction { .. }));
        let follow = depth > 0 && !forbidden;
        for c in self
            .m
            .method(id)
            .contract
            .calls
            .iter()
            .filter(|c| follow && c.body.fallible && !self.prover.off.contains(&c.id))
            .collect::<Vec<_>>()
        {
            let mut all = true;
            for call in [Some(&c.body.primary), c.body.backup.as_ref()].into_iter().flatten() {
                let targets = self.auth.dispatch(call);
                all &= !targets.is_empty();
                for t in targets {
                    all = all && self.refuses(t, depth - 1)?;
                }
            }
            if all {
                return Ok(true);
            }
        }
        self.active.clear();
        // It may meet worlds that are never committed.
        let above = self.above(id);
        self.used.clear();
        self.cache.clear();
        self.reached(&above)?;
        self.prover.session.push()?;
        let e = self.entry(Entries::Reached)?;
        let mut out = false;
        if let Some(agent) = self.agent(Actor::Method(id), e, Some(e))? {
            let off = self.prover.off.clone();
            let s = summary(
                &Translator::new(&self.prover.enc),
                self.m.method(id),
                &agent,
                None,
                &Answers::new(),
                e,
                e,
                &self.givens,
                &|id| off.contains(id),
            );
            let some = Term::or(s.guards.into_iter().map(|g| g.term));
            out = !some.is_false() && matches!(self.prover.entails(&[], &some, &|_| false)?, Attempt::Proved(_));
        }
        self.prover.session.pop()?;
        self.active.clear();
        Ok(out)
    }

    /// Whether no invocation of the method can succeed, from any entry that a history has: its guards refuse
    /// every input, or nothing meets all that it promises.
    pub fn has_no_success(&mut self, id: MethodId) -> Result<bool, Trouble> {
        if self.always_refuses(id)? {
            return Ok(true);
        }
        self.active.clear();
        let above = self.above(id);
        self.used.clear();
        self.cache.clear();
        self.reached(&above)?;
        self.prover.session.push()?;
        let (from, entry) = self.instant()?;
        let mut out = false;
        if let Some(run) = self.run_whole(Actor::Method(id), entry)? {
            // Whoever is only invoked from outside ends in a committed world, or another part of the same
            // operation follows. Inside of it nothing more is known.
            self.inside(from, run.exit)?;
            out = matches!(self.prover.entails(&[], &Term::fals(), &|_| false)?, Attempt::Proved(_));
        }
        self.prover.session.pop()?;
        self.active.clear();
        Ok(out)
    }

    /// Actors that may invoke the method inside a step, directly or not.
    fn above(&self, id: MethodId) -> BTreeSet<Actor> {
        let x = self.m.method(id);
        // The method runs nowhere above its own entry (D61). An undeclared override would be another
        // method under the same entry.
        let open = |x: &Method| matches!((x.receiver, x.ty), (Receiver::Instance(_), Some(t)) if self.auth.has_unknown_descendants(t));
        let alone = !x.is_abstract && !open(x);
        let same = |a: &Actor| {
            let y = if let Actor::Method(y) = a { self.m.method(*y) } else { return false };
            y.declaration == x.declaration && !open(y)
        };
        self.callers_among(Actor::Method(id), self.auth.actors().into_iter().filter(|a| !(alone && same(a))).collect())
    }

    pub(crate) fn callers(&self, of: Actor) -> BTreeSet<Actor> {
        self.callers_among(of, self.auth.actors())
    }

    /// Whether somebody outside, or an action that nobody declared, may invoke it, directly or through
    /// others. If not, it has no input at all.
    pub(crate) fn is_enterable(&self, id: MethodId) -> bool {
        self.callers(Actor::Method(id)).iter().any(|a| !matches!(a, Actor::Method(_)))
    }

    fn callers_among(&self, of: Actor, all: Vec<Actor>) -> BTreeSet<Actor> {
        let mut out = BTreeSet::new();
        loop {
            let more: Vec<Actor> = all
                .iter()
                .copied()
                .filter(|a| !out.contains(a))
                .filter(|a| self.callees(*a).iter().any(|c| *c == of || out.contains(c)))
                .collect();
            if more.is_empty() {
                return out;
            }
            out.extend(more);
        }
    }

    /// Activate the goals that hold at every instant at which one of these callers may enter
    /// somebody.
    pub(crate) fn reached(&mut self, above: &BTreeSet<Actor>) -> Result<(), Trouble> {
        let mut set: Vec<usize> = (0..self.goals.len()).filter(|i| !self.two_state(*i)).collect();
        // Bindings may have been read otherwise before.
        self.cache.clear();
        loop {
            self.used.clear();
            self.active = set.iter().copied().collect();
            let fails: Fails =
                self.safety(above.iter().copied().collect(), &set, above)?.into_values().flatten().collect();
            if fails.is_empty() {
                return Ok(());
            }
            set.retain(|i| !fails.contains_key(i));
        }
    }

    /// An instant at which somebody may be entered, and forget what earlier attempts used.
    pub(crate) fn entry(&mut self, entries: Entries) -> Result<World, Trouble> {
        Ok(match entries {
            Entries::Any => {
                let name = self.name("entry");
                let u = self.prover.world(&name, None)?;
                self.ground(u)?;
                self.stable(u)?;
                u
            }
            Entries::Reached => self.instant()?.1,
            Entries::Committed => self.commit_world()?,
        })
    }

    pub(crate) fn forget(&mut self) {
        self.used.clear();
        self.cache.clear();
        self.active.clear();
        self.whom = Whom::Old;
    }

    fn invocation(
        &mut self,
        id: MethodId,
        goal: &Clause<Expr>,
        entries: Entries,
        above: &BTreeSet<Actor>,
    ) -> Result<Option<Failure>, Trouble> {
        self.used.clear();
        self.cache.clear();
        self.active.clear();
        if entries == Entries::Reached {
            self.reached(above)?;
        }
        let a = Actor::Method(id);
        self.prover.session.push()?;
        let mut goal_term = None;
        let entry = self.entry(entries)?;
        if let Some(run) = self.run_whole(a, entry)? {
            if entries == Entries::Committed {
                self.committed(run.exit, Some(entry))?;
                self.invariants(run.exit, false)?;
            }
            let x = self.m.method(id);
            let givens = if entries == Entries::Committed { &self.givens } else { &self.inside_givens };
            let mut env = Env::new(run.exit, Past::Step(entry), givens);
            bind(Some(x), &run.agent, &mut env);
            if let (Some(v), Some(r)) = (x.result, run.result.clone()) {
                env.vars.insert(v, r);
            }
            env.vars.extend(run.answers.clone());
            if bindings_in(self.m, &goal.body).iter().all(|v| run.answers.contains_key(v)) {
                let asked = RefCell::new(vec![]);
                let own = Around::at_return("", run.exit, &asked, run.agent.object.clone());
                let env = Env { occurrences: &own, ..env };
                goal_term = Translator::new(&self.prover.enc).formula(&goal.body, &env).ok();
                let asked = asked.into_inner();
                if let (Some(goal), false) = (&goal_term, asked.is_empty()) {
                    let action = format!("a successful {}", x.path);
                    let below = self.beneath(a);
                    let failed = self.whoever_delivers(a, &below, entry, &run, asked, goal, &action)?;
                    self.prover.session.pop()?;
                    return Ok(failed);
                }
            }
        }
        let fail = |unknown| Some(Failure { action: format!("a successful {}", self.m.method(id).path), unknown });
        let out = match goal_term {
            None => fail(Some("it cannot be expressed".into())),
            Some(t) => {
                let assumed = self.assumed();
                match self.prover.entails(&[], &t, &|id| assumed.contains(id))? {
                    Attempt::Proved(p) => {
                        self.used.entry(usize::MAX).or_default().push(p);
                        None
                    }
                    Attempt::Refuted => fail(None),
                    Attempt::Unknown(why) => fail(Some(why)),
                }
            }
        };
        self.prover.session.pop()?;
        Ok(out)
    }

    /// Ids of annotated assumptions, which proofs avoid if they can.
    pub(crate) fn assumed(&self) -> BTreeSet<&'m str> {
        let clauses = self
            .m
            .methods
            .iter()
            .flat_map(|x| &x.contract.ensures)
            .filter(|c| c.assumption.is_some())
            .map(|c| c.id.as_str());
        self.m.claims.iter().filter(|c| c.assumption.is_some()).map(|c| c.id.as_str()).chain(clauses).collect()
    }

    /// Actors whose invocation or action can be a step.
    pub(crate) fn outer_actors(&self) -> Vec<Actor> {
        self.facts.outer.clone()
    }

    /// A goal about pairs of worlds, over every step. One-world goals that hold are lemmas by now.
    fn over_steps(&mut self, i: usize) -> Result<Kept, Trouble> {
        let _phase = profile::span("goals about pairs");
        self.used.clear();
        let a = Actor::External;
        if let Some(why) = self.keeps_pair(a, i)? {
            return Ok(Err(why));
        }
        if let Some(why) = self.refused(i)? {
            return Ok(Err(why));
        }
        let (base, formula) = (self.goals[i].base.clone(), &self.goals[i].claim.formula);
        let found = self.needed(base, formula, |s| Ok(s.keeps_pair(a, i)?.is_none() && s.refused(i)?.is_none()))?;
        Ok(found.ok_or_else(Failure::unrepeated))
    }

    /// Every step by `a` meets the goal about its two ends: by all that it may change, or because the goal
    /// holds of the entry with itself, and everything that happens in the step keeps it.
    fn keeps_pair(&mut self, a: Actor, i: usize) -> Result<Option<Failure>, Trouble> {
        let used = self.used.clone();
        if self.whole(a, &[i], true)?.is_empty() {
            return Ok(None);
        }
        let mut why = None;
        for whom in [Whom::Pairs, Whom::OldPairs] {
            // An attempt that fails is no part of the proof.
            self.used = used.clone();
            match self.keeps_pair_inside(a, i, &BTreeSet::new(), whom)? {
                None => return Ok(None),
                failed => why = why.or(failed),
            }
        }
        self.used = used;
        Ok(why)
    }

    /// Nothing that happens in an invocation of `id` breaks goal `i`, about the entry and any later
    /// instant. This does not rely on what `id` itself promises.
    pub fn is_steady(&mut self, id: MethodId, i: usize) -> Result<bool, Trouble> {
        self.forget();
        let a = Actor::Method(id);
        Ok(self.keeps_pair_inside(a, i, &BTreeSet::from([a]), Whom::Pairs)?.is_none())
    }

    /// Proved goals about one world are tried as invariants beside it, for objects that are old.
    fn keeps_pair_inside(
        &mut self,
        a: Actor,
        i: usize,
        direct: &BTreeSet<Actor>,
        whom: Whom,
    ) -> Result<Option<Failure>, Trouble> {
        let lemma = |k: &usize| self.goals[*k].lemma.is_some() && !self.two_state(*k);
        let mut set: BTreeSet<usize> = (0..self.goals.len()).filter(lemma).chain([i]).collect();
        self.whom = whom;
        let out = loop {
            self.active = set.clone();
            let key = format!("nothing yet whom={whom:?}");
            let mut fails = self.oblige(&key, "the entry of a step", a, &[i], None, &mut |s| {
                let name = s.name("commit");
                let e = s.prover.world(&name, None)?;
                s.ground(e)?;
                s.committed(e, None)?;
                s.invariants(e, false)?;
                Ok(Some(Scene { e, v: e, outer: false }))
            })?;
            if fails.is_empty() {
                let goals: Vec<usize> = set.iter().copied().collect();
                fails = self.safety(vec![a], &goals, direct)?.remove(&a).unwrap_or_default();
            }
            if fails.is_empty() && whom == Whom::OldPairs {
                fails = self.commit(&[i])?;
            }
            if fails.is_empty() || fails.contains_key(&i) {
                break fails.remove(&i);
            }
            set.retain(|k| !fails.contains_key(k));
        };
        self.whom = Whom::Old;
        self.active.clear();
        if out.is_none() {
            // Of the lemmas only those count that something needs.
            let group = self.rests_on(i);
            self.used.retain(|k, _| *k == usize::MAX || group.contains(k));
        }
        Ok(out)
    }

    /// The goal and those that its proof uses as invariants, directly or through others.
    fn rests_on(&self, i: usize) -> BTreeSet<usize> {
        let mut group = BTreeSet::from([i]);
        loop {
            let next: BTreeSet<usize> = group
                .iter()
                .flat_map(|g| self.used.get(g).into_iter().flatten())
                .flat_map(|p| p.premises())
                .filter_map(|p| self.invariant(p))
                .collect();
            if next.is_subset(&group) {
                return group;
            }
            group.extend(next);
        }
    }

    // ---- Support ----

    /// What the proof for goal `i` rests on, which is one of these.
    fn support(&mut self, i: usize, proofs: &BTreeMap<usize, Vec<Proof>>) -> Result<Option<Proof>, Trouble> {
        let _phase = profile::span("support");
        // Goals used, directly or through others. They keep themselves.
        self.used.clone_from(proofs);
        let group: Vec<usize> = self.rests_on(i).into_iter().collect();
        let (base, formula) = (self.goals[i].base.clone(), &self.goals[i].claim.formula);
        self.slice = self.slice(&group);
        self.known.clear();
        self.never.clear();
        let out = self.needed(base, formula, |s| Ok(s.breaks(&group)?.is_empty()));
        self.slice = None;
        self.known.clear();
        self.never.clear();
        self.reauthorize();
        out
    }

    fn invariant(&self, premise: &str) -> Option<usize> {
        self.places.get(premise.strip_prefix("inv:")?).copied()
    }

    /// Withdraw policies, seals and frames as long as `holds` still succeeds; the rest is needed.
    /// If that takes too much work, all that are left are listed, which is more than needed.
    ///
    /// Most of them have nothing to do with the goal, so they are withdrawn together, and in halves
    /// where that fails. The result is that of going through them one by one, because a proof that
    /// does without some of them also does without fewer.
    ///
    /// The proof is made once more at the end, from nothing that was found before, and only that one counts. A
    /// solver that runs out of time may fail then although it did not before. All bounds are listed in that case
    /// if it succeeds with them, and otherwise there is no proof.
    pub(crate) fn needed(
        &mut self,
        base: Option<Proof>,
        formula: &Expr,
        mut holds: impl FnMut(&mut Self) -> Result<bool, Trouble>,
    ) -> Result<Option<Proof>, Trouble> {
        let (options, off) = (self.options.clone(), self.prover.off.clone());
        let mut needed = vec![];
        let (began, limit) = (self.work, self.work + SUPPORT_WORK);
        // What limits other parts of the model comes first, because hardly any of it is needed.
        let mut parts = BTreeSet::new();
        let mut reads = (BTreeSet::new(), BTreeSet::new());
        dependencies(self.m, formula, &mut reads.0, &mut reads.1);
        parts.extend(self.parts.find(&reads));
        let all: Vec<String> = bounding(self.m).into_iter().filter(|id| !off.contains(id)).collect();
        let (near, far): (Vec<String>, Vec<String>) =
            all.into_iter().partition(|id| self.limits(id).is_none_or(|p| !p.is_disjoint(&parts)));
        profile::add("support: bounds near the goal", near.len());
        profile::add("support: other bounds", far.len());
        let _phase = profile::span("withdrawal");
        let mut open: Vec<&[String]> = vec![&near, &far];
        let skipped = profile::without("support");
        if skipped {
            needed = open.drain(..).flatten().cloned().collect();
        }
        while let Some(part) = open.pop() {
            if part.is_empty() {
                continue;
            }
            let before = (self.options.clone(), self.prover.off.clone());
            self.options.without.extend(part.iter().cloned());
            self.prover.off.extend(part.iter().cloned());
            self.reauthorize();
            let late = self.work >= limit;
            self.work += 1;
            let holds = {
                let _phase = profile::span("trial");
                !late && holds(self)?
            };
            if late {
                profile::add("support: bounds left untried", part.len());
            } else {
                profile::add(if holds { "support: trials that hold" } else { "support: trials that fail" }, part.len());
            }
            if holds {
                continue;
            }
            (self.options, self.prover.off) = before;
            if late || part.len() == 1 {
                needed.extend(part.iter().cloned());
            } else {
                let (first, second) = part.split_at(part.len() / 2);
                open.extend([second, first]);
            }
        }
        profile::add("support: work for one proof", self.work - began);
        self.reauthorize();
        let before = std::mem::take(&mut self.cache);
        let mut fine = {
            let _phase = profile::span("proof without them");
            holds(self)?
        };
        if !fine {
            (self.options, self.prover.off) = (options.clone(), off.clone());
            self.reauthorize();
            needed = bounding(self.m).into_iter().filter(|id| !off.contains(id)).collect();
            self.cache.clear();
            fine = holds(self)?;
        }
        let mut used: Vec<Proof> = self.used.values().flatten().cloned().collect();
        used.extend(base);
        (self.options, self.prover.off) = (options, off);
        self.reauthorize();
        self.cache = before;
        let lemma = |p: &str| self.goals[*self.places.get(p.strip_prefix("lem:")?)?].lemma.clone();
        let rests = |p: &str| -> Vec<String> {
            if let Some(k) = self.invariant(p) {
                debug_assert!(
                    self.goals[k].lemma.is_some() || self.active.contains(&k) || self.used.contains_key(&k),
                    "what the proof of {p} rests on is among what was used"
                );
                let base = || self.goals[k].base.iter().flat_map(|b| b.premises().to_vec()).collect();
                return self.goals[k].lemma.clone().unwrap_or_else(base);
            }
            lemma(p).unwrap_or_else(|| vec![p.to_string()])
        };
        let Some(proof) = Proof::joint(used).filter(|_| fine) else { return Ok(None) };
        let mut proof = proof.resting_on(&rests);
        proof = proof.and_on(needed);
        proof = proof.and_on(
            crate::judge::givens_of(self.m, formula).into_iter().map(|g| format!("{}#given", self.m.given(g).path)),
        );
        Ok(Some(proof))
    }

    /// The permissions without which something that `holds` does not. Unlike what limits actors, they
    /// let them do more.
    pub(crate) fn granted(
        &mut self,
        mut holds: impl FnMut(&mut Self) -> Result<bool, Trouble>,
    ) -> Result<Vec<String>, Trouble> {
        let in_methods = self.m.methods.iter().flat_map(|x| &x.contract.policies);
        let permits = self.m.policies.iter().chain(in_methods).filter(|p| p.kind == PolicyKind::Permits);
        let ids: BTreeSet<String> = permits.map(|p| p.id.clone()).filter(|id| !self.prover.off.contains(id)).collect();
        let (options, off) = (self.options.clone(), self.prover.off.clone());
        let mut out = vec![];
        for id in ids {
            self.options.without.insert(id.clone());
            self.prover.off.insert(id.clone());
            self.reauthorize();
            self.cache.clear();
            if !holds(self)? {
                out.push(id);
            }
            (self.options, self.prover.off) = (options.clone(), off.clone());
        }
        self.reauthorize();
        self.cache.clear();
        Ok(out)
    }

    /// The parts to which a frame, bound or seal belongs, if that is known.
    fn limits(&self, id: &str) -> Option<BTreeSet<usize>> {
        let ty = |t: TypeId| Some(self.parts.find(&(BTreeSet::new(), BTreeSet::from([t]))));
        if let Some(s) = self.m.seals.iter().find(|s| s.id == id) {
            return match &s.kind {
                SealKind::Descendants { family, .. } | SealKind::Final { family } | SealKind::Bound { family, .. } => {
                    ty(*family)
                }
                SealKind::Methods { owner, .. } => crate::acts::unknown_receiver(self.m, *owner).and_then(ty),
            };
        }
        let c = |x: &&Method| {
            let k = &x.contract;
            let restricts = k.restrictions.iter().any(|c| c.id == id);
            restricts || k.frames.iter().any(|c| c.id == id) || k.bounds.iter().any(|c| c.id == id)
        };
        self.m.methods.iter().find(c).map(|x| self.parts_of(Actor::Method(x.id)))
    }

    // ---- Obligations ----

    /// Prove goals in a scene that `build` sets up. Goals that fail are returned with `action`.
    fn oblige(
        &mut self,
        key: &str,
        action: &str,
        by: Actor,
        goals: &[usize],
        change: Option<&Effectives>,
        build: &mut dyn FnMut(&mut Self) -> Result<Option<Scene>, Trouble>,
    ) -> Result<Fails, Trouble> {
        let mut fails = Fails::new();
        let mut open: BTreeMap<BTreeSet<usize>, (String, Vec<usize>)> = BTreeMap::new();
        let affected = change.map(|c| self.affected(goals, c));
        for i in affected.as_deref().unwrap_or(goals) {
            profile::add("goal and action: considered", 1);
            let mut focus = self.own_parts[*i].clone();
            focus.extend(self.parts_of(by));
            // Who may be new inside a step is part of the obligation, as far as it is about them. See
            // [`Induction::instant`].
            let near = self.parts.families(&focus);
            let growing: Vec<&str> =
                self.facts.growing.intersection(&near).map(|t| self.m.ty(*t).path.as_str()).collect();
            let some = if self.facts.growing.is_empty() { "nobody" } else { "somebody" };
            let key = format!("{key} growing={some}:{}", growing.join(","));
            match self.cache.get(&(key.clone(), *i)) {
                Some(Found::Proved(p)) if p.premises().iter().all(|p| self.in_force(p)) => {
                    profile::add("goal and action: known", 1);
                    self.used.entry(*i).or_default().push(p.clone())
                }
                Some(Found::Failed(f)) if self.active.is_subset(&f.active) && f.off.is_subset(&self.prover.off) => {
                    drop(fails.insert(*i, Failure { action: action.into(), unknown: f.unknown.clone() }))
                }
                _ => open.entry(focus).or_insert_with(|| (key, vec![])).1.push(*i),
            }
        }
        for (parts, (key, goals)) in open {
            self.prover.enc.near = Some(self.parts.families(&parts));
            self.focus = Some(parts);
            let done = self.oblige_all(&key, action, &goals, build, &mut fails);
            self.focus = None;
            self.prover.enc.near = None;
            done?;
        }
        Ok(fails)
    }

    /// The same for goals about one part of the model.
    fn oblige_all(
        &mut self,
        key: &str,
        action: &str,
        goals: &[usize],
        build: &mut dyn FnMut(&mut Self) -> Result<Option<Scene>, Trouble>,
        fails: &mut Fails,
    ) -> Result<(), Trouble> {
        self.prover.session.push()?;
        let scene = build(self)?;
        let failed = |s: &Self, unknown| {
            Found::Failed(Failed { unknown, active: s.active.clone(), off: s.withdrawn_premises() })
        };
        for i in goals.iter().copied() {
            let goal = scene.and_then(|s| self.goal(i, s));
            let found = match goal {
                None => failed(self, Some("it cannot be expressed".into())),
                Some(goal) => {
                    let assumed = self.assumed();
                    self.work += 1;
                    profile::add(
                        if self.options.without.is_empty() {
                            "proof attempts"
                        } else {
                            "proof attempts, some bounds withdrawn"
                        },
                        1,
                    );
                    match self.prover.entails(&[], &goal, &|id| assumed.contains(id))? {
                        Attempt::Proved(p) => Found::Proved(p),
                        Attempt::Refuted => failed(self, None),
                        Attempt::Unknown(why) => {
                            self.work += UNANSWERED;
                            failed(self, Some(why))
                        }
                    }
                }
            };
            match &found {
                Found::Proved(p) => self.used.entry(i).or_default().push(p.clone()),
                Found::Failed(f) => {
                    drop(fails.insert(i, Failure { action: action.into(), unknown: f.unknown.clone() }))
                }
            }
            self.cache.insert((key.to_string(), i), found);
        }
        self.prover.session.pop()
    }

    /// Most limits only shape an obligation, and then its text tells them. Seals of families and `only while` are
    /// also premises of their own, and the text does not say whether they are there.
    fn withdrawn_premises(&self) -> BTreeSet<String> {
        let restrictions = self.m.methods.iter().flat_map(|x| &x.contract.restrictions).map(|c| &c.id);
        let of_actions = |s: &&Seal| matches!(s.kind, SealKind::Methods { .. });
        let all = self.m.seals.iter().filter(|s| !of_actions(s)).map(|s| &s.id).chain(restrictions);
        all.filter(|id| self.prover.off.contains(*id)).cloned().collect()
    }

    fn in_force(&self, premise: &str) -> bool {
        match self.invariant(premise) {
            Some(i) => self.active.contains(&i),
            None => !self.prover.off.contains(premise),
        }
    }

    /// The goals that a change may matter to: those of whose footprint it changes something.
    fn affected(&self, goals: &[usize], c: &Effectives) -> Vec<usize> {
        let family = |t: &TypeId| crate::layout::Layout::new(self.m).family(*t);
        let relations = c.relations.iter().filter_map(|r| self.readers.of_relation.get(r));
        let families: BTreeSet<TypeId> = c.born.iter().map(family).collect();
        let families = families.iter().filter_map(|t| self.readers.of_family.get(t));
        let mut some: BTreeSet<usize> = relations.chain(families).flatten().copied().collect();
        some.extend(&self.readers.of_everything);
        debug_assert!(goals.is_sorted(), "sets of goals are in order");
        some.retain(|i| goals.binary_search(i).is_ok());
        debug_assert!(
            goals.iter().all(|i| some.contains(i) != self.reads[*i].is_clear_of(self.m, c)),
            "the index agrees with looking at every goal"
        );
        profile::add("goal and actor: considered", goals.len());
        profile::add("goal and actor: unaffected", goals.len() - some.len());
        some.into_iter().collect()
    }

    /// The conclusion for goal `i`.
    fn goal(&self, i: usize, s: Scene) -> Option<Term> {
        let c = self.goals[i].claim;
        let tr = Translator::new(&self.prover.enc);
        if s.outer {
            return tr.claim(c, &Env::new(s.v, Past::Step(s.e), &self.givens)).ok();
        }
        self.settled(c, s.e, s.v)
    }

    /// The goal at the instant `v` for objects that are old: live in `e`.
    fn settled(&self, c: &Claim, e: World, v: World) -> Option<Term> {
        let tr = Translator::new(&self.prover.enc);
        fn formula(tr: &Translator, x: &Expr, e: World, env: &Env, whom: Whom) -> Res<Term> {
            match &x.kind {
                ExprKind::Implies(guard, rest) => {
                    Ok(Term::implies(tr.formula(guard, env)?, formula(tr, rest, e, env, whom)?))
                }
                ExprKind::Quantified(Quantifier::All, v, body) if whom == Whom::Old => {
                    let domain = Domain::Type(tr.enc.layout().m.var(*v).ty.clone());
                    tr.enc.each(Q::Forall, &domain, e, &mut |o| formula(tr, body, e, &env.with_obj(*v, o), whom))
                }
                _ => tr.formula(x, env),
            }
        }
        let pairs = !matches!(c.timing, Timing::World | Timing::Stable);
        if pairs && self.whom == Whom::Pairs {
            return tr.claim(c, &Env::new(v, Past::Step(e), &self.givens)).ok();
        }
        // Beside a goal about pairs, one about one world is asked of objects that are old.
        let whom = match self.whom {
            Whom::OldPairs if pairs => Whom::OldReceivers,
            Whom::Pairs | Whom::OldPairs => Whom::Old,
            whom => whom,
        };
        let past = if pairs { Past::Step(e) } else { Past::None };
        fn go(tr: &Translator, c: &Claim, left: &[VarId], e: World, env: &Env, whom: Whom) -> Res<Term> {
            let Some((v, rest)) = left.split_first() else { return formula(tr, &c.formula, e, env, whom) };
            let first = left.len() == c.binders.len();
            let range = if whom == Whom::Old || first && whom == Whom::OldReceivers { e } else { env.world };
            tr.enc.each(Q::Forall, &tr.binder_domain(c, *v), range, &mut |x| {
                go(tr, c, rest, e, &env.with_obj(*v, x), whom)
            })
        }
        go(&tr, c, &c.binders, e, &Env::new(v, past, &self.givens), whom).ok()
    }

    // ---- Premises ----

    fn premise(&mut self, id: &str, t: Option<Term>) -> Result<(), Trouble> {
        match t {
            Some(t) => self.prover.session.assert_for(id, &t),
            None => Ok(()),
        }
    }

    /// Facts about any world: bindings mean the match where there is one.
    pub(crate) fn ground(&mut self, w: World) -> Result<(), Trouble> {
        let givens: Vec<GivenId> = self
            .givens
            .iter()
            .filter(|(_, b)| matches!(b, Binding::Established | Binding::Exact))
            .map(|(g, _)| *g)
            .collect();
        for g in givens {
            let t = Translator::new(&self.prover.enc).binding_definition(g, &Env::new(w, Past::None, &self.givens));
            if let Ok(t) = t {
                self.prover.session.assert(&t)?;
            }
        }
        Ok(())
    }

    /// Constraints that hold at every instant.
    pub(crate) fn stable(&mut self, w: World) -> Result<(), Trouble> {
        for c in self
            .constraints
            .clone()
            .into_iter()
            .filter(|c| c.timing == Timing::Stable && self.is_relevant(c))
            .collect::<Vec<_>>()
        {
            let t = Translator::new(&self.prover.enc).claim(c, &Env::new(w, Past::None, &self.givens)).ok();
            self.premise(&c.id, t)?;
        }
        Ok(())
    }

    /// Constraints on a committed world and, if given, on the step that led to it.
    pub(crate) fn committed(&mut self, w: World, from: Option<World>) -> Result<(), Trouble> {
        self.stable(w)?;
        for c in self.constraints.clone() {
            if !self.is_relevant(c) {
                continue;
            }
            let past = match (c.timing, from) {
                (Timing::World, _) => Past::None,
                (Timing::Arrival | Timing::StartOrArrival | Timing::Step, Some(e)) => Past::Step(e),
                _ => continue,
            };
            let t = Translator::new(&self.prover.enc).claim(c, &Env::new(w, past, &self.givens)).ok();
            self.premise(&c.id, t)?;
        }
        Ok(())
    }

    /// Goals at a committed world. Lemmas hold there whatever happens inside steps.
    pub(crate) fn invariants(&mut self, w: World, candidates: bool) -> Result<(), Trouble> {
        for i in 0..self.goals.len() {
            let c = self.goals[i].claim;
            let id = match &self.goals[i].lemma {
                _ if self.two_state(i) || !self.is_relevant(c) => continue,
                Some(_) => format!("lem:{}", self.names[i]),
                None if candidates && self.active.contains(&i) => format!("inv:{}", self.names[i]),
                None => continue,
            };
            let t = Translator::new(&self.prover.enc).claim(c, &Env::new(w, Past::None, &self.givens)).ok();
            self.premise(&id, t)?;
        }
        Ok(())
    }

    /// The hypothesis `J` at the instant `u`.
    pub(crate) fn inside(&mut self, e: World, u: World) -> Result<(), Trouble> {
        for i in self.active.clone() {
            let c = self.goals[i].claim;
            if !self.is_relevant(c) {
                continue;
            }
            let t = self.settled(c, e, u);
            let id = format!("inv:{}", self.names[i]);
            self.premise(&id, t)?;
        }
        Ok(())
    }

    /// The entry of a step and an arbitrary instant inside it where `J` holds. They are the same
    /// world when nothing can be introduced.
    pub(crate) fn instant(&mut self) -> Result<(World, World), Trouble> {
        let name = self.name("entry");
        let e = self.prover.world(&name, None)?;
        let pairs = self.whom.is_pairs();
        if pairs {
            // The entry of the outer step, not only of this instant.
            self.ground(e)?;
            self.committed(e, None)?;
            self.invariants(e, false)?;
        }
        let u = if pairs || !self.facts.growing.is_empty() {
            let name = self.name("inside");
            let u = self.prover.world(&name, Some(e))?;
            // Whom nobody introduces was there before.
            for f in self.prover.enc.layout().families() {
                let related = self.focus.as_ref().is_none_or(|p| self.parts.families(p).contains(&f));
                if related && !self.facts.growing.contains(&f) {
                    let enc = &self.prover.enc;
                    let same = enc
                        .each(Q::Forall, &Domain::Type(Ty::Named(f)), u, &mut |x| Ok(enc.live(e, &x)))
                        .expect("infallible body");
                    self.prover.session.assert(&same)?;
                }
            }
            u
        } else {
            e
        };
        self.ground(u)?;
        self.stable(u)?;
        self.inside(e, u)?;
        Ok((e, u))
    }

    /// Add a world that differs from `u` as described.
    pub(crate) fn after(&mut self, u: World, change: Change) -> Result<World, Trouble> {
        let name = self.name("after");
        let v = self.prover.enc.changed(&name, u, change);
        for a in self.prover.enc.world_axioms(v) {
            match a.selector {
                None => self.prover.session.assert(&a.term)?,
                Some(id) => self.prover.session.assert_for(&id, &a.term)?,
            }
        }
        self.ground(v)?;
        if self.prover.enc.worlds().population(v) == v {
            self.stable(v)?;
        }
        Ok(v)
    }

    /// Whom `a` and those beneath it may introduce, and when.
    fn introductions(&self, a: Actor) -> BTreeMap<TypeId, Vec<Decision>> {
        let (mut makers, mut open) = (BTreeSet::from([a]), vec![a]);
        while let Some(x) = open.pop() {
            open.extend(self.callees(x).iter().filter(|y| makers.insert(**y)).copied().collect::<Vec<_>>());
        }
        let mut out: BTreeMap<TypeId, Vec<Decision>> = BTreeMap::new();
        for x in makers {
            for d in remember(&self.facts.creates, x, || self.auth.creates(x)).iter() {
                if let PlaceKind::New(t) = d.place.kind {
                    out.entry(t).or_default().push(d.decision.clone());
                }
            }
        }
        out
    }

    /// What rules about newcomers (`creates self` in a state) say of all that `a` and those beneath it
    /// introduced between `u` and `v`. The rules look at the first facts. So this is known only where the
    /// facts that they read cannot have changed since, neither at the newcomer nor elsewhere.
    fn births(&mut self, a: Actor, u: World, v: World, change: &Change) -> Result<(), Trouble> {
        if matches!(change.born, Born::Nobody) || !self.m.policies.iter().any(is_about_newcomers) {
            return Ok(());
        }
        let layout = crate::layout::Layout::new(self.m);
        let by_type = self.introductions(a);
        let settled = |e: &Expr| {
            let (mut relations, mut types) = (BTreeSet::new(), BTreeSet::new());
            dependencies(self.m, e, &mut relations, &mut types);
            types.is_empty() && relations.iter().all(|r| !change.rows.contains_key(r) && !layout.is_left_open(*r))
        };
        let mut terms = vec![];
        for (t, all) in &by_type {
            if all.iter().any(Decision::is_always) {
                continue;
            }
            let classes = born_classes(&self.prover.enc, *t);
            let enc = &self.prover.enc;
            let site =
                Site { givens: &self.givens, now: u, reading: Reading::Possible, any_state: false, grown: Some(v) };
            terms.push(
                enc.each(Q::Forall, &Domain::Type(Ty::Named(layout.family(*t))), v, &mut |x| {
                    let born = [enc.live(v, &x), Term::not(enc.live(u, &x)), enc.in_classes(&x, &classes)];
                    let may = all.iter().map(|d| newcomer(&Translator::new(enc), d, &x, site, &settled));
                    Ok(Term::implies(Term::and(born), Term::or(may.collect::<Vec<_>>())))
                })
                .expect("infallible body"),
            );
        }
        for t in terms {
            self.prover.session.assert(&t)?;
        }
        Ok(())
    }

    /// The actor of an invocation that is running in `w`, with arbitrary receiver and arguments.
    pub(crate) fn agent(&mut self, a: Actor, w: World, entry: Option<World>) -> Result<Option<Agent>, Trouble> {
        let mut out = Agent { entry, ..Agent::default() };
        match a {
            Actor::External => {}
            Actor::Unknown(o) => {
                if let Some(t) = unknown_receiver(self.m, o) {
                    let name = self.name("actor");
                    let present = Term::bool_const(format!("present:{name}"));
                    let x = self.prover.enc.maybe(&name, &Ty::Named(t), present.clone());
                    let classes = self.prover.enc.layout().classes(t);
                    let is = Term::and([self.prover.enc.live(w, &x), self.prover.enc.in_classes(&x, &classes)]);
                    self.prover.session.assert(&Term::implies(present, is))?;
                    out.object = Some(x);
                }
            }
            Actor::Method(id) => {
                let x = self.m.method(id);
                if x.params.iter().any(|p| !is_plain(self.m, &self.m.var(*p).ty)) {
                    return Ok(None);
                }
                if let Some((t, classes)) = receiver_classes(&self.prover.enc, x) {
                    let name = self.name("self");
                    let (o, live) = self.prover.enc.constant(&name, &Ty::Named(t), w);
                    self.prover.session.assert(&live)?;
                    self.prover.session.assert(&self.prover.enc.in_classes(&o, &classes))?;
                    out.object = Some(o);
                }
                for p in &x.params {
                    let name = self.name("arg");
                    let (value, is) = match &self.m.var(*p).ty {
                        Ty::Set(elem) => {
                            let (s, t) = self.prover.enc.set_constant(&name, elem, w);
                            (Val::Set(s), t)
                        }
                        ty => {
                            let (o, t) = self.prover.enc.constant(&name, ty, w);
                            (Val::Obj(o), t)
                        }
                    };
                    self.prover.session.assert(&is)?;
                    out.args.push(value);
                }
            }
        }
        Ok(Some(out))
    }

    /// All that [`Induction::agent`] says about an actor: its receiver and arguments are live. Two
    /// actors with the same text can share a proof. An undeclared method may lack a receiver.
    fn presence(&self, a: Actor) -> String {
        let Actor::Method(id) = a else { return String::new() };
        let x = self.m.method(id);
        let receiver = receiver_classes(&self.prover.enc, x);
        let args: Vec<&Ty> = x.params.iter().map(|p| &self.m.var(*p).ty).collect();
        format!("somebody with {receiver:?} and {args:?}")
    }

    /// What an invocation that entered at `u` may change.
    pub(crate) fn change(
        &self,
        places: &[authority::Place],
        method: Option<&Method>,
        agent: &Agent,
        u: World,
        result: Option<&Val>,
    ) -> Change {
        let site = Site { givens: &self.givens, now: u, reading: Reading::Possible, any_state: false, grown: None };
        let bounds = pinned(&Translator::new(&self.prover.enc), places, method, agent, result, site);
        let born = bounds
            .born
            .iter()
            .flat_map(|(t, x)| born_classes(&self.prover.enc, *t).into_iter().map(move |c| (c, x.clone())))
            .collect::<Vec<_>>();
        // Only a frame that lists nothing rules out every change.
        let still = method.is_some_and(|x| self.auth.frame(x.id).is_some_and(|f| f.is_empty()));
        Change {
            born: if born.is_empty() { Born::Nobody } else { Born::Some(born) },
            rows: bounds.rows,
            unseen: !still,
        }
    }

    /// The exit of an invocation that entered at `u`: anything within its reach and, for a known
    /// method, its contract.
    pub(crate) fn run_whole(&mut self, a: Actor, u: World) -> Result<Option<Whole>, Trouble> {
        let places = self.places(a);
        self.run_within(a, u, &places)
    }

    pub(crate) fn run_within(
        &mut self,
        a: Actor,
        u: World,
        places: &[authority::Place],
    ) -> Result<Option<Whole>, Trouble> {
        // What an outside caller does comes at many instants, and `u` is only the first.
        let since = (a != Actor::External).then_some(u);
        let Some(agent) = self.agent(a, u, since)? else { return Ok(None) };
        let method = match a {
            Actor::Method(id) => Some(self.m.method(id)),
            _ => None,
        };
        let result_ty = method.and_then(|x| x.result).map(|r| self.m.var(r).ty.clone());
        if result_ty.as_ref().is_some_and(|t| !is_plain(self.m, t)) {
            return Ok(None);
        }
        let name = self.name("result");
        let single = match &result_ty {
            Some(ty @ Ty::Named(_)) => Some(Val::Obj(self.prover.enc.pick(&name, ty))),
            _ => None,
        };
        let change = self.change(places, method, &agent, u, single.as_ref());
        let v = self.after(u, change.clone())?;
        self.births(a, u, v, &change)?;
        let result = match (single, &result_ty) {
            (Some(Val::Obj(x)), Some(Ty::Named(t))) => {
                let enc = &self.prover.enc;
                let mut is = enc.live(v, &x);
                if self.m.entity(*t).is_some() {
                    is = Term::and([is, enc.in_classes(&x, &enc.layout().classes(*t))]);
                }
                self.prover.session.assert(&is)?;
                Some(Val::Obj(x))
            }
            (_, Some(Ty::Set(elem))) => {
                let (s, is) = self.prover.enc.set_constant(&name, elem, v);
                self.prover.session.assert(&is)?;
                Some(Val::Set(s))
            }
            _ => None,
        };
        let mut answers = Answers::new();
        let kept = std::mem::take(&mut self.told);
        if let Some(x) = method {
            answers = self.calls(x, &agent, u, v, &change, &Term::tru(), &[], CALL_DEPTH)?;
            let s = self.contract(x, &agent, result.as_ref(), &answers, u, v, &Term::tru(), &[]);
            for g in s.guards.into_iter().chain(s.late.into_iter().map(|l| l.0)) {
                self.assert_all(&g.ids, &Term::not(g.term))?;
            }
            for e in s.ensures {
                self.assert_all(&e.ids, &e.term)?;
            }
        }
        let told = std::mem::replace(&mut self.told, kept);
        Ok(Some(Whole { exit: v, agent, result, answers, told }))
    }

    /// The contract of an invocation from `u` to `v` that succeeds under `when`, called by those with the
    /// receivers `above`. What it says about deliveries is noted.
    #[allow(clippy::too_many_arguments)]
    fn contract(
        &mut self,
        x: &'m Method,
        agent: &Agent,
        result: Option<&Val>,
        answers: &Answers,
        u: World,
        v: World,
        when: &Term,
        above: &[Obj],
    ) -> Summary {
        let off = self.prover.off.clone();
        let around: Vec<Obj> = above.iter().cloned().chain(agent.object.clone()).collect();
        let tag = self.name("told");
        let asked = RefCell::new(vec![]);
        let own = Around::at_return(&tag, v, &asked, agent.object.clone());
        let tr = Translator::new(&self.prover.enc);
        let off = |id: &str| off.contains(id);
        let s = summary_at(&tr, x, agent, result, answers, u, v, &self.givens, &off, &own);
        let mut told = vec![];
        // It delivers what it has to, whenever that happens.
        let mut env = Env::new(u, Past::None, &self.givens);
        bind(Some(x), agent, &mut env);
        env.vars.extend(answers.clone());
        for c in x.contract.emissions.iter().filter(|c| !off(&c.id) && !c.body.args.iter().any(reads_state)) {
            let Ok(row) = c.body.args.iter().map(|e| tr.object(e, &env)).collect::<Res<Vec<_>>>() else { continue };
            told.push(Told {
                when: when.clone(),
                name: None,
                effect: c.body.effect,
                row,
                local: None,
                around: around.clone(),
                whole: above.is_empty() && when.is_true(),
                ids: vec![c.id.clone()],
            });
        }
        for r in asked.into_inner() {
            told.push(Told {
                when: when.clone(),
                name: Some(r.name),
                effect: r.effect,
                row: r.row,
                local: r.local,
                around: around.clone(),
                whole: when.is_true(),
                ids: vec![],
            });
        }
        self.told.extend(told);
        s
    }

    /// The required calls of an invocation from `u` to `v`, which holds `when`. Each is made at an
    /// instant about which only the frame and its condition say anything; what it does and
    /// answers is up to it.
    #[allow(clippy::too_many_arguments)]
    fn calls(
        &mut self,
        x: &'m Method,
        agent: &Agent,
        u: World,
        v: World,
        change: &Change,
        when: &Term,
        above: &[Obj],
        depth: usize,
    ) -> Result<Answers, Trouble> {
        let mut answers = Answers::new();
        if depth == 0 {
            return Ok(answers);
        }
        for i in crate::trace::call_order(x, &self.prover.off, 0) {
            let clause = &x.contract.calls[i];
            let c = &clause.body;
            let ids = [clause.id.clone()];
            let Some(first) =
                self.call(x, agent, &answers, &c.primary, &ids, u, None, v, change, when, above, depth)?
            else {
                continue;
            };
            let (mut met, mut parts) = (first.accepted.clone(), vec![(first.accepted.clone(), first.result)]);
            if let Some(b) = &c.backup {
                let then = Term::and([when.clone(), Term::not(first.accepted)]);
                if let Some(second) =
                    self.call(x, agent, &answers, b, &ids, u, Some(first.at), v, change, &then, above, depth)?
                {
                    met = Term::or([met, second.accepted.clone()]);
                    parts.push((Term::and([then, second.accepted]), second.result));
                } else {
                    met = Term::tru();
                    parts.push((then, None));
                }
            }
            self.assert_all(&ids, &Term::implies(when.clone(), met))?;
            let Some(b) = c.binding else { continue };
            let one = parts.len() == 1;
            if let (true, Some(r)) = (one, parts[0].1.clone()) {
                answers.insert(b, r);
                continue;
            }
            let name = self.name("answer");
            let value = match &self.m.var(b).ty {
                Ty::Set(elem) => Val::Set(self.prover.enc.set_constant(&name, elem, v).0),
                ty => Val::Obj(self.prover.enc.pick(&name, ty)),
            };
            for (on, r) in parts {
                if let Some(r) = r {
                    let same = same_value(&self.prover.enc, &value, &r);
                    self.assert_all(&ids, &Term::implies(Term::and([when.clone(), on]), same))?;
                }
            }
            answers.insert(b, value);
        }
        Ok(answers)
    }

    /// One arm of a required call. `None` if nothing can be said about it.
    #[allow(clippy::too_many_arguments)]
    fn call(
        &mut self,
        x: &'m Method,
        agent: &Agent,
        answers: &Answers,
        c: &Call,
        ids: &[String],
        u: World,
        begins: Option<World>,
        v: World,
        change: &Change,
        when: &Term,
        above: &[Obj],
        depth: usize,
    ) -> Result<Option<Answer>, Trouble> {
        let (m, me) = (self.m, agent);
        // A backup begins where its primary was refused (D58).
        let o = match begins {
            Some(o) => o,
            None => self.after(u, change.clone())?,
        };
        let mut env = Env::new(u, Past::None, &self.givens);
        bind(Some(x), agent, &mut env);
        env.vars.extend(answers.clone());
        let tr = Translator::new(&self.prover.enc);
        let receiver = c.receiver.as_ref().map(|r| tr.object(r, &env)).transpose();
        let args = c.args.iter().map(|e| tr.value(e, &env)).collect::<Res<Vec<Val>>>();
        let holds = c
            .condition
            .as_ref()
            .map_or(Ok(Term::tru()), |e| tr.formula(e, &Env { world: o, past: Past::Step(u), ..env.clone() }))
            .ok();
        let (Ok(receiver), Ok(args)) = (receiver, args) else { return Ok(None) };
        let targets = self.auth.dispatch(c);
        let callees: Vec<(Actor, &Method, Agent)> = targets
            .iter()
            .map(|id| {
                let y = m.method(*id);
                let object = if matches!(y.receiver, Receiver::Instance(_)) { receiver.clone() } else { None };
                (Actor::Method(*id), y, Agent { object, args: args.clone(), entry: Some(o) })
            })
            .collect();
        let result_ty = callees.first().and_then(|(_, y, _)| y.result).map(|r| m.var(r).ty.clone());
        let plain = |v: &VarId| is_plain(m, &m.var(*v).ty);
        if !callees.iter().all(|(_, y, _)| y.params.iter().chain(&y.result).all(plain)) {
            return Ok(None);
        }
        let name = self.name("returned");
        let single = match &result_ty {
            Some(ty @ Ty::Named(_)) => Some(Val::Obj(self.prover.enc.pick(&name, ty))),
            _ => None,
        };

        // Whatever any of them may change, as far as the frames above let it.
        let mut after = Change { born: Born::Nobody, rows: BTreeMap::new(), unseen: change.unseen };
        let mut born = vec![];
        for (a, y, agent) in &callees {
            let site = Site { givens: &self.givens, now: o, reading: Reading::Possible, any_state: false, grown: None };
            let b = pinned(&Translator::new(&self.prover.enc), &self.places(*a), Some(y), agent, single.as_ref(), site);
            for (r, rows) in b.rows.into_iter().filter(|(r, _)| change.rows.contains_key(r)) {
                after.rows.entry(r).or_default().extend(rows);
            }
            if !matches!(change.born, Born::Nobody) {
                born.extend(
                    b.born
                        .iter()
                        .flat_map(|(t, x)| born_classes(&self.prover.enc, *t).into_iter().map(move |c| (c, x.clone()))),
                );
            }
        }
        if !born.is_empty() {
            after.born = Born::Some(born);
        }
        let p = self.after(o, after.clone())?;
        // Nobody disappears before the exit.
        for w in [o, p] {
            if self.prover.enc.worlds().population(w) != self.prover.enc.worlds().population(v) {
                for f in self.prover.enc.layout().families() {
                    let stays = self
                        .prover
                        .enc
                        .each(Q::Forall, &Domain::Type(Ty::Named(f)), w, &mut |x| Ok(self.prover.enc.live(v, &x)))
                        .expect("infallible body");
                    self.prover.session.assert(&Term::implies(when.clone(), stays))?;
                }
            }
        }

        let accepted = Term::bool_const(format!("accepts:{name}"));
        let mut is = vec![];
        let result = match (single, &result_ty) {
            (Some(Val::Obj(x)), Some(Ty::Named(t))) => {
                let enc = &self.prover.enc;
                is.push(enc.live(p, &x));
                if m.entity(*t).is_some() {
                    is.push(enc.in_classes(&x, &enc.layout().classes(*t)));
                }
                Some(Val::Obj(x))
            }
            (_, Some(Ty::Set(elem))) => {
                let (s, t) = self.prover.enc.set_constant(&name, elem, p);
                is.push(t);
                Some(Val::Set(s))
            }
            _ => None,
        };
        let fine = Term::and([when.clone(), accepted.clone()]);
        self.prover.session.assert(&Term::implies(fine.clone(), Term::and(is)))?;
        // It is made, so its condition holds and one of the candidates runs.
        let mut runs = vec![];
        for (_, y, agent) in &callees {
            let enc = &self.prover.enc;
            runs.push(match (receiver_classes(enc, y), &agent.object) {
                (Some((_, classes)), Some(o)) => enc.in_classes(o, &classes),
                (Some(_), None) => Term::fals(),
                _ => Term::tru(),
            });
        }
        let objects =
            receiver.iter().chain(args.iter().filter_map(|a| if let Val::Obj(x) = a { Some(x) } else { None }));
        let there = objects.map(|x| self.prover.enc.live(o, x)).collect::<Vec<_>>();
        let made = Term::and(there.into_iter().chain([Term::or(runs.iter().cloned())]).chain(holds));
        self.assert_all(ids, &Term::implies(when.clone(), made))?;
        for ((a, y, agent), runs) in callees.iter().zip(runs) {
            let may = {
                let site =
                    Site { givens: &self.givens, now: o, reading: Reading::Possible, any_state: false, grown: None };
                let values: Vec<Val> =
                    agent.object.iter().cloned().map(Val::Obj).chain(agent.args.iter().cloned()).collect();
                let target = crate::replay::target_of(*a).expect("an action");
                allowed(
                    &Translator::new(&self.prover.enc),
                    &self.auth.possible(Actor::Method(x.id), Verb::Invokes, target),
                    me,
                    &values,
                    site,
                )
            };
            self.assert_all(ids, &Term::implies(Term::and([when.clone(), runs.clone()]), may))?;
            let in_time = {
                let site =
                    Site { givens: &self.givens, now: o, reading: Reading::Possible, any_state: false, grown: None };
                let tr = Translator::new(&self.prover.enc);
                let target = crate::replay::target_of(*a).expect("an action");
                in_time(&tr, &self.auth, x.id, me, Actor::Method(x.id), Verb::Invokes, target, &values(agent), site)
            };
            for (id, t) in in_time {
                let ids: Vec<String> = ids.iter().cloned().chain([id]).collect();
                self.assert_all(&ids, &Term::implies(Term::and([when.clone(), runs.clone()]), t))?;
            }
            let fine = Term::and([fine.clone(), runs.clone()]);
            let above: Vec<Obj> = above.iter().cloned().chain(me.object.clone()).collect();
            let below = self.calls(y, agent, o, p, &after, &fine, &above, depth - 1)?;
            let s = self.contract(y, agent, result.as_ref(), &below, o, p, &fine, &above);
            // It may refuse for no reason at all, but not where it owes a success (D82).
            for g in &s.accepts {
                let owed = Term::and([when.clone(), runs.clone(), g.term.clone()]);
                self.assert_all(&g.ids, &Term::implies(owed, accepted.clone()))?;
            }
            for g in s.guards.into_iter().chain(s.late.into_iter().map(|l| l.0)) {
                self.assert_all(&g.ids, &Term::implies(fine.clone(), Term::not(g.term)))?;
            }
            for e in s.ensures {
                self.assert_all(&e.ids, &Term::implies(fine.clone(), e.term))?;
            }
        }
        Ok(Some(Answer { at: o, accepted, result }))
    }

    pub(crate) fn assert_all(&mut self, ids: &[String], t: &Term) -> Result<(), Trouble> {
        let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
        self.prover.session.assert_for_all(&ids, t)
    }

    /// Everything that may change in a whole invocation, or in a whole operation of the outside caller.
    pub(crate) fn places(&self, a: Actor) -> Arc<Vec<authority::Place>> {
        let find = || tree_reach(&self.auth, a);
        remember(&self.facts.places, a, find)
    }

    fn places_text(&self, places: &[authority::Place]) -> String {
        places.iter().map(|p| p.text(self.m)).collect::<Vec<_>>().join(", ")
    }

    /// What the policies say of a whole invocation, besides what it may change, and has no premise of its own:
    /// whether it may change what the model does not mention, rules about newcomers and permissions for required
    /// calls. See [`Induction::change`], [`Induction::births`] and [`Induction::call`].
    fn terms_of(&self, a: Actor, places: &[authority::Place]) -> String {
        let method = if let Actor::Method(id) = a { Some(self.m.method(id)) } else { None };
        let mut out = String::new();
        if method.is_some_and(|x| self.auth.frame(x.id).is_some_and(|f| f.is_empty())) {
            out += " still";
        }
        let born = places.iter().any(|p| matches!(p.kind, PlaceKind::New(_)));
        if born && self.m.policies.iter().any(is_about_newcomers) {
            for (t, all) in self.introductions(a) {
                let rules = all.iter().map(|d| d.text(self.m)).collect::<Vec<_>>().join(" or ");
                out += &format!(" new {} if {rules}", self.m.ty(t).path);
            }
        }
        if let Some(x) = method {
            self.calls_text(x, CALL_DEPTH, &mut out);
        }
        out
    }

    /// Everything that [`Induction::call`] asks the policies about the required calls of `x`.
    fn calls_text(&self, x: &Method, depth: usize, out: &mut String) {
        if depth == 0 {
            return;
        }
        for c in &x.contract.calls {
            for call in [Some(&c.body.primary), c.body.backup.as_ref()].into_iter().flatten() {
                for id in self.auth.dispatch(call) {
                    let (by, a) = (Actor::Method(x.id), Actor::Method(id));
                    let may = self.auth.possible(by, Verb::Invokes, Target::Method(id)).text(self.m);
                    let (path, places) = (self.auth.actor_path(a), self.places_text(&self.places(a)));
                    *out += &format!(" [{} calls {path}: {places} if {may}", c.id);
                    for (c, d) in self.auth.restrictions(x.id, by, Verb::Invokes, Target::Method(id)) {
                        *out += &format!(" only {} for {}", c.id, d.text(self.m));
                    }
                    self.calls_text(self.m.method(id), depth - 1, out);
                    out.push(']');
                }
            }
        }
    }

    // ---- Kinds of obligations ----

    /// (i) The contract of a method keeps `J` from any instant.
    fn by_contract(&mut self, id: MethodId, goals: &[usize]) -> Result<Fails, Trouble> {
        self.once(Deed::Contract(id), |s| s.by_contract_anew(id, goals))
    }

    /// The answer of `judge`, or the one from earlier in this round.
    fn once(&mut self, deed: Deed, judge: impl FnOnce(&mut Self) -> Result<Fails, Trouble>) -> Result<Fails, Trouble> {
        if let Some(known) = self.round.as_ref().and_then(|r| r.deeds.get(&deed)) {
            return Ok(known.clone());
        }
        let found = judge(self)?;
        if let Some(r) = &mut self.round {
            r.deeds.insert(deed, found.clone());
        }
        Ok(found)
    }

    fn by_contract_anew(&mut self, id: MethodId, goals: &[usize]) -> Result<Fails, Trouble> {
        let _phase = profile::span("by contract");
        let a = Actor::Method(id);
        let places = self.places(a);
        let change = Effectives::of(&places);
        let terms = self.terms_of(a, &places);
        let goals = &self.affected(goals, &change);
        if goals.is_empty() {
            return Ok(Fails::new());
        }
        if self.is_stranger(a, &places) {
            let key = format!("contract of a stranger: {}{terms} whom={:?}", self.places_text(&places), self.whom);
            let path = self.auth.actor_path(a);
            let fails = self.oblige(&key, &path, Actor::External, goals, Some(&change), &mut |s| {
                let (e, u) = s.instant()?;
                Ok(Some(Scene { e, v: s.run_stranger(a, u)?, outer: false }))
            })?;
            return self.unless_never(a, false, fails);
        }
        let (path, text) = (self.auth.actor_path(a), self.places_text(&places));
        let key = format!("contract {path}: {text}{terms} whom={:?}", self.whom);
        self.oblige(&key, &self.auth.actor_path(a), a, goals, Some(&change), &mut |s| {
            let (e, u) = s.instant()?;
            Ok(s.run_whole(a, u)?.map(|r| Scene { e, v: r.exit, outer: false }))
        })
    }

    /// (iii) A whole step keeps the goals, given all constraints at both ends.
    fn whole(&mut self, a: Actor, goals: &[usize], pairs: bool) -> Result<Fails, Trouble> {
        let _phase = profile::span("whole step");
        let places = self.places(a);
        let change = Effectives::of(&places);
        let terms = self.terms_of(a, &places);
        let some = if pairs { goals.to_vec() } else { self.affected(goals, &change) };
        if some.is_empty() {
            return Ok(Fails::new());
        }
        if self.is_stranger(a, &places) {
            let key = format!("step by a stranger: {}{terms}", self.places_text(&places));
            let text = format!("one step by {}", self.auth.actor_path(a));
            let fails = self.oblige(&key, &text, Actor::External, &some, (!pairs).then_some(&change), &mut |s| {
                let e = s.commit_world()?;
                let v = s.run_stranger(a, e)?;
                s.committed(v, Some(e))?;
                s.invariants(v, false)?;
                Ok(Some(Scene { e, v, outer: true }))
            })?;
            return self.unless_never(a, true, fails);
        }
        let (goals, key) = (&some, format!("step {}: {}{terms}", self.auth.actor_path(a), self.places_text(&places)));
        let text = format!("one step by {}", self.auth.actor_path(a));
        self.oblige(&key, &text, a, goals, (!pairs).then_some(&change), &mut |s| {
            let e = s.commit_world()?;
            let Some(Whole { exit: v, .. }) = s.run_whole(a, e)? else { return Ok(None) };
            s.committed(v, Some(e))?;
            // Lemmas hold at every commit, candidates are what is to be shown.
            s.invariants(v, false)?;
            Ok(Some(Scene { e, v, outer: true }))
        })
    }

    /// An arbitrary committed world.
    pub(crate) fn commit_world(&mut self) -> Result<World, Trouble> {
        let name = self.name("commit");
        let e = self.prover.world(&name, None)?;
        self.ground(e)?;
        self.committed(e, None)?;
        self.invariants(e, true)?;
        Ok(e)
    }

    /// The goal about a step that changes nothing.
    fn refused(&mut self, i: usize) -> Result<Option<Failure>, Trouble> {
        let fails = self.oblige("refusal", "a refused invocation", Actor::External, &[i], None, &mut |s| {
            let e = s.commit_world()?;
            s.committed(e, Some(e))?;
            Ok(Some(Scene { e, v: e, outer: true }))
        })?;
        Ok(fails.into_values().next())
    }

    /// (ii) Every direct action of an actor keeps `J`.
    fn directly(&mut self, a: Actor, goals: &[usize]) -> Result<Fails, Trouble> {
        self.once(Deed::Own(a), |s| s.directly_anew(a, goals))
    }

    fn directly_anew(&mut self, a: Actor, goals: &[usize]) -> Result<Fails, Trouble> {
        let _phase = profile::span("own actions");
        let mut out = Fails::new();
        // Nothing that is said of a stranger is about the goals.
        let by = if self.is_stranger(a, &[]) { Actor::External } else { a };
        let frame = match a {
            Actor::Method(id) => self.auth.frame(id),
            _ => None,
        };
        let within = |d: &Direct| frame.as_ref().is_none_or(|f| f.iter().any(|p| p.kind == d.place.kind));
        let limits = frame.as_ref().map(|f| self.places_text(f)).unwrap_or_default();
        let writes = remember(&self.facts.writes, a, || self.auth.changes(a));
        for d in writes.iter().filter(|d| within(d)) {
            let PlaceKind::Relation(r) = d.place.kind else { continue };
            let change = Effectives { relations: BTreeSet::from([r]), born: vec![] };
            if self.affected(goals, &change).is_empty() {
                continue;
            }
            let what = format!("a write to {} by {}", self.m.relation(r).path, self.auth.actor_path(a));
            let key = format!("{what} when {} within {limits} whom={:?}", d.decision.text(self.m), self.whom);
            out.extend(self.write(&key, &what, a, goals, r, d, frame.as_ref())?);
        }
        // Something that the model does not mention.
        if frame.as_ref().is_none_or(|f| !f.is_empty()) {
            let nothing = Effectives { relations: BTreeSet::new(), born: vec![] };
            let key = format!("unseen whom={:?}", self.whom);
            out.extend(self.oblige(
                &key,
                "a change to state on which an undeclared descendant may define an abstract attribute",
                by,
                goals,
                Some(&nothing),
                &mut |s| {
                    let (e, u) = s.instant()?;
                    let v = s.after(u, Change { born: Born::Nobody, rows: BTreeMap::new(), unseen: true })?;
                    Ok(Some(Scene { e, v, outer: false }))
                },
            )?);
        }
        let creates = remember(&self.facts.creates, a, || self.auth.creates(a));
        for d in creates.iter().filter(|d| within(d)) {
            let PlaceKind::New(t) = d.place.kind else { continue };
            let change = Effectives { relations: BTreeSet::new(), born: vec![t] };
            if self.affected(goals, &change).is_empty() {
                continue;
            }
            let what = format!("the introduction of a {} by {}", self.m.ty(t).path, self.auth.actor_path(a));
            // Without a condition the actor matters only through whom it finds alive.
            let (a, who) = if d.decision.is_always() { (by, self.presence(by)) } else { (a, self.auth.actor_path(a)) };
            let key = format!(
                "introduction of {} when {} by {who} whom={:?}",
                self.m.ty(t).path,
                d.decision.text(self.m),
                self.whom
            );
            out.extend(self.oblige(&key, &what, a, goals, Some(&change), &mut |s| {
                let (e, u) = s.instant()?;
                let Some(agent) = s.agent(a, u, None)? else { return Ok(None) };
                let name = s.name("newcomer");
                let n = s.prover.enc.pick(&name, &Ty::Named(t));
                let v = s.after(u, Change { born: Born::One(n.clone()), rows: BTreeMap::new(), unseen: true })?;
                let site =
                    Site { givens: &s.givens, now: u, reading: Reading::Possible, any_state: false, grown: Some(v) };
                let may = allowed(&Translator::new(&s.prover.enc), &d.decision, &agent, &[Val::Obj(n.clone())], site);
                let fresh = Term::not(s.prover.enc.live(u, &n));
                let kind = s.prover.enc.in_classes(&n, &born_classes(&s.prover.enc, t));
                s.prover.session.assert(&Term::and([may, fresh, kind]))?;
                Ok(Some(Scene { e, v, outer: false }))
            })?);
        }
        Ok(out)
    }

    /// A write by an actor to one place of a relation, as `d` and the frame, if any, let it.
    #[allow(clippy::too_many_arguments)]
    fn write(
        &mut self,
        key: &str,
        what: &str,
        a: Actor,
        goals: &[usize],
        r: RelId,
        d: &Direct,
        frame: Option<&Vec<authority::Place>>,
    ) -> Result<Fails, Trouble> {
        let change = Effectives { relations: BTreeSet::from([r]), born: vec![] };
        self.oblige(key, what, a, goals, Some(&change), &mut |s| {
            let (e, u) = s.instant()?;
            let Some(agent) = s.agent(a, u, None)? else { return Ok(None) };
            let mut cell = vec![];
            for ty in s.m.relation(r).params.clone() {
                let name = s.name("cell");
                let (x, is) = s.prover.enc.constant(&name, &ty, u);
                s.prover.session.assert(&is)?;
                cell.push(x);
            }
            let site = Site { givens: &s.givens, now: u, reading: Reading::Possible, any_state: false, grown: None };
            let tr = Translator::new(&s.prover.enc);
            let args: Vec<Val> = cell.iter().cloned().map(Val::Obj).collect();
            let mut may = allowed(&tr, &d.decision, &agent, &args, site);
            if let (Some(f), Actor::Method(id)) = (frame, a) {
                let b = pinned(&tr, f, Some(s.m.method(id)), &agent, None, site);
                let fits = |row: &Vec<Option<Obj>>| {
                    Term::and(row.iter().zip(&cell).filter_map(|(p, x)| Some(s.prover.enc.same(p.as_ref()?, x))))
                };
                may = Term::and([may, Term::or(b.rows.get(&r).into_iter().flatten().map(fits))]);
            }
            s.prover.session.assert(&may)?;
            let row = cell.into_iter().map(Some).collect();
            let v = s.after(u, Change { born: Born::Nobody, rows: BTreeMap::from([(r, vec![row])]), unseen: true })?;
            Ok(Some(Scene { e, v, outer: false }))
        })
    }

    /// `J` at the last instant and the constraints give the goals for everyone, newcomers
    /// included.
    fn commit(&mut self, goals: &[usize]) -> Result<Fails, Trouble> {
        self.once(Deed::Commit, |s| s.commit_anew(goals))
    }

    fn commit_anew(&mut self, goals: &[usize]) -> Result<Fails, Trouble> {
        let _phase = profile::span("commit");
        let change = Effectives::of(&self.facts.born);
        let key = format!("commit whom={:?}", self.whom);
        self.oblige(
            &key,
            "an object introduced during the step, at commit",
            Actor::External,
            goals,
            Some(&change),
            &mut |s| {
                let e = s.commit_world()?;
                let name = s.name("end");
                let t = s.prover.world(&name, Some(e))?;
                s.ground(t)?;
                s.inside(e, t)?;
                s.committed(t, Some(e))?;
                s.invariants(t, false)?;
                Ok(Some(Scene { e, v: t, outer: true }))
            },
        )
    }
}

/// A rule in a state about who creates somebody in it: it speaks of the first facts of newcomers.
fn is_about_newcomers(x: &Policy) -> bool {
    matches!(x.scope, PolicyScope::State(_))
        && x.verb == Verb::Creates
        && matches!(x.target.pattern.kind, PatternKind::Receiver(_))
}

/// Actors whose invocation or action can be a step of a history or, directly below the outside caller, a
/// part of one: what an external actor may invoke, and external actors themselves.
pub fn outer_actors(auth: &Authority) -> Vec<Actor> {
    let may = |t: Target| !auth.possible(Actor::External, Verb::Invokes, t).is_never();
    let all = auth.actors().into_iter().filter(|a| match a {
        Actor::Method(id) => may(Target::Method(*id)),
        Actor::Unknown(o) => may(Target::Unknown(*o)),
        Actor::External => true,
    });
    all.collect()
}

/// Ids of everything that limits what actors do: seals, inventories, blocks, bounds, frames.
pub(crate) fn bounding(m: &Model) -> Vec<String> {
    let in_methods = m.methods.iter().map(|x| &x.contract);
    let blocks =
        m.policies.iter().chain(in_methods.clone().flat_map(|c| &c.policies)).filter(|p| p.kind == PolicyKind::Blocks);
    let mut out: Vec<String> = m.seals.iter().map(|s| s.id.clone()).collect();
    out.extend(blocks.map(|p| p.id.clone()));
    out.extend(in_methods.clone().flat_map(|c| &c.bounds).map(|c| c.id.clone()));
    out.extend(in_methods.clone().flat_map(|c| &c.restrictions).map(|c| c.id.clone()));
    out.extend(m.inventories.iter().map(|i| i.id.clone()));
    out.extend(in_methods.flat_map(|c| &c.frames).map(|c| c.id.clone()));
    let mut seen = BTreeSet::new();
    out.retain(|id| seen.insert(id.clone()));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parts_of_one_claim_have_names_of_their_own() {
        let claim = |id: &str| Claim {
            id: id.into(),
            declaration: id.into(),
            kind: ClaimKind::Requires,
            owner: OwnerId(0),
            scope: ClaimScope::File,
            binders: vec![],
            covers: Covers::default(),
            formula: Expr {
                kind: ExprKind::Bool(true),
                ty: Ty::Bool,
                flags: Flags::default(),
                span: Default::default(),
            },
            timing: Timing::World,
            mutable: true,
            assumption: None,
            text: String::new(),
            span: Default::default(),
        };
        let all = ["Job.h", "Job.g", "Job.h", "Job.h"].map(claim);
        let goals: Vec<Subject> = all.iter().map(|claim| Subject { claim, base: None, lemma: None }).collect();
        let (names, places) = names(&goals);
        assert_eq!(names, ["Job.h", "Job.g", "Job.h part 2", "Job.h part 3"]);
        for (i, name) in names.iter().enumerate() {
            assert_eq!(places[name], i);
        }
    }
}
