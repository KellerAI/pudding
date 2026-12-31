//! Concrete histories in the bounded encoding (semantics.md, B4).
//!
//! A step is a tree of invocations. Its root is one invocation from outside, or the outside caller
//! itself, who may combine several invocations and other actions into one operation (D57). Every
//! invocation runs through *blocks*, with one child invocation between two blocks. A block first introduces objects and then writes. Which method
//! runs at each place of the tree, on what, and what it changes are choices of the solver. The
//! rules that the encoding applies are on the strict side: what cannot be expressed counts as not
//! allowed, and a history that is found is run again by [`crate::replay`] before anyone sees it.

use crate::acts::*;
use crate::behavior::{definitions, Reel, Return};
use crate::bounded::{exactly_one, Bounded};
use crate::encode::*;
use crate::induct::outer_actors;
use crate::judge::givens_of;
use crate::layout::Class;
use crate::observe::Observations;
use crate::replay::{self, Confirmed, Event, Invocation, Replay};
use crate::result::Limitation;
use crate::room;
use crate::session::{undecided, Answer, Kind, Session, Trouble};
use crate::shield::{give_up, limitation, sized, too_large};
use crate::translate::{Binding, Env, Past, Translator, Val};
use crate::world::{Hidden, WorldValue, V};
use pudding_sema::authority::{Actor, Authority, Decision, PlaceKind, Target};
use pudding_sema::core::*;
use pudding_smt::Term;
use pudding_util::profile;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::time::{Duration, Instant};

mod prototypes;

/// How far invocations are unrolled.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Unroll {
    /// Child invocations of one invocation.
    pub children: usize,
    pub depth: usize,
    /// Leave out what is called when a required call refuses. Then the caller succeeds only if the
    /// call does. A history found so is one like any other.
    pub no_backups: bool,
}

impl Unroll {
    pub(crate) const fn new(children: usize, depth: usize) -> Unroll {
        Unroll { children, depth, no_backups: false }
    }
    /// Everything that `other` allows is allowed.
    fn covers(&self, other: &Unroll) -> bool {
        self.children >= other.children && self.depth >= other.depth && self.no_backups <= other.no_backups
    }
    fn without_backups(self) -> Unroll {
        Unroll { no_backups: true, ..self }
    }
}

/// The third is all that it takes for an outside caller who combines two invocations, and much smaller
/// than the last.
const LEVELS: [Unroll; 4] = [Unroll::new(0, 0), Unroll::new(1, 1), Unroll::new(2, 1), Unroll::new(2, 2)];

/// The same with the size of a step compared with the first, roughly.
const SUCCESS_LEVELS: [(Unroll, usize); 4] = [(LEVELS[0], 1), (LEVELS[1], 2), (LEVELS[2], 3), (LEVELS[3], 9)];

/// What a history is about.
pub struct Setting<'m> {
    pub m: &'m Model,
    pub policies: pudding_sema::authority::Options,
    pub off: BTreeSet<String>,
    pub givens: HashMap<GivenId, Binding>,
    pub constraints: Vec<&'m Claim>,
    pub start: Option<&'m Observations>,
    /// Begin at any world that meets the constraints and these goals, instead of at a start. For
    /// showing why a proof fails.
    pub anywhere: Option<Vec<&'m Claim>>,
    /// Every step is an invocation of this method, whoever may invoke it.
    pub only: Option<MethodId>,
    /// Let an invocation change whatever its whole tree might, under any condition. A step that is
    /// impossible even so is impossible.
    pub loose: bool,
    /// With `loose`, tuples of these relations that have this value keep it in the whole step.
    pub steady: Vec<(RelId, bool)>,
    /// Everyone below the outer invocation counts as with `loose`, so that nothing is left out that
    /// a call might bring about. The outer invocation itself keeps to the rules.
    pub wide: bool,
    /// The outer method acts only after its last required call.
    pub still: bool,
    /// Singular bindings have their unique match wherever an invocation begins or ends, also inside a
    /// step. A history in which one has none cannot be judged where it is read.
    pub defined: bool,
    /// Nothing below the outer invocation is unrolled: with `wide`, contracts stand for calls.
    pub brief: bool,
    /// Only this takes part.
    pub slice: Option<Rc<prototypes::Slice>>,
    /// Which of the possible orders required calls are made in.
    pub order: usize,
    /// For feasibility: a call that may refuse counts as one that does, wherever that would be wrong.
    pub strict: bool,
    /// The outer invocation makes this required call, with those that it needs, and then refuses. For
    /// asking whether whoever owes no success can handle what the call answers.
    pub handles: Option<usize>,
    pub scope: u32,
    pub steps: usize,
    pub timeout: Duration,
    pub seed: Option<u32>,
}

/// A method or actor that may run at one place of a step.
pub(crate) struct Alt<'m> {
    pub actor: Actor,
    pub method: Option<&'m Method>,
    pub on: Term,
    pub agent: Agent,
    pub result: Option<Val>,
    pub refused: Term,
    /// It has to refuse at the entry.
    pub guard: Term,
    /// It has to succeed, as far as its guards could be read so far (D82).
    pub accepts: Term,
    /// The same by what can be read at the entry alone.
    pub owed: Term,
    /// It may refuse although nothing forces it to.
    pub may_decline: Term,
    /// Constants: it does so, at one moment or another.
    pub declines: Vec<Term>,
    /// It runs and has not refused so far. Moves on while the node is built.
    active: Term,
    frame: Option<Bounds>,
    /// The result is one thing. A choice of the invocation, unlike receiver and arguments.
    one_result: Term,
    /// For a required call, the alternative above that makes it.
    caller: Option<usize>,
    /// What its required calls answered, if it succeeds.
    answers: Answers,
}

impl Alt<'_> {
    pub fn runs(&self) -> Term {
        Term::and([self.on.clone(), Term::not(self.refused.clone())])
    }
}

/// Clauses of the required deliveries that an attempt meets, each with the condition for it.
type Meets = Vec<(usize, Term)>;

impl Setting<'_> {
    /// Whether an invocation at this depth may change whatever its whole tree might.
    fn is_loose(&self, depth: usize) -> bool {
        self.loose || self.wide && depth > 0
    }
    /// On which side to err about an invocation at this depth. A loose one leaves out nothing that
    /// might be possible.
    fn reading(&self, depth: usize) -> Reading {
        if self.is_loose(depth) {
            Reading::Possible
        } else {
            Reading::Certain
        }
    }
    fn unclear(&self, depth: usize) -> Term {
        Term::bool(self.is_loose(depth))
    }
}

/// One possible attempt.
pub(crate) struct Sending {
    pub atom: Term,
    pub alt: usize,
    pub effect: EffectId,
    pub row: Vec<Elem>,
    /// The world around it.
    pub world: World,
    pub block: usize,
    /// After the writes of the block rather than before.
    pub late: bool,
    pub may: Term,
    pub meets: Meets,
}

pub(crate) struct Block {
    pub before: World,
    pub grown: World,
    pub after: World,
    /// Each with the name of the fact that it happens.
    pub births: Vec<(Term, Elem)>,
    pub writes: Vec<(Term, RelId, Vec<Elem>)>,
    /// Relations with own values in `grown`.
    pub initial: Vec<RelId>,
    /// For each write, whether the actor may make it.
    pub rights: Vec<Term>,
    /// What the names stand for.
    pub meaning: Vec<(Term, Term)>,
}

/// The exit where a refusal may undo what happened.
pub(crate) struct Undo {
    pub end: World,
    /// The invocation refuses.
    pub when: Term,
    pub relations: BTreeSet<RelId>,
    pub grew: bool,
}

pub(crate) struct Node<'m> {
    pub entry: World,
    pub exit: World,
    pub alts: Vec<Alt<'m>>,
    pub blocks: Vec<Block>,
    pub children: Vec<Node<'m>>,
    pub sendings: Vec<Sending>,
    pub undo: Option<Undo>,
    /// Names with what they stand for, in terms of what comes before the first block.
    pub meaning: Vec<(Term, Term)>,
    /// It is there because a contract requires it.
    forced: bool,
}

impl<'m> Node<'m> {
    /// For a step: where the invocations of the outside caller are, each with the condition that it is
    /// the one who calls there.
    pub fn outer(&self) -> Vec<(Term, &Node<'m>)> {
        let composed = Term::or(self.alts.iter().filter(|a| a.actor == Actor::External).map(|a| a.on.clone()));
        let mut out = vec![(Term::tru(), self)];
        if !composed.is_false() {
            out.extend(self.children.iter().filter(|c| !c.forced).map(|c| (composed.clone(), c)));
        }
        out
    }

    /// What may be different between entry and end.
    fn touched(&self) -> (BTreeSet<RelId>, bool) {
        let mut out: BTreeSet<RelId> =
            self.blocks.iter().flat_map(|b| b.initial.iter().copied().chain(b.writes.iter().map(|w| w.1))).collect();
        let mut grew = self.blocks.iter().any(|b| !b.births.is_empty());
        for c in &self.children {
            let (more, born) = c.touched();
            out.extend(more);
            grew |= born;
        }
        (out, grew)
    }
}

/// Whose choice something asserted is, for feasibility.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Part {
    /// Entry and input of the first step.
    Input,
    /// What the methods below do.
    Outcome,
    /// What the outer method does.
    Finish,
}

/// A required call that is due at one place, of one alternative above.
struct Due<'x> {
    caller: usize,
    when: Term,
    call: &'x Call,
    receiver: Option<Obj>,
    args: Vec<Val>,
}

/// Where the required calls of one alternative stand.
#[derive(Clone)]
struct Progress {
    refused: Term,
    made: Term,
    values: Vec<(Term, Val)>,
}

/// Required calls in an order in which every call has what it needs, without repetitions. The
/// `n`-th such order, counted round.
pub(crate) fn call_order(x: &Method, off: &BTreeSet<String>, n: usize) -> Vec<usize> {
    let all = orders(x, off);
    all[n % all.len()].clone()
}

const MAX_ORDERS: usize = 6;

pub(crate) fn orders(x: &Method, off: &BTreeSet<String>) -> Vec<Vec<usize>> {
    let calls = &x.contract.calls;
    let mut own: Vec<usize> = vec![];
    for (i, c) in calls.iter().enumerate().filter(|(_, c)| !off.contains(&c.id)) {
        // An inherited clause and its repetition ask for the same call.
        if !own.iter().any(|j| calls[*j].text == c.text && c.body.binding.is_none()) {
            own.push(i);
        }
    }
    fn go(calls: &[Clause<RequiredCall>], left: &[usize], done: &[usize], out: &mut Vec<Vec<usize>>) {
        if left.is_empty() {
            out.push(done.to_vec());
        }
        for i in left {
            let has = |v: &VarId| done.iter().any(|j| calls[*j].body.binding == Some(*v));
            if out.len() < MAX_ORDERS && calls[*i].body.needs.iter().all(has) {
                let rest: Vec<usize> = left.iter().copied().filter(|j| j != i).collect();
                go(calls, &rest, &[done, &[*i]].concat(), out);
            }
        }
    }
    let mut out = vec![];
    go(calls, &own, &[], &mut out);
    if out.is_empty() {
        out.push(own);
    }
    out
}

/// Calls that have to be answered before `x` may refuse without having to: those whose results some guard
/// reads, and those whose refusal it would pass on (D82).
fn outstanding(m: &Model, x: &Method, off: &BTreeSet<String>, order: &[usize]) -> Vec<usize> {
    let guards = x.contract.accepts.iter().chain(&x.contract.rejects).filter(|g| !off.contains(&g.id));
    let read: BTreeSet<VarId> = guards.flat_map(|g| bindings_in(m, &g.body)).collect();
    let calls = order.iter().copied();
    calls
        .filter(|i| {
            let c = &x.contract.calls[*i].body;
            c.fallible || c.binding.is_some_and(|v| read.contains(&v))
        })
        .collect()
}

/// These calls with all that they need.
fn waited_for(x: &Method, order: &[usize], first: &[usize]) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    let mut open = first.to_vec();
    while let Some(i) = open.pop() {
        if out.insert(i) {
            let needs = &x.contract.calls[i].body.needs;
            open.extend(
                order.iter().filter(|j| x.contract.calls[**j].body.binding.is_some_and(|v| needs.contains(&v))),
            );
        }
    }
    out
}

/// Effects that matter to a claim or that some method has to deliver.
fn relevant_effects(m: &Model) -> BTreeSet<EffectId> {
    let mut out: BTreeSet<EffectId> =
        m.methods.iter().flat_map(|x| &x.contract.emissions).map(|e| e.body.effect).collect();
    let mut look = |e: &Expr| {
        e.walk(&mut |e| match &e.kind {
            ExprKind::Generated { effect, .. } | ExprKind::ForEvent { effect, .. } => drop(out.insert(*effect)),
            _ => {}
        })
    };
    m.claims.iter().for_each(|c| look(&c.formula));
    for r in &m.relations {
        if let Definition::Derived(cases) = &r.definition {
            cases.iter().for_each(|c| look(&c.body));
        }
    }
    m.methods.iter().flat_map(|x| promised(x).chain(x.contract.requires.iter().map(|c| &c.body))).for_each(&mut look);
    out.extend(m.claims.iter().filter_map(|c| if let ClaimScope::Effect(e) = c.scope { Some(e) } else { None }));
    out
}

/// What a method promises of its successful returns.
fn promised(x: &Method) -> impl Iterator<Item = &Expr> {
    x.contract.ensures.iter().map(|c| &c.body)
}

/// Effects of which some guarantee reads the deliveries.
pub(crate) fn guaranteed_effects(m: &Model) -> BTreeSet<EffectId> {
    let claims = m.claims.iter().filter(|c| c.kind == ClaimKind::Ensures).map(|c| &c.formula);
    delivered_effects(m, claims.chain(m.methods.iter().flat_map(promised)))
}

/// Parts of a formula in which a delivery could make it false. Elsewhere it only helps.
fn not_only_asked(e: &Expr) -> Vec<&Expr> {
    match &e.kind {
        ExprKind::Generated { .. } => vec![],
        ExprKind::And(items) | ExprKind::Or(items) => items.iter().flat_map(not_only_asked).collect(),
        ExprKind::Implies(a, b) => [vec![&**a], not_only_asked(b)].concat(),
        ExprKind::Quantified(Quantifier::All | Quantifier::Some, _, body) => not_only_asked(body),
        _ => vec![e],
    }
}

/// Effects of which these formulas read the deliveries.
fn delivered_effects<'e>(m: &'e Model, formulas: impl Iterator<Item = &'e Expr>) -> BTreeSet<EffectId> {
    let (mut out, mut seen, mut open) = (BTreeSet::new(), BTreeSet::new(), formulas.collect::<Vec<_>>());
    while let Some(e) = open.pop() {
        e.walk(&mut |e| match &e.kind {
            ExprKind::Generated { effect, .. } => drop(out.insert(*effect)),
            ExprKind::Read(r, _) if seen.insert(*r) => open.extend(definitions(m, *r).into_iter().map(|c| &c.body)),
            _ => {}
        });
    }
    out
}

/// What the assertions about one history may take: this many different subterms, arguments counted
/// as well. That is up to about 700 megabytes here, and less in the solver. Usual are below 100,000.
const MOST_TERMS: usize = 2_000_000;

/// The same for all histories that one search keeps. Beyond that it makes those that it needs again.
const MOST_KEPT: usize = 1_000_000;

fn too_many_terms() -> ! {
    too_large(&too_many())
}

fn too_many() -> String {
    format!("one history takes more than {MOST_TERMS} terms")
}

/// The size of terms in memory, where equal ones are shared.
#[derive(Default)]
struct Size {
    seen: HashSet<Term>,
    weight: usize,
}

impl Size {
    fn add(&mut self, t: &Term) {
        let mut open = vec![t.clone()];
        while let Some(t) = open.pop() {
            if !self.seen.contains(&t) {
                let below = t.kind().children();
                self.weight += 1 + below.len();
                open.extend(below.into_iter().cloned());
                self.seen.insert(t);
            }
        }
    }
}

/// Histories of one unrolling, extended step by step.
pub struct History<'m> {
    pub enc: Bounded<'m>,
    session: Session,
    pub(crate) auth: Authority<'m>,
    unroll: Unroll,
    worlds: Vec<World>,
    steps: Vec<Node<'m>>,
    /// Everything asserted.
    log: Vec<(Part, Term)>,
    /// Of everything asserted.
    size: Size,
    /// Constants that say whether somebody below refuses without having to.
    pub(crate) declined: Vec<Term>,
    /// For the outer invocation: how much of the log comes before the answer of the last call that its
    /// guards or a propagated refusal wait for, and that this call is made.
    pub(crate) waited: Option<(usize, Term)>,
    /// How much of that is the start, and each step.
    grew: Vec<usize>,
    /// The same, for all threads to know.
    share: room::Share,
    part: Part,
    effects: BTreeSet<EffectId>,
    /// Why some known methods do not take part.
    pub left_out: BTreeSet<String>,
    /// Constraints on steps that could not be expressed. Replay checks them, feasibility cannot.
    pub(crate) skipped: BTreeSet<String>,
    /// Effects that a constraint reads and that a loose invocation might deliver through calls, which
    /// are not part of the encoding.
    pub(crate) unseen: BTreeSet<EffectId>,
}

fn is_on(s: &mut Session, t: &Term) -> Result<bool, Trouble> {
    if t.is_true() {
        return Ok(true);
    }
    s.holds(t)
}

/// Why an abstract method without undeclared implementations cannot run.
pub const ABSTRACT: &str = "it is abstract";

/// Whether a method runs in histories at all, and otherwise why not.
pub fn executable(auth: &Authority, x: &Method) -> Result<(), &'static str> {
    let m = auth.model();
    let bindings = x.contract.calls.iter().filter_map(|c| c.body.binding.as_ref());
    if x.is_abstract
        && !x.ty.is_some_and(|t| auth.has_unknown_descendants(t) && matches!(x.receiver, Receiver::Instance(_)))
    {
        Err(ABSTRACT)
    } else if x.params.iter().chain(&x.result).chain(bindings).any(|v| !is_plain(m, &m.var(*v).ty)) {
        Err("its parameters or result are of an unusual type")
    } else {
        Ok(())
    }
}

impl<'m> History<'m> {
    pub fn new(set: &Setting<'m>, unroll: Unroll) -> Result<History<'m>, Trouble> {
        let _phase = profile::span("history: start");
        let least: BTreeMap<Class, u32> = set.start.map(Observations::least).unwrap_or_default();
        let open = |seal: usize| set.off.contains(&set.m.seals[seal].id);
        let mut enc = Bounded::new(set.m, set.scope, &open, &least);
        if let Some(slice) = &set.slice {
            enc.without(&slice.absent(set.m));
        }
        let session = Session::new(Kind::Finite, set.timeout, set.seed)?.with(enc.definitions());
        let mut h = History {
            enc,
            session,
            auth: Authority::with(set.m, set.policies.clone()),
            unroll,
            worlds: vec![],
            steps: vec![],
            log: vec![],
            part: Part::Input,
            size: Size::default(),
            declined: vec![],
            waited: None,
            grew: vec![],
            share: room::Share::default(),
            effects: relevant_effects(set.m),
            left_out: BTreeSet::new(),
            skipped: BTreeSet::new(),
            unseen: BTreeSet::new(),
        };
        let w = h.enc.world("s0", None);
        h.axioms(w)?;
        if let Some(seen) = set.start.filter(|_| set.anywhere.is_none()) {
            for t in seen.facts(&h.enc, w) {
                h.must(&t)?;
            }
        }
        h.worlds.push(w);
        match &set.anywhere {
            None => h.commit(set, 0)?,
            Some(goals) => {
                let always = |c: &&&Claim| matches!(c.timing, Timing::Stable | Timing::World);
                for c in set.constraints.iter().chain(goals).filter(always) {
                    if let Ok(t) = Translator::new(&h.enc).claim(c, &Env::new(w, Past::None, &set.givens)) {
                        h.must(&t)?;
                    }
                }
            }
        }
        h.grew.push(h.size.weight);
        h.share.set(h.size.weight);
        Ok(h)
    }

    /// Terms that the next step takes at least: nearly as many as the last. All steps are alike.
    fn next(&self) -> usize {
        if self.steps.is_empty() {
            0
        } else {
            self.grew[self.steps.len()] / 10 * 9
        }
    }

    pub fn len(&self) -> usize {
        self.steps.len()
    }
    pub fn world(&self, k: usize) -> World {
        self.worlds[k]
    }
    pub fn past(&self, k: usize) -> Past {
        if k == 0 {
            Past::Start
        } else {
            Past::Step(self.worlds[k - 1])
        }
    }

    fn must(&mut self, t: &Term) -> Result<(), Trouble> {
        self.size.add(t);
        if self.size.weight > MOST_TERMS {
            too_many_terms();
        }
        self.log.push((self.part, t.clone()));
        self.session.assert(t)
    }

    fn axioms(&mut self, w: World) -> Result<(), Trouble> {
        for a in self.enc.world_axioms(w) {
            self.must(&a.term)?;
        }
        Ok(())
    }

    fn commit(&mut self, set: &Setting<'m>, k: usize) -> Result<(), Trouble> {
        for c in &set.constraints {
            let t = {
                let reel = Reel::new(self, k);
                let env = Env { occurrences: &reel, ..Env::new(self.world(k), self.past(k), &set.givens) };
                Translator::new(&self.enc).claim(c, &env)
            };
            // A refusal commits nothing.
            let refuses = match self.steps.get(k.wrapping_sub(1)).filter(|_| set.strict) {
                Some(n) => Term::or(n.alts.iter().map(|a| Term::and([a.on.clone(), a.refused.clone()]))),
                None => Term::fals(),
            };
            // The caller makes sure that every binding is there; anything else is caught by replay.
            match t {
                Ok(t) => self.must(&Term::or([refuses, t]))?,
                Err(_) => drop(self.skipped.insert(c.id.clone())),
            }
        }
        Ok(())
    }

    pub fn extend(&mut self, set: &Setting<'m>) -> Result<(), Trouble> {
        let _phase = profile::span("history: step");
        let k = self.steps.len() + 1;
        self.part = Part::Input;
        let node = self.node(set, &format!("t{k}"), self.worlds[k - 1], &[], 0, &[])?;
        self.part = Part::Finish;
        self.worlds.push(node.exit);
        self.steps.push(node);
        self.commit(set, k)?;
        self.grew.push(self.size.weight - self.grew.iter().sum::<usize>());
        self.share.set(self.size.weight);
        profile::note(|| {
            let mut n = [0; 6];
            fn go(x: &Node, n: &mut [usize; 6]) {
                let writes: usize = x.blocks.iter().map(|b| b.writes.len()).sum();
                let initial: usize = x.blocks.iter().map(|b| b.initial.len()).sum();
                let one = [1, x.alts.len(), x.blocks.len(), writes, initial, x.sendings.len()];
                n.iter_mut().zip(one).for_each(|(n, x)| *n += x);
                x.children.iter().for_each(|c| go(c, n));
            }
            go(&self.steps[k - 1], &mut n);
            let Unroll { children, depth, no_backups: _ } = self.unroll;
            let [nodes, alts, blocks, writes, initial, sendings] = n;
            format!(
                "history children={children} depth={depth} scope={} step={k} nodes={nodes} alternatives={alts} \
                 blocks={blocks} writes={writes} initial={initial} sendings={sendings} terms={} asserted={}",
                set.scope,
                self.size.weight,
                self.log.len()
            )
        });
        Ok(())
    }

    // ---- Building ----

    /// One place of a step. `due` lists the required calls that may be made there; without any it
    /// is for a call that nobody requires, or for the outer invocation.
    fn node(
        &mut self,
        set: &Setting<'m>,
        path: &str,
        entry: World,
        above: &[&[Alt<'m>]],
        depth: usize,
        due: &[Due],
    ) -> Result<Node<'m>, Trouble> {
        let mut meaning = vec![];
        let mut alts = if due.is_empty() {
            self.open_alts(set, path, entry, above)?
        } else {
            self.due_alts(set, path, entry, above, due, &mut meaning)?
        };
        // The choices of the outer method, or of someone below.
        let own = if depth == 0 { Part::Finish } else { Part::Outcome };
        self.part = own;
        for a in &alts {
            self.must(&Term::implies(a.on.clone(), a.one_result.clone()))?;
        }

        // Calls that nobody requires come first and last, the required ones between them.
        let nests = depth < self.unroll.depth && alts.iter().any(|a| !self.auth.calls(a.actor).is_empty());
        let free = if nests { self.unroll.children } else { 0 };
        let mut arms: Vec<Vec<(usize, bool)>> = vec![];
        for a in &alts {
            let mut list = vec![];
            if let Some(x) = a.method.filter(|_| !set.brief || depth == 0) {
                let mut order = call_order(x, &set.off, set.order);
                if let Some(c) = set.handles.filter(|_| depth == 0) {
                    let need = waited_for(x, &order, &[c]);
                    order.retain(|i| need.contains(i));
                }
                for i in order {
                    list.push((i, false));
                    if x.contract.calls[i].body.backup.is_some() && !self.unroll.no_backups {
                        list.push((i, true));
                    }
                }
            }
            arms.push(list);
        }
        let required = arms.iter().map(Vec::len).max().unwrap_or(0);

        // Nobody may both owe a success and have to refuse. Whoever owes neither may refuse, once every
        // call is answered that a guard waits for or that could force a refusal. A refusal that
        // nobody asked for and nobody has to handle shows nothing, so it is left out.
        let last = |i: usize, backups: bool| -> Option<usize> {
            let x = alts[i].method?;
            let order: Vec<usize> = arms[i].iter().filter(|a| !a.1).map(|a| a.0).collect();
            let first: Vec<usize> = match set.handles.filter(|_| depth == 0) {
                Some(c) => vec![c],
                None => outstanding(set.m, x, &set.off, &order),
            };
            let need = waited_for(x, &order, &first);
            arms[i].iter().rposition(|(c, backup)| need.contains(c) && (backups || !backup))
        };
        let (resolved, asks): (Vec<_>, Vec<_>) = (0..alts.len()).map(|i| (last(i, true), last(i, false))).unzip();
        for i in 0..alts.len() {
            let a = &alts[i];
            self.must(&Term::implies(a.on.clone(), Term::not(Term::and([a.accepts.clone(), a.guard.clone()]))))?;
            let shown = !due.is_empty() || depth == 0 && set.strict;
            if a.method.is_some() && resolved[i].is_none() && shown {
                let may = self.enc.named(Term::and([a.active.clone(), Term::not(a.accepts.clone())]));
                let own = depth == 0 && set.strict;
                self.decline(&format!("declines:{path}.{i}"), &mut alts[i], may, true, own)?;
            }
        }
        let mut plan: Vec<Option<usize>> = (0..required).map(Some).collect();
        for i in 0..free {
            if i % 2 == 0 {
                plan.insert(0, None)
            } else {
                plan.push(None)
            }
        }

        // A delivery with a condition may need a moment of its own, after which the method writes
        // again. Such a moment is a place that no call takes. When everything counts there are some
        // before every call, too.
        let restricts = |a: &Alt| {
            let mut all = a.method.iter().flat_map(|x| &x.contract.restrictions);
            all.any(|r| r.body.verb == ContractVerb::Generates && !set.off.contains(&r.id))
        };
        let restricted = above.iter().flat_map(|a| a.iter()).chain(&alts).any(restricts);
        let conditional = |a: &Alt| {
            a.method.map_or(0, |x| {
                let all = x.contract.emissions.iter().filter(|e| !set.off.contains(&e.id));
                all.filter(|e| restricted || e.body.condition.is_some()).count()
            })
        };
        let moments = if set.brief && depth > 0 { 0 } else { alts.iter().map(conditional).max().unwrap_or(0) };
        let pause = || (0..moments).map(|i| Some(required + i));
        // A backup begins where its primary refused (D58), so nothing comes between the two.
        let backs_up =
            |p: &Option<usize>| p.is_some_and(|k| arms.iter().any(|a| a.get(k).is_some_and(|(_, backup)| *backup)));
        let only_backs_up = |p: &Option<usize>| {
            backs_up(p) && p.is_some_and(|k| arms.iter().all(|a| a.get(k).is_none_or(|(_, backup)| *backup)))
        };
        if set.is_loose(depth) {
            let before = |p: &Option<usize>| if only_backs_up(p) { vec![] } else { pause().collect::<Vec<_>>() };
            plan = plan.into_iter().flat_map(|p| before(&p).into_iter().chain([p]).collect::<Vec<_>>()).collect();
        }
        plan.extend(pause());

        let nothing = Progress { refused: Term::fals(), made: Term::fals(), values: vec![] };
        let mut progress: Vec<BTreeMap<usize, Progress>> =
            arms.iter().map(|l| l.iter().map(|(i, _)| (*i, nothing.clone())).collect()).collect();
        let mut bound: Vec<Answers> = alts.iter().map(|_| Answers::new()).collect();
        let (mut blocks, mut children, mut sendings, mut at) = (vec![], vec![], vec![], entry);
        for j in 0..=plan.len() {
            let chain: Vec<&[Alt<'m>]> = above.iter().copied().chain([&alts[..]]).collect();
            let still = set.still && depth == 0 && plan[j..].iter().any(|p| p.is_some_and(|k| k < required));
            let at_once = plan.get(j).is_some_and(only_backs_up);
            let b = if still || at_once { idle(at) } else { self.block(set, &format!("{path}.b{j}"), at, &chain)? };
            at = b.after;
            if !at_once {
                sendings.extend(self.sendings(set, &format!("{path}.e{j}"), &b, j, &chain)?);
            }
            blocks.push(b);
            let Some(place) = plan.get(j) else { break };
            let name = format!("{path}.c{j}");
            let Some(k) = *place else {
                let child = self.node(set, &name, at, &chain, depth + 1, &[])?;
                self.part = own;
                at = child.exit;
                children.push(child);
                continue;
            };
            let (mut due, mut waits) = (vec![], vec![]);
            for (i, a) in alts.iter().enumerate() {
                let (Some((c, backup)), Some(x)) = (arms[i].get(k), a.method) else { continue };
                let body = &x.contract.calls[*c].body;
                let call = if *backup { body.backup.as_ref().expect("an arm") } else { &body.primary };
                let mut env = Env::new(entry, Past::None, &set.givens);
                bind(Some(x), &a.agent, &mut env);
                env.vars.extend(bound[i].iter().map(|(v, x)| (*v, x.clone())));
                let tr = Translator::new(&self.enc);
                let receiver = call.receiver.as_ref().map(|r| tr.object(r, &env)).transpose();
                let args = call.args.iter().map(|e| tr.value(e, &env)).collect::<Res<Vec<Val>>>();
                // What cannot be expressed is not made, and then the caller cannot succeed.
                let (Ok(receiver), Ok(args)) = (receiver, args) else { continue };
                let when = if *backup {
                    Term::and([a.active.clone(), progress[i][c].refused.clone()])
                } else {
                    a.active.clone()
                };
                // Someone else in its place might act before a call of its own.
                if *backup && !at_once {
                    let since = (0..j).rev().find(|p| plan[*p] == Some(k - 1)).map_or(0, |p| p + 1);
                    let acts = blocks[since..].iter();
                    let acts = acts.flat_map(|b| b.births.iter().map(|x| &x.0).chain(b.writes.iter().map(|x| &x.0)));
                    let sent = sendings.iter().filter(|s| s.block >= since).map(|s| &s.atom);
                    waits.push(Term::implies(when.clone(), Term::not(Term::or(acts.chain(sent).cloned()))));
                }
                due.push(Due { caller: i, when: self.enc.named(when), call, receiver, args });
            }
            for t in waits {
                self.must(&t)?;
            }
            if due.is_empty() {
                children.push(Node {
                    entry: at,
                    exit: at,
                    alts: vec![],
                    blocks: vec![idle(at)],
                    children: vec![],
                    sendings: vec![],
                    undo: None,
                    meaning: vec![],
                    forced: true,
                });
                continue;
            }
            self.part = Part::Outcome;
            let child = self.node(set, &name, at, &chain, depth + 1, &due)?;
            if set.still {
                // What never changes meets its constraints from the moment at which it is there.
                for c in set.constraints.iter().filter(|c| c.timing == Timing::Stable) {
                    if let Ok(t) = Translator::new(&self.enc).claim(c, &Env::new(child.exit, Past::None, &set.givens)) {
                        self.must(&t)?;
                    }
                }
            }
            self.part = own;
            // The caller has to meet the condition of its call.
            let mut must = vec![];
            for d in &due {
                let Some(condition) = &d.call.condition else { continue };
                let a = &alts[d.caller];
                let mut env = Env::new(at, Past::Step(entry), &set.givens);
                bind(a.method, &a.agent, &mut env);
                env.vars.extend(bound[d.caller].iter().map(|(v, x)| (*v, x.clone())));
                let holds = Translator::new(&self.enc).formula(condition, &env).unwrap_or(set.unclear(depth));
                must.push(Term::implies(d.when.clone(), holds));
            }
            for t in must.drain(..) {
                self.must(&t)?;
            }
            for i in (0..alts.len()).filter(|i| depth == 0 && asks[*i] == Some(k)) {
                let made = child.alts.iter().filter(|b| b.caller == Some(i)).map(|b| b.on.clone());
                let made = self.enc.named(Term::and([alts[i].active.clone(), Term::or(made)]));
                if set.handles.is_some() {
                    must.push(Term::implies(alts[i].active.clone(), made.clone()));
                }
                self.waited = Some((self.log.len(), made));
            }
            for i in 0..alts.len() {
                let (Some((c, backup)), Some(x)) = (arms[i].get(k).copied(), alts[i].method) else { continue };
                let body = &x.contract.calls[c].body;
                let mine = || child.alts.iter().filter(|b| b.caller == Some(i));
                let refused = self.enc.named(Term::or(mine().map(|b| Term::and([b.on.clone(), b.refused.clone()]))));
                let may_refuse = if set.strict {
                    self.enc.named(Term::or(mine().map(|b| b.may_decline.clone())))
                } else {
                    Term::fals()
                };
                let p = progress[i].get_mut(&c).expect("its own call");
                p.made = self.enc.named(Term::or([p.made.clone()].into_iter().chain(mine().map(Alt::runs))));
                p.values.extend(mine().filter_map(|b| Some((b.runs(), b.result.clone()?))));
                if let Some(v) = body.binding {
                    let value = self.enc.one_of(&p.values, &set.m.var(v).ty);
                    bound[i].insert(v, value);
                }
                if !backup {
                    p.refused = refused.clone();
                }
                let mut stops = vec![];
                match (backup || body.backup.is_none(), body.fallible) {
                    (true, true) => {
                        must.push(Term::not(Term::and([alts[i].accepts.clone(), may_refuse])));
                        stops.push(refused);
                    }
                    (true, false) => must.push(Term::not(Term::or([refused, may_refuse]))),
                    _ => {}
                }
                if set.handles == Some(c) && depth == 0 && resolved[i] == Some(k) {
                    // Whatever it answered was handled, and then nothing keeps it from refusing.
                    stops.push(Term::tru());
                }
                // Guards that have what they need by now.
                let mut env = Env::new(entry, Past::None, &set.givens);
                bind(Some(x), &alts[i].agent, &mut env);
                env.vars.extend(bound[i].iter().map(|(v, x)| (*v, x.clone())));
                let mut owes = vec![alts[i].accepts.clone()];
                let clauses = x.contract.accepts.iter().map(|g| (g, true));
                let clauses = clauses.chain(x.contract.rejects.iter().map(|g| (g, false)));
                for (g, accepts) in clauses.filter(|g| !set.off.contains(&g.0.id)) {
                    let needs = bindings_in(set.m, &g.body);
                    if needs.is_empty() || !needs.iter().all(|v| bound[i].contains_key(v)) {
                        continue;
                    }
                    let made = progress[i]
                        .iter()
                        .filter(|(c, _)| x.contract.calls[**c].body.binding.is_some_and(|v| needs.contains(&v)))
                        .map(|(_, p)| p.made.clone());
                    let made: Vec<Term> = made.collect();
                    let holds = Translator::new(&self.enc)
                        .formula(&g.body, &env)
                        .expect("checked when the alternative was made");
                    let fires = Term::and(made.into_iter().chain([holds]).collect::<Vec<_>>());
                    if accepts {
                        owes.push(fires);
                    } else {
                        stops.push(fires);
                    }
                }
                let stops = self.enc.named(Term::and([alts[i].active.clone(), Term::or(stops)]));
                let owes = self.enc.named(Term::or(owes));
                if set.handles.is_none() || depth > 0 {
                    must.push(Term::not(Term::and([stops.clone(), owes.clone()])));
                }
                let a = &mut alts[i];
                a.accepts = owes.clone();
                a.active = self.enc.named(Term::and([a.active.clone(), Term::not(stops.clone())]));
                a.refused = Term::or([a.refused.clone(), stops]);
                let shown = !due.is_empty() || depth == 0;
                if resolved[i] == Some(k) && shown && (set.handles.is_none() || depth > 0) {
                    let may = self.enc.named(Term::and([a.active.clone(), Term::not(owes)]));
                    let own = depth == 0 && set.strict;
                    self.decline(&format!("declines:{path}.{i}.{k}"), &mut alts[i], may, true, own)?;
                }
            }
            for t in must {
                self.must(&t)?;
            }
            at = child.exit;
            children.push(child);
        }

        // It may also give up at the end. That matters for what happened below it before.
        for i in 0..alts.len() {
            let shown = !due.is_empty() || depth == 0;
            if shown && !set.strict && alts[i].method.is_some_and(|x| !x.contract.calls.is_empty()) {
                let a = &alts[i];
                let may = self.enc.named(Term::and([a.active.clone(), Term::not(a.accepts.clone())]));
                self.decline(&format!("declines:{path}.{i}.end"), &mut alts[i], may, false, false)?;
            }
        }
        for (i, a) in alts.iter_mut().enumerate() {
            a.answers = std::mem::take(&mut bound[i]);
            a.refused = self.enc.named(a.refused.clone());
            let made = Term::and(progress[i].values().map(|p| p.made.clone()));
            let t = Term::implies(a.runs(), made);
            self.log.push((self.part, t.clone()));
            self.session.assert(&t)?;
        }
        for (i, a) in alts.iter().enumerate() {
            if a.actor == Actor::External {
                // One operation of the outside caller is made of one action or more.
                let all =
                    blocks.iter().flat_map(|b| b.births.iter().map(|x| &x.0).chain(b.writes.iter().map(|x| &x.0)));
                let calls = children.iter().flat_map(|c| &c.alts).map(|c| &c.on);
                let all = all.chain(sendings.iter().filter(|s| s.alt == i).map(|s| &s.atom)).chain(calls);
                self.must(&Term::implies(a.on.clone(), Term::or(all.cloned().collect::<Vec<_>>())))?;
            }
            let Some(x) = a.method else { continue };
            let tr = Translator::new(&self.enc);
            let sent = Return { alts: &alts, sendings: &sendings, children: &children };
            // Further calls are not part of a loose reading. What it promises of them is left open.
            let further = if set.is_loose(depth) { self.further_effects(a.actor) } else { BTreeSet::new() };
            let open: BTreeSet<&str> = x
                .contract
                .ensures
                .iter()
                .filter(|c| !delivered_effects(set.m, [&c.body].into_iter()).is_disjoint(&further))
                .map(|c| c.id.as_str())
                .collect();
            let off = |id: &str| set.off.contains(id) || open.contains(id);
            let (result, answers) = (a.result.as_ref(), &a.answers);
            let s = summary_at(&tr, x, &a.agent, result, answers, entry, at, &set.givens, &off, &sent);
            let mut all: Vec<Term> = s.ensures.into_iter().map(|t| t.term).collect();
            match &a.result {
                Some(Val::Obj(r)) => all.push(self.enc.live(at, r)),
                Some(Val::Set(Set::Table(rows))) => all.extend(
                    rows.iter().map(|(e, t)| Term::implies(t.clone(), self.enc.live(at, &self.enc.element(*e)))),
                ),
                _ => {}
            }
            // Every required delivery is made by one of the attempts.
            let mut env = Env::new(entry, Past::None, &set.givens);
            bind(Some(x), &a.agent, &mut env);
            env.vars.extend(a.answers.clone());
            if let (Some(v), Some(r)) = (x.result, &a.result) {
                env.vars.insert(v, r.clone());
            }
            for (n, e) in x.contract.emissions.iter().enumerate().filter(|(_, e)| !set.off.contains(&e.id)) {
                let args = e.body.args.iter().map(|e| tr.value(e, &env)).collect::<Res<Vec<Val>>>();
                let mut some = vec![];
                for s in sendings.iter_mut().filter(|s| s.alt == i && s.effect == e.body.effect) {
                    let Ok(args) = &args else { continue };
                    let same = Term::and(
                        args.iter().zip(&s.row).map(|(a, e)| same_value(&self.enc, a, &Val::Obj(self.enc.element(*e)))),
                    );
                    let when = Env { world: s.world, past: Past::Step(entry), ..env.clone() };
                    let holds = e
                        .body
                        .condition
                        .as_ref()
                        .map_or(Ok(Term::tru()), |c| tr.formula(c, &when))
                        .unwrap_or(set.unclear(depth));
                    let meets = Term::and([same, holds]);
                    some.push(Term::and([s.atom.clone(), meets.clone()]));
                    s.meets.push((n, meets));
                }
                all.push(Term::or(some));
            }
            self.must(&Term::implies(a.runs(), Term::and(all)))?;
        }

        let mut out =
            Node { entry, exit: at, alts, blocks, children, sendings, undo: None, meaning, forced: !due.is_empty() };
        let (relations, grew) = out.touched();
        let when = Term::or(
            out.alts
                .iter()
                .filter(|a| a.method.is_some_and(|x| !x.contract.calls.is_empty()))
                .map(|a| Term::and([a.on.clone(), a.refused.clone()])),
        );
        if !when.is_false() && (grew || !relations.is_empty()) {
            let when = self.enc.named(when);
            let end = at;
            let change = Change {
                born: if grew { Born::Some(vec![]) } else { Born::Nobody },
                rows: relations.iter().map(|r| (*r, vec![])).collect(),
                unseen: false,
            };
            out.exit = self.enc.changed(&format!("{path}.x"), entry, change);
            self.axioms(out.exit)?;
            for (t, back, on) in undone(&self.enc, entry, end, out.exit, &relations, grew) {
                self.must(&Term::iff(t, Term::ite(when.clone(), back, on)))?;
            }
            out.undo = Some(Undo { end, when, relations, grew });
        }
        if set.defined {
            for w in [out.entry, out.exit] {
                if let Ok(t) = self.is_defined(set, w, &set.givens.keys().copied().collect()) {
                    self.must(&t)?;
                }
            }
        }
        Ok(out)
    }

    /// From here `a` may refuse without having to, if `may`. With `first`, no earlier moment let it. With
    /// `surely` it does: whoever asks only for some legal outcome has one there, and need not look at
    /// what later calls answer.
    fn decline(&mut self, name: &str, a: &mut Alt<'m>, may: Term, first: bool, surely: bool) -> Result<(), Trouble> {
        if may.is_false() {
            return Ok(());
        }
        if surely {
            a.active = self.enc.named(Term::and([a.active.clone(), Term::not(may.clone())]));
            a.refused = Term::or([a.refused.clone(), may]);
            return Ok(());
        }
        let does = Term::bool_const(name);
        self.must(&Term::implies(does.clone(), may.clone()))?;
        if self.part == Part::Outcome {
            self.declined.push(does.clone());
        }
        a.active = self.enc.named(Term::and([a.active.clone(), Term::not(does.clone())]));
        a.refused = Term::or([a.refused.clone(), does.clone()]);
        a.declines.push(does);
        if first {
            a.may_decline = may;
        }
        Ok(())
    }

    /// Alternatives for an outer invocation or a call that nobody requires.
    fn open_alts(
        &mut self,
        set: &Setting<'m>,
        path: &str,
        entry: World,
        above: &[&[Alt<'m>]],
    ) -> Result<Vec<Alt<'m>>, Trouble> {
        let actors: Vec<Actor> = match above.last() {
            None => set.only.map_or_else(|| outer_actors(&self.auth), |id| vec![Actor::Method(id)]),
            Some(callers) => {
                let mut all: Vec<Actor> = vec![];
                for a in callers.iter() {
                    for t in self.auth.calls(a.actor).iter().filter_map(|c| target_actor(c.callee)) {
                        if !all.contains(&t) {
                            all.push(t);
                        }
                    }
                }
                all
            }
        };
        let mut alts = vec![];
        let mine = |a: &Actor| set.slice.as_ref().is_none_or(|s| s.has(*a));
        for (i, a) in actors.into_iter().filter(mine).enumerate() {
            if let Some(alt) = self.alt(set, &format!("{path}.{i}"), a, entry, above.len())? {
                alts.push(alt);
            }
        }
        let on: Vec<Term> = alts.iter().map(|a| a.on.clone()).collect();
        let one = exactly_one(&on);
        self.must(&if above.is_empty() { one } else { Term::or([one, Term::not(Term::or(on))]) })?;
        for a in &alts {
            let args: Vec<Val> =
                a.agent.object.iter().cloned().map(Val::Obj).chain(a.agent.args.iter().cloned()).collect();
            let tr = Translator::new(&self.enc);
            let site = Site {
                givens: &set.givens,
                now: entry,
                reading: set.reading(above.len().saturating_sub(1)),
                any_state: false,
                grown: None,
            };
            let may = match (above.split_last(), replay::target_of(a.actor)) {
                (_, None) => Term::tru(),
                (None, _) if set.only.is_some() => Term::tru(),
                (None, Some(t)) => {
                    allowed(&tr, &self.auth.possible(Actor::External, Verb::Invokes, t), &Agent::default(), &args, site)
                }
                (Some((callers, rest)), Some(t)) => {
                    Term::or(callers.iter().map(|c| {
                        let d = self.auth.possible(c.actor, Verb::Invokes, t);
                        let limits = self.limits(&tr, rest, c.actor, Verb::Invokes, t, &args, site);
                        // Whoever has required calls stops at the first refusal.
                        let goes_on = if c.method.is_some_and(|x| !x.contract.calls.is_empty()) {
                            Term::not(a.refused.clone())
                        } else {
                            Term::tru()
                        };
                        let own = std::slice::from_ref(c);
                        let in_time = self.in_time(set, &[own], c.actor, Verb::Invokes, t, &args, site);
                        Term::and([c.active.clone(), allowed(&tr, &d, &c.agent, &args, site), limits, in_time, goes_on])
                    }))
                }
            };
            self.must(&Term::implies(a.on.clone(), may))?;
            let again = self.enters_again(set, above, a.method, a.agent.object.as_ref());
            if !again.is_false() {
                self.must(&Term::not(Term::and([a.on.clone(), again])))?;
            }
        }
        Ok(alts)
    }

    /// Whether the method runs already in one of the invocations above (D61). Where nothing that is
    /// possible may be left out, a method of an undeclared type counts as one of its own: it may be an
    /// override that nobody has written down.
    fn enters_again(
        &self,
        set: &Setting<'m>,
        above: &[&[Alt<'m>]],
        x: Option<&'m Method>,
        object: Option<&Obj>,
    ) -> Term {
        let Some(x) = x else { return Term::bool(false) };
        let open = |o: &Obj| {
            let classes = receiver_classes(&self.enc, x).map_or(vec![], |(_, all)| all);
            let unknown: Vec<Class> = classes.into_iter().filter(|c| matches!(c, Class::Unknown(_))).collect();
            self.enc.in_classes(o, &unknown)
        };
        let generous = matches!(set.reading(above.len().saturating_sub(1)), Reading::Possible);
        Term::or(above.iter().flat_map(|alts| alts.iter()).filter_map(|a| {
            let y = a.method.filter(|y| y.declaration == x.declaration)?;
            let same = match (object, &a.agent.object) {
                (Some(o), Some(p)) => {
                    let same = same_value(&self.enc, &Val::Obj(o.clone()), &Val::Obj(p.clone()));
                    if x.is_abstract || y.is_abstract {
                        same
                    } else if generous {
                        Term::or([same, Term::not(Term::or([open(o), open(p)]))])
                    } else {
                        Term::tru()
                    }
                }
                _ => Term::tru(),
            };
            Some(Term::and([a.on.clone(), same]))
        }))
    }

    /// Alternatives for required calls: who runs follows from the receiver.
    #[allow(clippy::too_many_arguments)]
    fn due_alts(
        &mut self,
        set: &Setting<'m>,
        path: &str,
        entry: World,
        above: &[&[Alt<'m>]],
        due: &[Due],
        meaning: &mut Vec<(Term, Term)>,
    ) -> Result<Vec<Alt<'m>>, Trouble> {
        let (callers, rest) = above.split_last().expect("a caller");
        let mut alts = vec![];
        for d in due {
            for id in self.auth.dispatch(d.call) {
                let x = set.m.method(id);
                if let Err(why) = executable(&self.auth, x) {
                    self.left_out.insert(format!("{} ({why})", x.path));
                    continue;
                }
                let mut when = vec![d.when.clone()];
                if let (Some((_, classes)), Some(o)) = (receiver_classes(&self.enc, x), &d.receiver) {
                    when.push(self.enc.in_classes(o, &classes));
                    when.push(self.enc.live(entry, o));
                }
                when.extend(d.args.iter().filter_map(|a| {
                    if let Val::Obj(o) = a {
                        Some(self.enc.live(entry, o))
                    } else {
                        None
                    }
                }));
                let when = Term::and(when);
                if when.is_false() {
                    continue;
                }
                let name = format!("{path}.{}", alts.len());
                let on = Term::bool_const(format!("on:{name}"));
                let object = if matches!(x.receiver, Receiver::Instance(_)) { d.receiver.clone() } else { None };
                let agent = Agent { object, args: d.args.clone(), entry: Some(entry) };
                let Some(mut alt) = self.method_alt(set, &name, x, on.clone(), agent, entry, above.len())? else {
                    continue;
                };
                self.must(&Term::iff(on.clone(), when.clone()))?;
                meaning.push((on.clone(), when));
                alt.caller = Some(d.caller);
                // Whether the caller may make this call is its own affair.
                let c = &callers[d.caller];
                let args: Vec<Val> =
                    alt.agent.object.iter().cloned().map(Val::Obj).chain(alt.agent.args.iter().cloned()).collect();
                let tr = Translator::new(&self.enc);
                let site = Site {
                    givens: &set.givens,
                    now: entry,
                    reading: set.reading(rest.len()),
                    any_state: false,
                    grown: None,
                };
                let may = allowed(
                    &tr,
                    &self.auth.possible(c.actor, Verb::Invokes, Target::Method(id)),
                    &c.agent,
                    &args,
                    site,
                );
                let limits = self.limits(&tr, rest, c.actor, Verb::Invokes, Target::Method(id), &args, site);
                let own = std::slice::from_ref(c);
                let in_time = self.in_time(set, &[own], c.actor, Verb::Invokes, Target::Method(id), &args, site);
                let first = Term::not(self.enters_again(set, above, Some(x), alt.agent.object.as_ref()));
                let part =
                    std::mem::replace(&mut self.part, if rest.is_empty() { Part::Finish } else { Part::Outcome });
                self.must(&Term::implies(on, Term::and([may, limits, in_time, first])))?;
                self.part = part;
                alts.push(alt);
            }
        }
        Ok(alts)
    }

    /// What everyone in `above` lets `doer`, who runs beneath, do.
    #[allow(clippy::too_many_arguments)]
    fn limits(
        &self,
        tr: &Translator,
        above: &[&[Alt<'m>]],
        doer: Actor,
        verb: Verb,
        target: Target,
        args: &[Val],
        site: Site,
    ) -> Term {
        let mut all = vec![];
        for a in above.iter().flat_map(|alts| alts.iter()) {
            let Actor::Method(id) = a.actor else { continue };
            let d = self.auth.beneath(id, doer, verb, target);
            if !d.is_always() {
                all.push(Term::implies(a.on.clone(), allowed(tr, &d, &a.agent, args, site)));
            }
        }
        Term::and(all)
    }

    /// Every `only while` of these invocations that selects an attempt by `doer` holds now.
    #[allow(clippy::too_many_arguments)]
    fn in_time(
        &self,
        set: &Setting<'m>,
        by: &[&[Alt<'m>]],
        doer: Actor,
        verb: Verb,
        target: Target,
        args: &[Val],
        site: Site,
    ) -> Term {
        let tr = Translator::new(&self.enc);
        let mut all = vec![];
        for a in by.iter().flat_map(|alts| alts.iter()) {
            let Actor::Method(id) = a.actor else { continue };
            let own = in_time(&tr, &self.auth, id, &a.agent, doer, verb, target, args, site);
            let own = own.into_iter().filter(|(c, _)| !set.off.contains(c)).map(|(_, t)| t);
            all.extend(own.map(|t| Term::implies(a.on.clone(), t)));
        }
        Term::and(all)
    }

    fn alt(
        &mut self,
        set: &Setting<'m>,
        name: &str,
        actor: Actor,
        entry: World,
        depth: usize,
    ) -> Result<Option<Alt<'m>>, Trouble> {
        let on = Term::bool_const(format!("on:{name}"));
        let mut agent = Agent { entry: Some(entry), ..Agent::default() };
        let mut must = vec![];
        let mut out = None;
        match actor {
            Actor::External => {}
            Actor::Unknown(o) => {
                if let Some(t) = unknown_receiver(set.m, o) {
                    let (x, is) = self.enc.pick(&format!("{name}.self"), &Ty::Named(t), true);
                    let live = Bounded::options(&x)
                        .into_iter()
                        .map(|(c, e)| Term::implies(c, self.enc.live(entry, &self.enc.element(e))));
                    must.push(Term::and(live.collect::<Vec<_>>()));
                    must.push(is);
                    agent.object = Some(x);
                }
            }
            Actor::Method(id) => {
                let x = set.m.method(id);
                if let Err(why) = executable(&self.auth, x) {
                    self.left_out.insert(format!("{} ({why})", x.path));
                    return Ok(None);
                }
                if let Some((t, classes)) = receiver_classes(&self.enc, x) {
                    let (o, is) = self.enc.constant(&format!("{name}.self"), &Ty::Named(t), entry);
                    must.push(Term::and([is, self.enc.in_classes(&o, &classes)]));
                    agent.object = Some(o);
                }
                for (i, p) in x.params.iter().enumerate() {
                    let name = format!("{name}.arg{i}");
                    let (value, is) = match &set.m.var(*p).ty {
                        Ty::Set(elem) => {
                            let (s, t) = self.enc.set_constant(&name, elem, entry);
                            (Val::Set(s), t)
                        }
                        ty => {
                            let (o, t) = self.enc.constant(&name, ty, entry);
                            (Val::Obj(o), t)
                        }
                    };
                    must.push(is);
                    agent.args.push(value);
                }
                match self.method_alt(set, name, x, on.clone(), agent.clone(), entry, depth)? {
                    None => return Ok(None),
                    found => out = found,
                }
            }
        }
        self.must(&Term::implies(on.clone(), Term::and(must)))?;
        Ok(Some(out.unwrap_or(Alt {
            actor,
            method: None,
            on: on.clone(),
            agent,
            result: None,
            refused: Term::fals(),
            guard: Term::fals(),
            accepts: Term::fals(),
            owed: Term::fals(),
            may_decline: Term::fals(),
            declines: vec![],
            active: on,
            frame: None,
            one_result: Term::tru(),
            caller: None,
            answers: Answers::new(),
        })))
    }

    /// A method running for `agent`. `None` if part of its contract cannot be expressed.
    #[allow(clippy::too_many_arguments)]
    fn method_alt(
        &mut self,
        set: &Setting<'m>,
        name: &str,
        x: &'m Method,
        on: Term,
        agent: Agent,
        entry: World,
        depth: usize,
    ) -> Result<Option<Alt<'m>>, Trouble> {
        let m = set.m;
        let actor = Actor::Method(x.id);
        let mut one_result = Term::tru();
        let result = match x.result.map(|r| &m.var(r).ty) {
            // Which elements are live at the exit is checked there.
            Some(Ty::Set(elem)) => Some(Val::Set(self.enc.set_constant(&format!("{name}.result"), elem, entry).0)),
            Some(ty) => {
                let (o, is) = self.enc.pick(&format!("{name}.result"), ty, false);
                one_result = is;
                Some(Val::Obj(o))
            }
            None => None,
        };
        let tr = Translator::new(&self.enc);
        // Whatever the calls answer, only whether the clauses can be expressed matters here.
        let any: Answers = x
            .contract
            .calls
            .iter()
            .filter_map(|c| c.body.binding)
            .map(|v| (v, self.enc.one_of(&[], &m.var(v).ty)))
            .collect();
        let nothing = Return { alts: &[], sendings: &[], children: &[] };
        let off = |id: &str| set.off.contains(id);
        let s = summary_at(&tr, x, &agent, result.as_ref(), &any, entry, entry, &set.givens, &off, &nothing);
        if !s.omitted.is_empty() {
            self.left_out.insert(format!("{} (clauses that cannot be expressed: {})", x.path, s.omitted.join(", ")));
            return Ok(None);
        }
        let refused = self.enc.named(Term::or(s.guards.into_iter().map(|g| g.term)));
        let accepts = self.enc.named(Term::or(s.accepts.into_iter().map(|g| g.term)));
        let places = if set.is_loose(depth) { Some(tree_reach(&self.auth, actor)) } else { self.auth.frame(x.id) };
        let frame = places.map(|places| {
            let site =
                Site { givens: &set.givens, now: entry, reading: set.reading(depth), any_state: false, grown: None };
            pinned(&tr, &places, Some(x), &agent, result.as_ref(), site)
        });
        let active = Term::and([on.clone(), Term::not(refused.clone())]);
        Ok(Some(Alt {
            actor,
            method: Some(x),
            on,
            agent,
            result,
            guard: refused.clone(),
            owed: accepts.clone(),
            accepts,
            may_decline: Term::fals(),
            declines: vec![],
            refused,
            active,
            frame,
            one_result,
            caller: None,
            answers: Answers::new(),
        }))
    }

    /// Effects that calls by `a`, which it does not have to make, may deliver.
    fn further_effects(&self, a: Actor) -> BTreeSet<EffectId> {
        let of = |c| {
            let all = self.auth.effects(c).into_iter();
            all.filter_map(|p| if let PlaceKind::Effect(e) = p.kind { Some(e) } else { None }).collect::<BTreeSet<_>>()
        };
        let callees = self.auth.calls(a).into_iter().filter_map(|c| target_actor(c.callee));
        let own = of(a);
        callees.flat_map(of).filter(|e| own.contains(e)).collect()
    }

    /// Attempts of effects around the writes of one block.
    fn sendings(
        &mut self,
        set: &Setting<'m>,
        path: &str,
        b: &Block,
        block: usize,
        stack: &[&[Alt<'m>]],
    ) -> Result<Vec<Sending>, Trouble> {
        let (own, above) = stack.split_last().expect("the running invocation");
        let mut out = vec![];
        if set.is_loose(above.len()) {
            // One more delivery cannot break what those above promise unless they promise silence.
            let promises = above.iter().flat_map(|a| a.iter()).filter_map(|a| a.method).flat_map(promised);
            let all = set.constraints.iter().map(|c| &c.formula).chain(promises.flat_map(not_only_asked));
            let read = delivered_effects(set.m, all);
            let below = own.iter().flat_map(|a| self.further_effects(a.actor)).collect::<BTreeSet<_>>();
            self.unseen.extend(read.intersection(&below));
        }
        let asked = guaranteed_effects(set.m);
        let places = if b.before == b.after { vec![(b.after, true)] } else { vec![(b.before, false), (b.after, true)] };
        for (world, late) in places {
            for (alt, a) in own.iter().enumerate() {
                for effect in self.effects.clone() {
                    let d = self.auth.possible(a.actor, Verb::Generates, Target::Effect(effect));
                    if d.is_never() {
                        continue;
                    }
                    let types: Vec<Ty> = set.m.effect(effect).params.iter().map(|p| set.m.var(*p).ty.clone()).collect();
                    if !types.iter().all(|t| matches!(t, Ty::Named(_))) {
                        continue;
                    }
                    for row in self.enc.tuples(&types) {
                        let atom = Term::bool_const(format!("send:{path}:{}", out.len()));
                        let xs: Vec<Obj> = row.iter().map(|e| self.enc.element(*e)).collect();
                        let live = Term::and(xs.iter().map(|x| self.enc.live(world, x)));
                        let args: Vec<Val> = xs.into_iter().map(Val::Obj).collect();
                        let tr = Translator::new(&self.enc);
                        let site = Site {
                            givens: &set.givens,
                            now: world,
                            reading: set.reading(above.len()),
                            any_state: false,
                            grown: None,
                        };
                        let limits =
                            self.limits(&tr, above, a.actor, Verb::Generates, Target::Effect(effect), &args, site);
                        // The moments of a loose reading are enough for what is promised one by one, not
                        // for whatever a formula may ask for.
                        let in_time = if set.is_loose(above.len()) && asked.contains(&effect) {
                            Term::tru()
                        } else {
                            self.in_time(set, stack, a.actor, Verb::Generates, Target::Effect(effect), &args, site)
                        };
                        let may = self.enc.named(Term::and([
                            a.active.clone(),
                            live,
                            allowed(&tr, &d, &a.agent, &args, site),
                            limits,
                            in_time,
                        ]));
                        out.push(Sending { atom, alt, effect, row, world, block, late, may, meets: vec![] });
                    }
                }
            }
        }
        for s in &out {
            self.must(&Term::implies(s.atom.clone(), s.may.clone()))?;
        }
        Ok(out)
    }

    /// Every frame on the stack lists the place.
    fn framed(&self, stack: &[&[Alt]], kind: PlaceKind, args: &[Obj]) -> Term {
        let mut all = vec![];
        for a in stack.iter().flat_map(|alts| alts.iter()) {
            let Some(f) = &a.frame else { continue };
            let fits = match kind {
                PlaceKind::Relation(r) => Term::or(f.rows.get(&r).into_iter().flatten().map(|row| {
                    Term::and(row.iter().zip(args).filter_map(|(p, x)| Some(self.enc.same(p.as_ref()?, x))))
                })),
                PlaceKind::New(t) => Term::or(
                    f.born
                        .iter()
                        .filter(|(u, _)| *u == t)
                        .map(|(_, o)| o.as_ref().map_or(Term::tru(), |o| self.enc.same(o, &args[0]))),
                ),
                PlaceKind::Effect(_) => Term::tru(),
            };
            all.push(Term::implies(a.on.clone(), fits));
        }
        Term::and(all)
    }

    fn block(&mut self, set: &Setting<'m>, path: &str, before: World, stack: &[&[Alt<'m>]]) -> Result<Block, Trouble> {
        let (own, above) = stack.split_last().expect("the running invocation");
        let loose = set.is_loose(above.len());
        let site =
            |now| Site { givens: &set.givens, now, reading: set.reading(above.len()), any_state: false, grown: None };
        type Rights<'x, 'm> = BTreeMap<PlaceKind, Vec<(&'x Alt<'m>, Decision)>>;
        let (mut creates, mut writes): (Rights, Rights) = (BTreeMap::new(), BTreeMap::new());
        for a in own.iter() {
            let frame = |kind: PlaceKind| match (&a.frame, kind) {
                (None, _) => true,
                (Some(f), PlaceKind::Relation(r)) => f.rows.contains_key(&r),
                (Some(f), PlaceKind::New(t)) => f.born.iter().any(|(u, _)| *u == t),
                _ => false,
            };
            // Whoever can do one thing only and call nobody does it in the entry world or not at all, so the
            // permission for it can be read there.
            let single = a.frame.as_ref().is_some_and(|f| f.rows.is_empty() && matches!(&f.born[..], [(_, Some(_))]))
                && self.auth.calls(a.actor).is_empty();
            if loose && !single {
                for p in tree_reach(&self.auth, a.actor) {
                    let rights = if matches!(p.kind, PlaceKind::New(_)) { &mut creates } else { &mut writes };
                    rights.entry(p.kind).or_default().push((a, Decision::Always));
                }
                // An implementation that nobody has declared may realize what is abstract here with an attribute (D61).
                if !matches!(a.actor, Actor::External) {
                    let frame = a.method.and_then(|x| self.auth.frame(x.id));
                    for r in set.m.relations.iter().filter(|r| self.enc.layout().is_left_open(r.id)) {
                        let kind = PlaceKind::Relation(r.id);
                        if frame.as_ref().is_none_or(|f| f.iter().any(|p| p.kind == kind)) {
                            writes.entry(kind).or_default().push((a, Decision::Always));
                        }
                    }
                }
                continue;
            }
            for d in self.auth.creates(a.actor).into_iter().filter(|d| frame(d.place.kind)) {
                creates.entry(d.place.kind).or_default().push((a, d.decision));
            }
            for d in self.auth.changes(a.actor).into_iter().filter(|d| frame(d.place.kind)) {
                writes.entry(d.place.kind).or_default().push((a, d.decision));
            }
        }

        if let Some(slice) = &set.slice {
            writes.retain(|k, _| if let PlaceKind::Relation(r) = k { slice.reads(*r) } else { true });
        }

        // Introductions.
        let (mut grown, mut births, mut facts) = (before, vec![], vec![]);
        let (mut initial, mut rights, mut meaning) = (vec![], vec![], vec![]);
        if !creates.is_empty() {
            let layout = self.enc.layout();
            let new: BTreeSet<Class> = creates
                .keys()
                .filter_map(|k| if let PlaceKind::New(t) = k { Some(*t) } else { None })
                .flat_map(|t| born_classes(&self.enc, t))
                .collect();
            let mentions = |r: &&Relation| {
                r.params.iter().any(|p| {
                    crate::translate::entity_type(set.m, p)
                        .is_some_and(|t| layout.classes(t).iter().any(|c| new.contains(c)))
                })
            };
            let changed: Vec<RelId> = set
                .m
                .relations
                .iter()
                .filter(|r| self.auth.is_changeable(r.id))
                .filter(mentions)
                .map(|r| r.id)
                .collect();
            let rows = changed.iter().map(|r| (*r, vec![])).collect();
            grown = self.enc.changed(
                &format!("{path}.g"),
                before,
                Change { born: Born::Some(vec![]), rows, unseen: false },
            );
            for e in self.enc.all_slots() {
                let Elem::Object(class, _) = e else { continue };
                let x = self.enc.element(e);
                let born = Term::and([self.enc.live(grown, &x), Term::not(self.enc.live(before, &x))]);
                if born.is_false() {
                    continue;
                }
                let atom = Term::bool_const(format!("born:{path}:{}", births.len()));
                let kind = PlaceKind::New(class.ty());
                let tr = Translator::new(&self.enc);
                let args = [Val::Obj(x.clone())];
                let site = Site { grown: Some(grown), ..site(before) };
                let limits = |a: &Alt| {
                    if loose {
                        Term::tru()
                    } else {
                        self.limits(&tr, above, a.actor, Verb::Creates, Target::New(class.ty()), &args, site)
                    }
                };
                let who = creates
                    .get(&kind)
                    .into_iter()
                    .flatten()
                    .map(|(a, d)| Term::and([a.active.clone(), allowed(&tr, d, &a.agent, &args, site), limits(a)]));
                let who = Term::or(who.collect::<Vec<_>>());
                if new.contains(&class) {
                    facts.push(Term::implies(
                        born.clone(),
                        Term::and([who, self.framed(stack, kind, std::slice::from_ref(&x))]),
                    ));
                    facts.push(Term::iff(atom.clone(), born.clone()));
                    meaning.push((atom.clone(), born));
                    births.push((atom, e));
                } else {
                    facts.push(Term::not(born));
                }
            }
            initial = changed.clone();
            for r in changed {
                let relation = set.m.relation(r);
                for row in self.enc.rows(r) {
                    let xs: Vec<Obj> = row.iter().map(|e| self.enc.element(*e)).collect();
                    let (was, is) = (self.enc.tuple(r, before, &xs), self.enc.tuple(r, grown, &xs));
                    let is_born =
                        |e: &Elem| births.iter().find(|(_, x)| x == e).map_or(Term::fals(), |(t, _)| t.clone());
                    let any = Term::or(row.iter().map(is_born));
                    let dead = Term::not(Term::and(xs.iter().map(|x| self.enc.live(grown, x))));
                    // The receiver came last, so its own rows are its to choose.
                    let free = match relation.scope {
                        RelationScope::Instance => {
                            let later = row[1..].iter().filter(|e| **e > row[0] && !loose).map(is_born);
                            Term::and([is_born(&row[0]), Term::not(Term::or(later.collect::<Vec<_>>()))])
                        }
                        _ => Term::fals(),
                    };
                    facts.push(Term::ite(
                        any,
                        Term::or([free, Term::not(is.clone())]),
                        Term::or([dead, Term::iff(was, is)]),
                    ));
                }
            }
        }

        // Writes.
        let mut after = grown;
        let mut changes = vec![];
        if !writes.is_empty() {
            let rows = writes
                .keys()
                .filter_map(|k| if let PlaceKind::Relation(r) = k { Some((*r, vec![])) } else { None })
                .collect();
            after = self.enc.changed(&format!("{path}.w"), grown, Change { born: Born::Nobody, rows, unseen: false });
            for (kind, who) in &writes {
                let PlaceKind::Relation(r) = *kind else { continue };
                for row in self.enc.rows(r) {
                    let xs: Vec<Obj> = row.iter().map(|e| self.enc.element(*e)).collect();
                    let changed = Term::not(Term::iff(self.enc.tuple(r, grown, &xs), self.enc.tuple(r, after, &xs)));
                    let args: Vec<Val> = xs.iter().cloned().map(Val::Obj).collect();
                    let tr = Translator::new(&self.enc);
                    // Nobody above can forbid a change. What bounds it is their frames.
                    let who =
                        Term::or(who.iter().map(|(a, d)| {
                            Term::and([a.active.clone(), allowed(&tr, d, &a.agent, &args, site(grown))])
                        }));
                    let live = Term::and(xs.iter().map(|x| self.enc.live(grown, x)));
                    let atom = Term::bool_const(format!("write:{path}:{}:{}", r.index(), changes.len()));
                    let may = Term::and([live, who, self.framed(stack, *kind, &xs)]);
                    facts.push(Term::iff(atom.clone(), changed.clone()));
                    facts.push(Term::implies(atom.clone(), may.clone()));
                    meaning.push((atom.clone(), changed));
                    rights.push(may);
                    changes.push((atom, r, row));
                }
            }
        }
        if grown != before {
            self.axioms(grown)?;
        }
        for t in facts {
            self.must(&t)?;
        }
        Ok(Block { before, grown, after, births, writes: changes, initial, rights, meaning })
    }

    // ---- Reading ----

    /// A history of `k` steps with everything in `wanted`, as the actions to replay. Making it small
    /// takes many queries, and is for histories that somebody reads.
    fn find(&mut self, k: usize, wanted: &[Term], small: bool, deadline: Instant) -> Result<Sought, Trouble> {
        self.session.push()?;
        let out = undecided(self.found(k, wanted, small, deadline), Sought::Unknown);
        self.session.pop()?;
        out
    }

    fn found(&mut self, k: usize, wanted: &[Term], small: bool, deadline: Instant) -> Result<Sought, Trouble> {
        let phase = profile::span("history: query");
        for t in wanted {
            self.session.assert(t)?;
        }
        match self.session.check(&|_| false, &[])? {
            Answer::Unsat => return Ok(Sought::Nothing),
            Answer::Unknown(why) => return Ok(Sought::Unknown(why)),
            Answer::Sat => {}
        }
        drop(phase);
        if small {
            if let Some(lost) = self.shrink(k, deadline)? {
                return Ok(lost);
            }
        }
        let start = self.enc.extract(&mut self.session, self.worlds[0])?;
        let mut steps = vec![];
        for i in 0..k {
            let step = read(&self.enc, &mut self.session, &self.steps[i])?.expect("some alternative is chosen");
            steps.push(step.simplified());
        }
        Ok(Sought::Found(start, steps))
    }

    /// Fix a model with little in it. Returns something only if that failed.
    fn shrink(&mut self, k: usize, deadline: Instant) -> Result<Option<Sought>, Trouble> {
        let _phase = profile::span("history: make small");
        let last = self.world(k);
        for (n, unknown) in [(0, false), (1, false), (1, true), (2, false), (2, true)] {
            let limit = self.enc.at_most(last, n, unknown);
            if self.session.check(&|_| false, &limit)? == Answer::Sat {
                limit.iter().try_for_each(|t| self.session.assert(t))?;
                break;
            }
        }
        if self.session.check(&|_| false, &[])? != Answer::Sat {
            return Ok(Some(Sought::Unknown("a smaller history was lost".into())));
        }
        // Drop what is not needed, one thing at a time: undeclared and external actors, objects,
        // actions, facts of the start.
        let mut open = self.costs(k);
        loop {
            // The model at hand has everything that is fixed so far. What it does without stays out.
            let values = self.session.truth(&open)?;
            let (on, off): (Vec<_>, Vec<_>) = open.into_iter().zip(values).partition(|(_, v)| *v == Some(true));
            for (t, _) in off.into_iter().filter(|(_, v)| *v == Some(false)) {
                self.session.assert(&Term::not(t))?;
            }
            open = on.into_iter().map(|(t, _)| t).collect();
            let mut smaller = false;
            while !open.is_empty() && room::now() < deadline {
                // If it can go, the model at hand is without it, and the next round fixes that.
                let without = open[0].clone();
                if self.session.check(&|_| false, &[Term::not(without)])? == Answer::Sat {
                    smaller = true;
                    break;
                }
                open.remove(0);
            }
            if !smaller {
                break;
            }
        }
        if self.session.check(&|_| false, &[])? != Answer::Sat {
            return Ok(Some(Sought::Unknown("a smaller history was lost".into())));
        }
        Ok(None)
    }

    /// A `k`-th world of a history with everything in `wanted`, as near to `to` as no single fact more
    /// can agree with it, and in what it differs.
    fn nearest(
        &mut self,
        k: usize,
        wanted: &[Term],
        to: Option<&WorldValue>,
        deadline: Instant,
    ) -> Result<Option<(WorldValue, Vec<(Fact, bool)>)>, Trouble> {
        self.session.push()?;
        let out = undecided(self.nearest_of(k, wanted, to, deadline), |_| None);
        self.session.pop()?;
        out
    }

    fn nearest_of(
        &mut self,
        k: usize,
        wanted: &[Term],
        to: Option<&WorldValue>,
        deadline: Instant,
    ) -> Result<Option<(WorldValue, Vec<(Fact, bool)>)>, Trouble> {
        wanted.iter().try_for_each(|t| self.session.assert(t))?;
        let w = self.world(k);
        let mut differ = vec![];
        // Each with a name for its agreeing, as questions can only be asked about constants.
        let mut open: Vec<((Fact, bool), Term)> = vec![];
        for (i, (f, v)) in to.into_iter().flat_map(|w| Fact::all_of(&self.enc, w)).enumerate() {
            let agrees = literal(f.at(&self.enc, w), v);
            if !agrees.is_true() {
                let name = Term::bool_const(format!("agrees:{i}"));
                self.session.assert(&Term::iff(name.clone(), agrees))?;
                open.push(((f, v), name));
            }
        }
        if self.session.check(&|_| false, &[])? != Answer::Sat {
            return Ok(None);
        }
        loop {
            // What agrees in the model at hand stays.
            let names: Vec<Term> = open.iter().map(|(_, t)| t.clone()).collect();
            let values = self.session.truth(&names)?;
            let mut rest = vec![];
            for (one, v) in open.into_iter().zip(values) {
                if v == Some(true) {
                    self.session.assert(&one.1)?;
                } else {
                    rest.push(one);
                }
            }
            open = rest;
            let mut nearer = false;
            while !open.is_empty() {
                if room::now() > deadline {
                    return Ok(None);
                }
                if self.session.check(&|_| false, std::slice::from_ref(&open[0].1))? == Answer::Sat {
                    nearer = true;
                    break;
                }
                let ((f, v), _) = open.remove(0);
                differ.push((f, !v));
            }
            if !nearer {
                break;
            }
        }
        if self.session.check(&|_| false, &[])? != Answer::Sat {
            return Ok(None);
        }
        Ok(Some((self.enc.extract(&mut self.session, w)?, differ)))
    }

    fn costs(&self, k: usize) -> Vec<Term> {
        fn go(n: &Node, who: &mut Vec<Term>, what: &mut Vec<Term>) {
            who.extend(n.alts.iter().filter(|a| a.method.is_none()).map(|a| a.on.clone()));
            for b in &n.blocks {
                what.extend(b.births.iter().map(|x| x.0.clone()));
                what.extend(b.writes.iter().map(|x| x.0.clone()));
            }
            what.extend(n.sendings.iter().map(|s| s.atom.clone()));
            for c in &n.children {
                if !c.forced {
                    what.extend(c.alts.iter().map(|a| a.on.clone()));
                }
                go(c, who, what);
            }
        }
        let (mut who, mut what) = (vec![], vec![]);
        self.steps[..k].iter().for_each(|n| go(n, &mut who, &mut what));
        let slots: Vec<Term> = self
            .enc
            .all_slots()
            .into_iter()
            .rev()
            .map(|e| self.enc.live(self.worlds[0], &self.enc.element(e)))
            .filter(|t| !t.is_true() && !t.is_false())
            .collect();
        let mut facts = vec![];
        for r in self.auth.model().relations.iter().filter(|r| !matches!(r.definition, Definition::Derived(_))) {
            for row in self.enc.rows(r.id) {
                let xs: Vec<Obj> = row.iter().map(|e| self.enc.element(*e)).collect();
                facts.push(self.enc.tuple(r.id, self.worlds[0], &xs));
            }
        }
        [who, what, slots, facts].concat()
    }

    /// These singular bindings have a unique match in `w`, whoever they belong to.
    fn is_defined(&self, set: &Setting, w: World, which: &BTreeSet<GivenId>) -> Res<Term> {
        let own = set.m.claims.iter().filter(|c| matches!(c.scope, ClaimScope::Given(g) if which.contains(&g)));
        let tr = Translator::new(&self.enc);
        Ok(Term::and(own.map(|c| tr.claim(c, &Env::new(w, Past::None, &set.givens))).collect::<Res<Vec<_>>>()?))
    }

    /// Some successful invocation of one of `methods` in step `k` makes the clause false. With
    /// `defined`, the clause has a value there. Otherwise what is read from a missing match is false.
    pub fn some_visit(
        &self,
        set: &Setting,
        k: usize,
        methods: &[MethodId],
        goal: Option<&str>,
        defined: bool,
    ) -> Res<Term> {
        fn go(
            h: &History,
            set: &Setting,
            n: &Node,
            methods: &[MethodId],
            goal: Option<&str>,
            defined: bool,
            out: &mut Vec<Term>,
        ) -> Res<()> {
            for a in &n.alts {
                let Some(x) = a.method.filter(|x| methods.contains(&x.id)) else { continue };
                let sent = Return::of(n);
                let past = Past::Step(n.entry);
                let mut env = Env { occurrences: &sent, ..Env::new(n.exit, past, &set.givens) };
                bind(Some(x), &a.agent, &mut env);
                env.vars.extend(a.answers.clone());
                if let (Some(v), Some(r)) = (x.result, &a.result) {
                    env.vars.insert(v, r.clone());
                }
                let wrong = match goal {
                    Some(id) => {
                        let body = &crate::steps::own_goal(x, id).body;
                        let mut all = vec![Term::not(Translator::new(&h.enc).formula(body, &env)?)];
                        let read = givens_of(set.m, body);
                        if defined && !read.is_empty() {
                            all.push(h.is_defined(set, n.entry, &read)?);
                            all.push(h.is_defined(set, n.exit, &read)?);
                        }
                        Term::and(all)
                    }
                    None => Term::tru(),
                };
                out.push(Term::and([a.runs(), wrong]));
            }
            n.children.iter().try_for_each(|c| go(h, set, c, methods, goal, defined, out))
        }
        let mut out = vec![];
        go(self, set, &self.steps[k - 1], methods, goal, defined, &mut out)?;
        Ok(Term::or(out))
    }

    /// The outside caller has a success of this method in the `k`-th step, and not of something that
    /// calls it.
    pub fn outer_success(&self, k: usize, x: MethodId) -> Term {
        let own = |n: &Node| {
            Term::or(n.alts.iter().filter(|a| a.method.is_some_and(|y| y.id == x)).map(Alt::runs).collect::<Vec<_>>())
        };
        Term::or(self.steps[k - 1].outer().into_iter().map(|(on, n)| Term::and([on, own(n)])).collect::<Vec<_>>())
    }

    /// There is something in the `k`-th world on which the method can be invoked.
    pub fn enters(&self, k: usize, x: &Method) -> Term {
        let w = self.world(k);
        let some = |d: &Domain| {
            self.enc.each(pudding_smt::Quantifier::Exists, d, w, &mut |_| Ok(Term::tru())).expect("infallible body")
        };
        let own = receiver_classes(&self.enc, x).map(|(t, classes)| some(&Domain::Classes(t, classes)));
        let types = x.params.iter().map(|p| &self.auth.model().var(*p).ty).filter(|t| matches!(t, Ty::Named(_)));
        Term::and(own.into_iter().chain(types.map(|t| some(&Domain::Type(t.clone())))).collect::<Vec<_>>())
    }

    /// The first `k` steps use nothing that nobody declared: no unknown method runs, and no object
    /// has an unknown type.
    pub fn is_declared(&self, k: usize) -> Term {
        fn go(n: &Node, out: &mut Vec<Term>) {
            out.extend(n.alts.iter().filter(|a| matches!(a.actor, Actor::Unknown(_))).map(|a| Term::not(a.on.clone())));
            n.children.iter().for_each(|c| go(c, out));
        }
        let mut all = vec![];
        self.steps[..k].iter().for_each(|n| go(n, &mut all));
        // Nobody disappears, so the last world tells.
        let w = self.world(k);
        let unknown = self.enc.all_slots().into_iter().filter(|e| matches!(e, Elem::Object(Class::Unknown(_), _)));
        all.extend(unknown.map(|e| Term::not(self.enc.live(w, &self.enc.element(e)))));
        Term::and(all)
    }

    /// Every step so far is an invocation of a declared action that owes a success at its entry. Only
    /// such steps are taken whatever the implementation is.
    pub(crate) fn is_owed(&self) -> Term {
        Term::and(self.steps.iter().map(|n| Term::or(n.alts.iter().map(|a| Term::and([a.on.clone(), a.owed.clone()])))))
    }

    /// The steps so far are invocations of these methods, in this order.
    pub(crate) fn runs(&self, of: &[MethodId]) -> Term {
        if of.len() != self.steps.len() {
            return Term::fals();
        }
        Term::and(
            self.steps
                .iter()
                .zip(of)
                .map(|(n, id)| Term::or(n.alts.iter().filter(|a| a.actor == Actor::Method(*id)).map(|a| a.on.clone()))),
        )
    }

    pub fn checks(&self) -> usize {
        self.session.checks
    }

    // ---- For feasibility ----

    /// Everything asserted, by whose choice it is.
    pub(crate) fn log(&self) -> &[(Part, Term)] {
        &self.log
    }

    pub(crate) fn step(&self, k: usize) -> &Node<'m> {
        &self.steps[k - 1]
    }

    pub(crate) fn session(&mut self) -> &mut Session {
        &mut self.session
    }

    /// The encoding as well, for questions about it.
    pub(crate) fn parts(&mut self) -> (&Bounded<'m>, &mut Session) {
        (&self.enc, &mut self.session)
    }
}

/// Nothing happens.
fn idle(w: World) -> Block {
    Block {
        before: w,
        grown: w,
        after: w,
        births: vec![],
        writes: vec![],
        initial: vec![],
        rights: vec![],
        meaning: vec![],
    }
}

/// Each fact at an exit that a refusal may undo, with its values at entry and end.
pub(crate) fn undone(
    enc: &Bounded,
    entry: World,
    end: World,
    exit: World,
    relations: &BTreeSet<RelId>,
    grew: bool,
) -> Vec<(Term, Term, Term)> {
    let mut out = vec![];
    if grew {
        for e in enc.all_slots() {
            let x = enc.element(e);
            let t = enc.live(exit, &x);
            if !t.is_true() && !t.is_false() {
                out.push((t, enc.live(entry, &x), enc.live(end, &x)));
            }
        }
    }
    for r in relations {
        for row in enc.rows(*r) {
            let xs: Vec<Obj> = row.iter().map(|e| enc.element(*e)).collect();
            out.push((enc.tuple(*r, exit, &xs), enc.tuple(*r, entry, &xs), enc.tuple(*r, end, &xs)));
        }
    }
    out
}

/// Something that is so or not in a world.
#[derive(Clone, Debug)]
enum Fact {
    Live(Elem),
    Row(RelId, Vec<Elem>),
}

impl Fact {
    /// Everything about a world, also of objects that are not there.
    fn all_of(enc: &Bounded, w: &WorldValue) -> Vec<(Fact, bool)> {
        let stored = enc.layout().m.relations.iter().filter(|r| !matches!(r.definition, Definition::Derived(_)));
        let rows = stored.flat_map(|r| enc.rows(r.id).into_iter().map(move |row| Fact::Row(r.id, row)));
        let live = enc.all_slots().into_iter().map(Fact::Live);
        live.chain(rows).map(|f| (f.clone(), f.holds(w))).collect()
    }
    fn at(&self, enc: &Bounded, w: World) -> Term {
        match self {
            Fact::Live(e) => enc.live(w, &enc.element(*e)),
            // Without one of its objects a row means nothing, and its value is anything.
            Fact::Row(r, row) => {
                let xs: Vec<Obj> = row.iter().map(|e| enc.element(*e)).collect();
                Term::and(xs.iter().map(|x| enc.live(w, x)).chain([enc.tuple(*r, w, &xs)]).collect::<Vec<_>>())
            }
        }
    }
    fn holds(&self, w: &WorldValue) -> bool {
        match self {
            Fact::Live(e) => w.is_live(*e),
            Fact::Row(r, row) => w.facts.get(&(*r, row.clone())).copied().flatten() == Some(true),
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

enum Sought {
    Found(WorldValue, Vec<Invocation>),
    Nothing,
    Unknown(String),
}

/// The value of a term in the current model.
pub(crate) fn concrete(session: &mut Session, v: &Val) -> Result<V, Trouble> {
    Ok(match v {
        Val::Bool(t) => V::Bool(session.holds(t)?),
        Val::Obj(x) => {
            for (c, e) in Bounded::options(x) {
                if is_on(session, &c)? {
                    return Ok(V::Elem(Some(e)));
                }
            }
            V::Elem(None)
        }
        Val::Set(Set::Table(rows)) => {
            let mut out = BTreeSet::new();
            for (e, t) in rows {
                if is_on(session, t)? {
                    out.insert(*e);
                }
            }
            V::Set(out)
        }
        Val::Set(Set::Lambda(..)) => unreachable!("an unbounded set"),
    })
}

fn read(enc: &Bounded, session: &mut Session, n: &Node) -> Result<Option<Invocation>, Trouble> {
    let mut running = None;
    for a in &n.alts {
        if is_on(session, &a.on)? {
            running = Some(a);
        }
    }
    let Some(a) = running else { return Ok(None) };
    let object = match &a.agent.object {
        Some(x) => match concrete(session, &Val::Obj(x.clone()))? {
            V::Elem(e) => e,
            _ => None,
        },
        None => None,
    };
    let args = a.agent.args.iter().map(|v| concrete(session, v)).collect::<Result<Vec<_>, _>>()?;
    let refused = !a.refused.is_false() && is_on(session, &a.refused)?;
    let result = match &a.result {
        Some(r) if !refused => Some(concrete(session, r)?),
        _ => None,
    };
    let mut events = vec![];
    for (i, b) in n.blocks.iter().enumerate() {
        for late in [false, true] {
            if late {
                events.extend(events_of(enc, session, b)?);
            }
            for s in n.sendings.iter().filter(|s| s.block == i && s.late == late) {
                if is_on(session, &s.atom)? {
                    events.push(Event::Emit { effect: s.effect, args: s.row.clone() });
                }
            }
        }
        if let Some(c) = n.children.get(i) {
            events.extend(read(enc, session, c)?.map(Event::Call));
        }
    }
    Ok(Some(Invocation { actor: a.actor, object, args, result, refused, events }))
}

fn events_of(enc: &Bounded, session: &mut Session, b: &Block) -> Result<Vec<Event>, Trouble> {
    let mut out = vec![];
    let mut born = vec![];
    for (t, e) in &b.births {
        if is_on(session, t)? {
            born.push(*e);
        }
    }
    if !born.is_empty() {
        born.sort();
        let m = enc.layout().m;
        let grown = enc.extract(session, b.grown)?;
        for (i, x) in born.iter().enumerate() {
            let later = &born[i + 1..];
            let own = |(r, args): &(RelId, Vec<Elem>)| {
                let relation = m.relation(*r);
                args.contains(x)
                    && !args.iter().any(|a| later.contains(a))
                    && (!relation.mutable || matches!(relation.scope, RelationScope::Instance) && args[0] == *x)
            };
            let rows =
                grown.facts.iter().filter(|(k, v)| **v == Some(true) && own(k)).map(|(k, _)| k.clone()).collect();
            out.push(Event::Introduce { elem: *x, rows });
        }
    }
    for (t, r, args) in &b.writes {
        if is_on(session, t)? {
            let xs: Vec<Obj> = args.iter().map(|e| enc.element(*e)).collect();
            let value = session.holds(&enc.tuple(*r, b.after, &xs))?;
            out.push(Event::Write { relation: *r, args: args.clone(), value });
        }
    }
    debug_assert!(enc.worlds().precedes(b.before, b.after));
    Ok(out)
}

pub(crate) fn copy<'m>(s: &Setting<'m>) -> Setting<'m> {
    Setting {
        policies: s.policies.clone(),
        off: s.off.clone(),
        givens: s.givens.clone(),
        constraints: s.constraints.clone(),
        anywhere: s.anywhere.clone(),
        steady: s.steady.clone(),
        slice: s.slice.clone(),
        ..*s
    }
}

/// Outcome of looking for a history.
#[derive(Clone, Debug)]
pub enum Hunted {
    Found(Box<Confirmed>),
    /// None with this many steps.
    Nothing(usize),
    Unknown(String),
    Blocked(Blocked),
    /// The rules, applied without a solver, do not confirm what was found.
    Broken(String),
}

/// Searches short and simple histories first.
pub struct Hunt<'m> {
    pub set: Setting<'m>,
    levels: Vec<(Unroll, History<'m>)>,
    /// Lengths and unrollings that would be too large, and what to say about that.
    large: Vec<(usize, Unroll, Limitation)>,
    /// The largest length built so far. What was dropped to make room is made again.
    once: HashMap<Unroll, usize>,
    /// For the unrollings built so far: rows that somebody may write in one step, and its terms.
    known: Vec<(Unroll, usize, usize)>,
    /// The same with [`Setting::defined`].
    defined: Option<Box<Hunt<'m>>>,
    /// Methods with a success in some history from a start that was found, at any depth in it.
    succeeded: BTreeSet<MethodId>,
    /// Histories from a start that showed a success, for going on where they end.
    ends: Vec<Confirmed>,
    /// Steps from any world, for the same purpose.
    onward: Option<Box<Hunt<'m>>>,
    /// What the target reads, for [`prototypes`].
    seed: Option<prototypes::Reads>,
    /// Histories in a slice that showed a success.
    shown: Vec<Confirmed>,
}

/// Steps that a search for successes adds at a time to a history.
const ONWARD: usize = 2;

/// Rounds in which a search for one success brings about what is missing.
const CLIMB: usize = 12;

/// Terms for one place of a step, at least.
const PLACE: usize = 10;

/// How large a step is.
#[derive(Clone, Copy, Debug, Default)]
struct Outline {
    /// Invocations that there is room for.
    places: usize,
    /// Rows that may be written, counted for each block.
    rows: usize,
}

/// What an actor adds to the places where it may run.
struct About {
    writes: Vec<RelId>,
    calls: Vec<Actor>,
    /// Who may run for each required call, in order.
    arms: Vec<Vec<Actor>>,
    moments: usize,
}

impl About {
    fn new(set: &Setting, auth: &Authority, a: Actor, unroll: Unroll) -> About {
        let method = if let Actor::Method(id) = a { Some(set.m.method(id)) } else { None };
        let frame = method.and_then(|x| auth.frame(x.id));
        let framed = |k: PlaceKind| frame.as_ref().is_none_or(|f| f.iter().any(|p| p.kind == k));
        let writes = auth.changes(a).into_iter().map(|d| d.place.kind).filter(|k| framed(*k));
        let mut arms = vec![];
        for i in method.map_or(vec![], |x| call_order(x, &set.off, set.order)) {
            let body = &method.expect("it has calls").contract.calls[i].body;
            let backup = body.backup.as_ref().filter(|_| !unroll.no_backups);
            for call in [Some(&body.primary), backup].into_iter().flatten() {
                arms.push(auth.dispatch(call).into_iter().map(Actor::Method).collect());
            }
        }
        let conditional = |x: &Method| {
            x.contract.emissions.iter().filter(|e| e.body.condition.is_some() && !set.off.contains(&e.id)).count()
        };
        let calls: Vec<Actor> = auth.calls(a).iter().filter_map(|c| target_actor(c.callee)).collect();
        About {
            writes: writes.filter_map(|k| if let PlaceKind::Relation(r) = k { Some(r) } else { None }).collect(),
            calls,
            arms,
            moments: method.map_or(0, conditional),
        }
    }
}

/// Both halves, unless there is only one.
fn halve(group: Vec<MethodId>, out: &mut Vec<Vec<MethodId>>) {
    if group.len() > 1 {
        let (a, b) = group.split_at(group.len() / 2);
        out.extend([b.to_vec(), a.to_vec()]);
    }
}

fn has_backups(m: &Model) -> bool {
    m.methods.iter().flat_map(|x| &x.contract.calls).any(|c| c.body.backup.is_some())
}

/// For each method, those that it or somebody below it has to call.
fn required_below(m: &Model, auth: &Authority) -> HashMap<MethodId, BTreeSet<MethodId>> {
    let direct = |x: &Method| x.contract.calls.iter().flat_map(|c| auth.dispatch(&c.body.primary)).collect();
    let direct: HashMap<MethodId, Vec<MethodId>> = m.methods.iter().map(|x| (x.id, direct(x))).collect();
    let all = |x: &Method| {
        let (mut out, mut open) = (BTreeSet::new(), direct[&x.id].clone());
        while let Some(y) = open.pop() {
            if out.insert(y) {
                open.extend(&direct[&y]);
            }
        }
        out
    };
    m.methods.iter().map(|x| (x.id, all(x))).collect()
}

/// What a history must have at its end: the history, its length.
pub type Target_<'t, 'm> = &'t dyn Fn(&History<'m>, &Setting<'m>, usize) -> Res<Term>;

/// Time for one search over all lengths and unrollings.
const HUNT: Duration = Duration::from_secs(12);

impl<'m> Hunt<'m> {
    pub fn new(set: Setting<'m>) -> Hunt<'m> {
        Hunt {
            set,
            levels: vec![],
            large: vec![],
            once: HashMap::new(),
            known: vec![],
            defined: None,
            succeeded: BTreeSet::new(),
            ends: vec![],
            onward: None,
            seed: None,
            shown: vec![],
        }
    }

    /// The history of an unrolling, with at least `k` steps.
    fn history(&mut self, unroll: Unroll, k: usize) -> Result<&mut History<'m>, Trouble> {
        // What is too large for one target is so for the next.
        if let Some((.., why)) = self.large.iter().find(|(j, u, _)| k >= *j && unroll.covers(u)) {
            give_up(why.clone());
        }
        // The one in use comes last.
        match self.levels.iter().position(|(u, _)| *u == unroll) {
            Some(i) => {
                let one = self.levels.remove(i);
                self.levels.push(one);
            }
            None => match sized(|| History::new(&self.set, unroll)) {
                Ok(new) => self.levels.push((unroll, new?)),
                Err(why) => self.refuse(0, unroll, why),
            },
        }
        while self.levels.last().expect("just made").1.len() < k {
            let mut one = self.levels.pop().expect("just made");
            let j = one.1.len() + 1;
            let next = if j == 1 { self.first_step(unroll) } else { one.1.next() };
            let size = one.1.size.weight + next;
            if size > MOST_TERMS {
                self.levels.push(one);
                self.refuse(j, unroll, limitation(&too_many()));
            }
            while !self.levels.is_empty()
                && size + self.levels.iter().map(|(_, h)| h.size.weight).sum::<usize>() > MOST_KEPT
            {
                self.levels.remove(0);
            }
            room::wait_for(next);
            one.1.share.set(size);
            let begin = Instant::now();
            match sized(|| one.1.extend(&self.set)) {
                Ok(done) => {
                    done?;
                    let once = self.once.entry(unroll).or_default();
                    if j <= *once {
                        room::lost(begin.elapsed());
                    }
                    *once = j.max(*once);
                    if j == 1 {
                        self.known.push((unroll, self.outline(unroll).rows, one.1.grew[1]));
                    }
                }
                // What was built so far is not complete.
                Err(why) => self.refuse(j, unroll, why),
            }
            self.levels.push(one);
        }
        Ok(&mut self.levels.last_mut().expect("just made").1)
    }

    /// Give up this length and unrolling, now and whenever it is asked for again.
    fn refuse(&mut self, k: usize, unroll: Unroll, why: Limitation) -> ! {
        self.large.push((k, unroll, why.clone()));
        give_up(why)
    }

    /// Work with the history of this length and unrolling. If that turns out too large halfway, the
    /// history is not used again: what its encoding counts and its solver holds is not complete.
    fn with_history<T>(
        &mut self,
        unroll: Unroll,
        k: usize,
        work: impl FnOnce(&mut History<'m>) -> Result<T, Trouble>,
    ) -> Result<T, Trouble> {
        let h = self.history(unroll, k)?;
        sized(|| work(h)).unwrap_or_else(|why| {
            self.levels.pop();
            give_up(why)
        })
    }

    /// A cautious guess at the terms of the first step, from the smaller unrollings built so far:
    /// they grow about with the rows that may be written. Measured, that is up to twice what it
    /// turns out to be, so a third of it counts: what would fit must not be refused.
    fn first_step(&self, unroll: Unroll) -> usize {
        if self.known.iter().all(|(u, ..)| !unroll.covers(u)) {
            return 0;
        }
        let Outline { places, rows } = self.outline(unroll);
        let smaller = self.known.iter().filter(|(u, rows, _)| unroll.covers(u) && *rows > 0);
        let by_rows = smaller.map(|(_, r, terms)| terms / 10 * 3 * rows / r).max().unwrap_or(0);
        by_rows.max(places * PLACE)
    }

    /// The size of one step, without building it.
    fn outline(&self, unroll: Unroll) -> Outline {
        let auth = Authority::with(self.set.m, self.set.policies.clone());
        let scope = self.set.scope as usize + 2;
        let mut out = Outline::default();
        let mut about: HashMap<Actor, Rc<About>> = HashMap::new();
        let mut open = vec![(outer_actors(&auth), 0)];
        while let Some((actors, depth)) = open.pop() {
            out.places += 1;
            if out.places * PLACE > MOST_TERMS {
                break;
            }
            let all: Vec<Rc<About>> = actors
                .iter()
                .map(|a| about.entry(*a).or_insert_with(|| Rc::new(About::new(&self.set, &auth, *a, unroll))).clone())
                .collect();
            let required = all.iter().map(|a| a.arms.len()).max().unwrap_or(0);
            let moments = all.iter().map(|a| a.moments).max().unwrap_or(0);
            let free =
                if depth < unroll.depth && all.iter().any(|a| !a.calls.is_empty()) { unroll.children } else { 0 };
            let writes: BTreeSet<RelId> = all.iter().flat_map(|a| a.writes.iter().copied()).collect();
            let rows: usize = writes.iter().map(|r| scope.pow(self.set.m.relation(*r).params.len() as u32)).sum();
            out.rows += rows * (required + moments + free + 1);
            for i in 0..required {
                let next: BTreeSet<Actor> = all.iter().filter_map(|a| a.arms.get(i)).flatten().copied().collect();
                if !next.is_empty() {
                    open.push((next.into_iter().collect(), depth + 1));
                }
            }
            let next: BTreeSet<Actor> = all.iter().flat_map(|a| a.calls.iter().copied()).collect();
            open.extend((0..free).map(|_| (next.iter().copied().collect(), depth + 1)));
        }
        out
    }

    pub fn checks(&self) -> usize {
        self.levels.iter().map(|(_, h)| h.checks()).sum::<usize>()
            + self.defined.iter().chain(&self.onward).map(|h| h.checks()).sum::<usize>()
    }

    /// Known methods that took no part, with the reason.
    pub fn left_out(&self) -> Vec<String> {
        self.levels.iter().flat_map(|(_, h)| h.left_out.clone()).collect::<BTreeSet<_>>().into_iter().collect()
    }

    /// The shortest history from `least` steps on whose end meets `target`.
    pub fn find(&mut self, least: usize, target: Target_<'_, 'm>) -> Result<Hunted, Trouble> {
        self.either(least, target, true)
    }

    /// The length of a shortest such history, for those who only want to know whether there is one.
    /// It costs less, because nothing is done to make the history easy to read.
    pub fn reaches(&mut self, least: usize, target: Target_<'_, 'm>) -> Result<Option<usize>, Trouble> {
        Ok(match self.either(least, target, false)? {
            Hunted::Found(h) => Some(h.steps().len()),
            _ => None,
        })
    }

    fn either(&mut self, least: usize, target: Target_<'_, 'm>, small: bool) -> Result<Hunted, Trouble> {
        let first = self.search_for(least, target, small)?;
        // It may have failed because it reads a binding without a match. Others may not.
        if !matches!(first, Hunted::Broken(_)) || self.set.givens.is_empty() || self.set.defined {
            return Ok(first);
        }
        if self.defined.is_none() {
            self.defined = Some(Box::new(Hunt::new(Setting { defined: true, ..copy(&self.set) })));
        }
        let second = self.defined.as_mut().expect("just made").search_for(least, target, small)?;
        Ok(if matches!(second, Hunted::Found(_)) { second } else { first })
    }

    /// The same history with some of what no history chooses left open: it stands for all values of
    /// that if this succeeds.
    pub(crate) fn again(&self, h: &Confirmed, hidden: Hidden) -> Result<Confirmed, String> {
        let auth = Authority::with(self.set.m, self.set.policies.clone());
        let (start, steps) = h.script();
        self.replay(&auth, WorldValue { hidden, ..start.clone() }, steps)
    }

    fn replay(&self, auth: &Authority<'m>, start: WorldValue, steps: &[Invocation]) -> Result<Confirmed, String> {
        let _phase = profile::span("replay");
        self.with_replay(auth, |r| r.run(start, steps))
    }

    pub(crate) fn with_replay<T>(&self, auth: &Authority<'m>, work: impl FnOnce(&Replay<'_, 'm>) -> T) -> T {
        let names = self.set.start.map(|s| s.names()).unwrap_or_default();
        let replay = Replay {
            auth,
            constraints: &self.set.constraints,
            off: &self.set.off,
            names,
            from_start: self.set.anywhere.is_none(),
            unsure: Default::default(),
        };
        work(&replay)
    }

    /// Replay what was found, and note whose successes it shows.
    fn confirm(&mut self, start: WorldValue, steps: &[Invocation]) -> Result<Confirmed, String> {
        let auth = Authority::with(self.set.m, self.set.policies.clone());
        let c = self.replay(&auth, start, steps)?;
        if c.from_start() {
            let known = self.succeeded.len();
            self.succeeded.extend(c.visits().iter().map(|v| v.method));
            if self.succeeded.len() > known {
                self.ends.push(c.clone());
                self.shown.extend(self.set.slice.is_some().then(|| c.clone()));
            }
        }
        Ok(c)
    }

    /// Methods with a success in a history that was found so far, whatever it was looked for.
    pub fn succeeded(&self) -> BTreeSet<MethodId> {
        let more = self.defined.iter().flat_map(|h| h.succeeded());
        self.succeeded.iter().copied().chain(more).collect()
    }

    /// Look for a success of each of these methods; [`Hunt::succeeded`] knows for which there is one.
    ///
    /// One question is about all methods that are left, and one history often answers it for several:
    /// those that others have to call are asked for only when their callers are settled. So an answer
    /// `unsat` refutes a length for all of them. What the solver does not decide for many is asked
    /// again about fewer, down to single methods. Wherever a history ends, the search also goes on
    /// from there, so a method that needs what others brought about is found without a search for
    /// everything at once. For what is left after that, see [`Hunt::climb`]. Such a history can have more steps than the options say. A length and unrolling that is too large is left
    /// out along with everything larger. Returns the reason, if that happened.
    pub fn successes(&mut self, methods: &[MethodId]) -> Result<Option<Limitation>, Trouble> {
        self.sliced_successes(methods);
        self.summarised_successes(methods)?;
        let (large, broken) = self.look_for_successes(methods)?;
        // They may have failed because they read a binding without a match. Others may not.
        if !broken.is_empty() && !self.set.givens.is_empty() && !self.set.defined {
            if self.defined.is_none() {
                self.defined = Some(Box::new(Hunt::new(Setting { defined: true, ..copy(&self.set) })));
            }
            let broken: Vec<MethodId> = broken.into_iter().collect();
            let more = self.defined.as_mut().expect("just made").successes(&broken)?;
            return Ok(large.or(more));
        }
        Ok(large)
    }

    /// Also returns the methods left of which a history was found that did not stand the replay.
    fn look_for_successes(
        &mut self,
        methods: &[MethodId],
    ) -> Result<(Option<Limitation>, BTreeSet<MethodId>), Trouble> {
        let left = |h: &Hunt| methods.iter().copied().filter(|x| !h.succeeded.contains(x)).collect::<Vec<_>>();
        let below = required_below(self.set.m, &Authority::with(self.set.m, self.set.policies.clone()));
        let mut broken = BTreeSet::new();
        let (mut why, mut climbed) = (None, false);
        // As much time as one search for each of them may take.
        let deadline = room::now() + HUNT.max(self.set.timeout) * methods.len() as u32;
        let mut plan: Vec<(usize, usize, Unroll)> =
            (1..=self.set.steps).flat_map(|k| SUCCESS_LEVELS.map(|(u, size)| (k * size, k, u))).collect();
        if has_backups(self.set.m) {
            // First everything without them.
            let less: Vec<_> = plan.iter().map(|(size, k, u)| (*size, *k, u.without_backups())).collect();
            plan.extend(less);
        }
        plan.sort_by_key(|(size, k, u)| (!u.no_backups, *size, *k));
        for (_, k, unroll) in plan {
            let open = left(self);
            if open.is_empty() || room::now() > deadline {
                break;
            }
            let (inner, outer): (Vec<MethodId>, Vec<MethodId>) = open
                .iter()
                .partition(|x| open.iter().any(|y| y != *x && below[y].contains(x) && !below[x].contains(y)));
            match sized(|| self.successes_at(k, unroll, vec![inner, outer], deadline, &mut broken)) {
                Ok(done) => done?,
                Err(limit) => why = why.or(Some(limit)),
            }
            // What is too large here is only left out: nothing is concluded from a miss.
            if let Ok(done) = sized(|| self.go_on(methods, deadline)) {
                done?;
            }
            if !std::mem::replace(&mut climbed, true) {
                for x in left(self) {
                    if let Ok(done) = sized(|| self.climb(x, deadline)) {
                        done?;
                    }
                }
            }
        }
        let open = left(self);
        broken.retain(|x| open.contains(x));
        Ok((why.filter(|_| !open.is_empty()), broken))
    }

    /// Look for successes of these methods in the steps after the histories that are at hand.
    fn go_on(&mut self, methods: &[MethodId], deadline: Instant) -> Result<(), Trouble> {
        let _phase = profile::span("go on");
        while let Some(history) = self.ends.pop() {
            for k in 1..=ONWARD {
                let left: Vec<MethodId> = methods.iter().copied().filter(|x| !self.succeeded.contains(x)).collect();
                if left.is_empty() || room::now() > deadline {
                    return Ok(());
                }
                let set = copy(&self.set);
                let found = self.onward()?.with_history(LEVELS[0], k, |h| {
                    let visit = h.some_visit(&set, k, &left, None, false).expect("no clause to express");
                    let here = history.last().0.literals(&h.enc, h.world(0));
                    h.find(k, &[here, visit], false, deadline)
                })?;
                let Sought::Found(_, more) = found else { continue };
                let (start, steps) = history.script();
                let (start, steps) = (start.clone(), [steps.clone(), more].concat());
                let known = self.succeeded.len();
                // The longer one comes on top. The other may lead somewhere else, too.
                self.ends.push(history);
                if self.confirm(start, &steps).is_err() || self.succeeded.len() == known {
                    self.ends.pop();
                }
                break;
            }
        }
        Ok(())
    }

    /// Bring about, one by one, what a success of `x` needs: from a world, take the nearest one in
    /// which it can succeed, and look for a step after which one of the differences is gone. There is
    /// no way back, so this can fail where there is a success.
    fn climb(&mut self, x: MethodId, deadline: Instant) -> Result<(), Trouble> {
        let _phase = profile::span("climb");
        let deadline = deadline.min(room::now() + HUNT);
        // A start from which not much is missing.
        let any = self.with_history(LEVELS[0], 0, |h| h.nearest(0, &[], None, deadline))?;
        let Some(any) = any else { return Ok(()) };
        let visit = [x];
        let Some((goal, _)) = self.before_success(&visit, &any.0, deadline)? else { return Ok(()) };
        let start = self.with_history(LEVELS[0], 0, |h| h.nearest(0, &[], Some(&goal), deadline))?;
        let Some((start, _)) = start else { return Ok(()) };
        let Ok(mut at) = self.confirm(start, &[]) else { return Ok(()) };
        let mut done: Vec<(Fact, bool)> = vec![];
        for _ in 0..CLIMB {
            let world = at.last().0.clone();
            let Some((_, missing)) = self.before_success(&visit, &world, deadline)? else { return Ok(()) };
            if missing.is_empty() {
                self.ends.push(at);
                return self.go_on(&visit, deadline);
            }
            let mut next = None;
            for k in 1..=ONWARD {
                let found = self.onward()?.with_history(LEVELS[0], k, |h| {
                    let is = |(f, v): &(Fact, bool)| literal(f.at(&h.enc, h.world(k)), *v);
                    let some = Term::or(missing.iter().map(is));
                    let kept = Term::and(done.iter().map(is).collect::<Vec<_>>());
                    let here = world.literals(&h.enc, h.world(0));
                    h.find(k, &[here, some, kept], false, deadline)
                })?;
                if let Sought::Found(_, more) = found {
                    next = Some(more);
                    break;
                }
            }
            let Some(more) = next else { return Ok(()) };
            let (start, steps) = at.script();
            let (start, steps) = (start.clone(), [steps.clone(), more].concat());
            let Ok(longer) = self.confirm(start, &steps) else { return Ok(()) };
            at = longer;
            let now = at.last().0;
            done.extend(missing.into_iter().filter(|(f, v)| f.holds(now) == *v));
        }
        Ok(())
    }

    /// The world nearest to this one in which one of the methods can succeed right away, and in what
    /// it differs.
    fn before_success(
        &mut self,
        methods: &[MethodId],
        near: &WorldValue,
        deadline: Instant,
    ) -> Result<Option<(WorldValue, Vec<(Fact, bool)>)>, Trouble> {
        let onward = self.onward()?;
        let set = copy(&onward.set);
        onward.with_history(LEVELS[0], 1, |h| {
            let visit = h.some_visit(&set, 1, methods, None, false).expect("no clause to express");
            h.nearest(0, &[visit], Some(near), deadline)
        })
    }

    /// Steps from any world that meets the constraints.
    fn onward(&mut self) -> Result<&mut Hunt<'m>, Trouble> {
        if self.onward.is_none() {
            let set = Setting { anywhere: Some(vec![]), start: None, steps: ONWARD, ..copy(&self.set) };
            self.onward = Some(Box::new(Hunt::new(set)));
        }
        Ok(self.onward.as_mut().expect("just made"))
    }

    /// The same for one length and unrolling. Groups at the end of `open` come first.
    fn successes_at(
        &mut self,
        k: usize,
        unroll: Unroll,
        mut open: Vec<Vec<MethodId>>,
        deadline: Instant,
        broken: &mut BTreeSet<MethodId>,
    ) -> Result<(), Trouble> {
        // The next one is to be found in the ordinary way, and made small before it is replayed.
        let mut small = false;
        while let Some(mut group) = open.pop() {
            group.retain(|x| !self.succeeded.contains(x));
            if group.is_empty() || room::now() > deadline {
                continue;
            }
            let set = copy(&self.set);
            let found = self.with_history(unroll, k, |h| {
                let wanted = h.some_visit(&set, k, &group, None, false).expect("no clause to express");
                if wanted.is_false() {
                    return Ok(None);
                }
                h.find(k, &[wanted], small, deadline).map(Some)
            })?;
            let Some(found) = found else { continue };
            match found {
                Sought::Nothing => small = false,
                Sought::Found(start, steps) => {
                    let known = self.succeeded.len();
                    let shown = self.confirm(start, &steps);
                    if shown.is_ok() && self.succeeded.len() > known {
                        small = false;
                        open.push(group);
                    } else if !small {
                        // With less in it, it may be easier to follow.
                        small = true;
                        open.push(group);
                    } else {
                        small = false;
                        broken.extend(group.iter().filter(|_| group.len() == 1));
                        halve(group, &mut open);
                    }
                }
                Sought::Unknown(_) => {
                    small = false;
                    halve(group, &mut open);
                }
            }
        }
        Ok(())
    }

    pub(crate) fn search(&mut self, least: usize, target: Target_<'_, 'm>) -> Result<Hunted, Trouble> {
        self.search_for(least, target, true)
    }

    fn search_for(&mut self, least: usize, target: Target_<'_, 'm>, small: bool) -> Result<Hunted, Trouble> {
        if let Some(c) = self.search_slice(least, target, small) {
            return Ok(Hunted::Found(Box::new(c)));
        }
        let deadline = room::now() + HUNT.max(self.set.timeout);
        let (mut unknown, mut broken) = (None, None);
        // What is too large for one length need not be so for a longer history with less in each step.
        // Without a find the search counts as too large all the same.
        let mut large: Option<Limitation> = None;
        let backups = has_backups(self.set.m);
        for k in least..=self.set.steps {
            for (l, unroll) in LEVELS.iter().enumerate() {
                if k == 0 && l > 0 {
                    continue;
                }
                if room::now() > deadline {
                    if let Some(limit) = large {
                        give_up(limit);
                    }
                    let why = format!("time ran out while looking for histories of {k} steps");
                    return Ok(broken.map_or(Hunted::Unknown(why), Hunted::Broken));
                }
                let mut one = sized(|| self.search_at(k, *unroll, target, small, deadline));
                if let (Err(limit), true) = (&one, backups) {
                    large = large.or(Some(limit.clone()));
                    one = sized(|| self.search_at(k, unroll.without_backups(), target, small, deadline));
                }
                match one {
                    Err(limit) => large = large.or(Some(limit)),
                    Ok(found) => match found? {
                        Hunted::Nothing(_) => {}
                        Hunted::Unknown(why) => unknown = Some(why),
                        Hunted::Broken(why) => broken = Some(why),
                        done => return Ok(done),
                    },
                }
            }
        }
        if let Some(limit) = large {
            give_up(limit);
        }
        Ok(match (broken, unknown) {
            (Some(why), _) => Hunted::Broken(why),
            (_, Some(why)) => Hunted::Unknown(why),
            _ => Hunted::Nothing(self.set.steps),
        })
    }

    /// The same for one length and unrolling.
    fn search_at(
        &mut self,
        k: usize,
        unroll: Unroll,
        target: Target_<'_, 'm>,
        small: bool,
        deadline: Instant,
    ) -> Result<Hunted, Trouble> {
        let set = copy(&self.set);
        let wanted = match self.with_history(unroll, k, |h| Ok(target(h, &set, k)))? {
            Ok(t) => t,
            Err(why) => return Ok(Hunted::Blocked(why)),
        };
        if wanted.is_false() {
            return Ok(Hunted::Nothing(k));
        }
        let mut broken = None;
        // With less in it, a history may be easier to follow.
        for small in if small { vec![true] } else { vec![false, true] } {
            let one = std::slice::from_ref(&wanted);
            match self.with_history(unroll, k, |h| h.find(k, one, small, deadline))? {
                Sought::Nothing => break,
                Sought::Unknown(why) => return Ok(broken.map_or(Hunted::Unknown(why), Hunted::Broken)),
                Sought::Found(start, steps) => match self.confirm(start, &steps) {
                    Ok(c) => return Ok(Hunted::Found(Box::new(c))),
                    Err(why) => broken = Some(why),
                },
            }
        }
        Ok(broken.map_or(Hunted::Nothing(k), Hunted::Broken))
    }
}
