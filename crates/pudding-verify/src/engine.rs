//! One configuration of premises, loaded into both encodings.

use crate::encode::{Blocked, Encoding, World};
use crate::induct::Shared;
use crate::layout::{Class, Layout};
use crate::observe::Observations;
use crate::prover::{Attempt, Proof, Prover};
use crate::result::*;
use crate::search::{Refutation, Rejected, Search, Searcher};
use crate::session::Trouble;
use crate::shield::sized;
use crate::translate::{Binding, Env, Past, Translator};
use crate::world::WorldValue;
use pudding_sema::core::*;
use pudding_smt::Term;
use pudding_util::profile;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

/// Where a claim can be evaluated in one world.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum When {
    /// In every committed world.
    Everywhere,
    /// At the start; elsewhere it compares two worlds.
    AtStart,
    /// Never without a step.
    Never,
}

/// Premises, one world `w` that stands for any committed world, and what is known about bindings.
///
/// `first` is a free constant, so an entailment without further hypotheses holds in every
/// committed world, and one under `first` holds at every admitted start.
pub struct Engine<'m> {
    pub m: &'m Model,
    /// For [`crate::induct::Induction::new`].
    pub shared: Arc<Shared>,
    pub options: &'m Options,
    /// Ids of withdrawn premises.
    pub off: BTreeSet<String>,
    pub prover: Prover<'m>,
    pub searcher: Searcher<'m>,
    /// The generic world in the prover and in the searcher.
    pub w: (World, World),
    pub first: Term,
    pub givens: HashMap<GivenId, Binding>,
    /// Established bindings that are known to exist only at the start.
    pub only_at_start: BTreeSet<GivenId>,
    /// Constraints in force, by index in [`Model::claims`].
    pub loaded: Vec<usize>,
    /// Constraints that apply here but could not be encoded, with the reason. Leaving them out
    /// keeps proofs valid; a counterexample might break them.
    pub omitted: Vec<(usize, Blocked)>,
    /// Goals of established bindings whose proof relies on an assumption.
    pub assuming: BTreeSet<String>,
    /// Goals known to hold in every committed world, with everything their proofs rest on.
    pub proven: Vec<(&'m Claim, Vec<String>)>,
    /// Methods with a success in a replayed history from a start, whatever the history was for.
    pub succeeded: BTreeSet<MethodId>,
    /// Solver checks of other sessions.
    pub other_checks: usize,
}

/// What an engine knows, without its solvers, for work that has solvers of its own.
pub struct Premises<'m> {
    pub m: &'m Model,
    pub shared: Arc<Shared>,
    pub options: &'m Options,
    pub off: BTreeSet<String>,
    /// Bindings that can be read at every committed world.
    pub givens: HashMap<GivenId, Binding>,
    pub proven: Vec<(&'m Claim, Vec<String>)>,
}

impl<'m> Premises<'m> {
    /// Every constraint in force whose bindings can be read at every committed world, whenever it
    /// applies, and the ids of those left out.
    pub fn constraints(&self) -> (Vec<&'m Claim>, Vec<String>) {
        let all = self.m.claims.iter().filter(|c| c.kind == ClaimKind::Ensures && !self.off.contains(&c.id));
        let (fine, left): (Vec<&Claim>, Vec<&Claim>) =
            all.partition(|c| crate::judge::givens_of(self.m, &c.formula).iter().all(|g| self.givens.contains_key(g)));
        (fine, left.into_iter().map(|c| c.id.clone()).collect())
    }

    /// The policies in force.
    pub fn policies(&self) -> pudding_sema::authority::Options {
        pudding_sema::authority::Options {
            open_inventories: self.options.open_inventories,
            without: self.off.clone(),
            ..Default::default()
        }
    }
}

impl<'m> Engine<'m> {
    pub fn new(m: &'m Model, options: &'m Options, off: BTreeSet<String>) -> Result<Engine<'m>, Trouble> {
        let _phase = profile::span("whole-model engine");
        let observed = options.world.as_ref().or(options.start.as_ref());
        let least: BTreeMap<Class, u32> = observed.map(Observations::least).unwrap_or_default();
        let open = |seal: usize| off.contains(&m.seals[seal].id);
        let mut prover = Prover::new(m, off.clone(), options.timeout, options.seed)?;
        let mut searcher = Searcher::new(m, options.scope, &open, &least, options.timeout, options.seed)?;
        let w = (prover.world("now", None)?, searcher.world("now", None)?);
        let first = Term::bool_const("first");
        let mut e = Engine {
            m,
            shared: Arc::default(),
            options,
            off,
            prover,
            searcher,
            w,
            first,
            givens: HashMap::new(),
            only_at_start: BTreeSet::new(),
            loaded: vec![],
            omitted: vec![],
            assuming: BTreeSet::new(),
            proven: vec![],
            succeeded: BTreeSet::new(),
            other_checks: 0,
        };
        if let Some(seen) = observed {
            for t in seen.facts(&e.prover.enc, w.0) {
                e.prover.session.assert(&e.at_observed(t))?;
            }
            for t in seen.facts(&e.searcher.enc, w.1) {
                e.searcher.session.assert(&e.at_observed(t))?;
            }
        }
        let constraints =
            m.claims.iter().enumerate().filter(|(_, c)| c.kind == ClaimKind::Ensures && !e.off.contains(&c.id));
        let applicable: Vec<usize> =
            constraints.map(|(i, _)| i).filter(|i| e.when(&m.claims[*i]) != When::Never).collect();
        for i in applicable {
            e.load(i)?;
        }
        Ok(e)
    }

    pub fn layout(&self) -> Layout<'m> {
        Layout::new(self.m)
    }

    pub fn is_snapshot(&self) -> bool {
        self.options.world.is_some()
    }

    /// Observations given as a start hold where `first` does.
    fn at_observed(&self, t: Term) -> Term {
        if self.is_snapshot() {
            t
        } else {
            Term::implies(self.first.clone(), t)
        }
    }

    pub fn when(&self, c: &Claim) -> When {
        match c.timing {
            Timing::Stable | Timing::World => When::Everywhere,
            _ if self.is_snapshot() => When::Never,
            Timing::Start => When::Everywhere,
            Timing::StartOrArrival => When::AtStart,
            // Without `first` it speaks only about pairs of worlds.
            Timing::Step if mentions_first(self.m, &c.formula) => When::AtStart,
            Timing::Step | Timing::Arrival | Timing::Behavior | Timing::Attempt => When::Never,
        }
    }

    /// Environment for the generic world. With `start`, the claim is read as at `s₀`.
    pub fn env<'a>(&self, w: World, start: bool, givens: &'a HashMap<GivenId, Binding>) -> Env<'a> {
        let past = match (self.is_snapshot(), start) {
            (true, _) => Past::None,
            (false, true) => Past::Start,
            (false, false) => Past::Unknown(self.first.clone()),
        };
        Env::new(w, past, givens)
    }

    /// The claim about the generic world. `arbitrary` lets the prover read bindings that are not
    /// established as any value whatever.
    pub fn claim_term(&self, c: &Claim, bounded: bool, arbitrary: bool) -> Result<Term, Blocked> {
        let mut givens = self.givens.clone();
        if arbitrary && !bounded {
            for g in &self.m.givens {
                let b = givens.entry(g.id).or_default();
                if *b == Binding::Barred {
                    *b = Binding::Arbitrary;
                }
            }
        }
        let (enc, w): (&dyn Encoding, World) =
            if bounded { (&self.searcher.enc, self.w.1) } else { (&self.prover.enc, self.w.0) };
        let start = self.when(c) == When::AtStart;
        let t = Translator::new(enc).claim(c, &self.env(w, start, &givens))?;
        Ok(if start { Term::implies(self.first.clone(), t) } else { t })
    }

    /// The hypothesis that the generic world is the start. Empty for a snapshot.
    pub fn start(&self) -> Vec<Term> {
        if self.is_snapshot() {
            vec![]
        } else {
            vec![self.first.clone()]
        }
    }

    fn load(&mut self, i: usize) -> Result<(), Trouble> {
        let c = &self.m.claims[i];
        match (self.claim_term(c, false, false), self.claim_term(c, true, false)) {
            (Ok(u), Ok(b)) => {
                // Elsewhere the binding may denote nothing, and then the constraint is no premise.
                let later = crate::judge::givens_of(self.m, &c.formula).is_disjoint(&self.only_at_start);
                let u = if later { u } else { Term::implies(self.first.clone(), u) };
                self.prover.session.assert_for(&c.id, &u)?;
                self.searcher.session.assert(&b)?;
                self.loaded.push(i);
            }
            (Err(why), _) | (_, Err(why)) => self.omitted.push((i, why)),
        }
        Ok(())
    }

    /// Record that the goal of a singular given holds, everywhere or only at the start, and load
    /// the constraints that were waiting for it.
    pub fn establish(&mut self, g: GivenId, everywhere: bool) -> Result<(), Trouble> {
        self.givens.insert(g, Binding::Established);
        if !everywhere {
            self.only_at_start.insert(g);
        }
        let env = self.env(self.w.0, false, &self.givens);
        if let Ok(axiom) = Translator::new(&self.prover.enc).binding_axiom(g, &env) {
            let axiom = if everywhere { axiom } else { Term::implies(self.first.clone(), axiom) };
            self.prover.session.assert_for(&format!("{}#given", self.m.given(g).path), &axiom)?;
        }
        let waiting = std::mem::take(&mut self.omitted);
        for (i, why) in waiting {
            match why {
                Blocked::Given(h) if h == g => self.load(i)?,
                _ => self.omitted.push((i, why)),
            }
        }
        Ok(())
    }

    /// Try to prove a formula of the prover, without assumptions if that is possible.
    pub fn prove(&mut self, given: &[Term], goal: &Term) -> Result<Attempt, Trouble> {
        let assumed = |id: &str| self.m.claims.iter().any(|c| c.id == id && c.assumption.is_some());
        let tainted = &self.assuming;
        self.prover.entails(given, goal, &|id| assumed(id) || tainted.contains(id))
    }

    /// A proof that every admitted start satisfies the claim.
    pub fn holds_at_start(&mut self, c: &Claim) -> Result<Option<Proof>, Trouble> {
        let goal = Translator::new(&self.prover.enc).claim(c, &self.env(self.w.0, true, &self.givens));
        let start = self.start();
        Ok(match goal {
            Ok(t) => {
                if let Attempt::Proved(p) = self.prove(&start, &t)? {
                    Some(p)
                } else {
                    None
                }
            }
            Err(_) => None,
        })
    }

    /// Look for an admitted start that breaks the claim.
    pub fn refute_at_start(&mut self, c: &Claim) -> Result<StartSearch, Trouble> {
        let goal = match self.searcher.enc.if_it_fits(|| self.claim_term(c, true, false)) {
            Ok(Ok(t)) => t,
            Ok(Err(why)) => return Ok(StartSearch::Blocked(why)),
            // Nothing was asserted, so the engine is as it was. A proof may still be found.
            Err(why) => return Ok(StartSearch::Large(why)),
        };
        let wanted: Vec<Term> = self.start().into_iter().chain([Term::not(goal)]).collect();
        let found = match sized(|| self.searcher.find(self.w.1, &wanted)) {
            Ok(found) => found?,
            Err(why) => return Ok(StartSearch::Large(why)),
        };
        Ok(match found {
            Search::Nothing => StartSearch::Nothing,
            Search::Unknown(why) => StartSearch::Unknown(why),
            Search::Found(_) if !self.omitted.is_empty() => StartSearch::Untrusted,
            Search::Found(mut world) => {
                if let Some(seen) = &self.options.start {
                    world.rename(self.layout(), &seen.names());
                }
                let constraints: Vec<&Claim> = self.loaded.iter().map(|i| &self.m.claims[*i]).collect();
                match Refutation::at_start(self.layout(), world, &constraints, c) {
                    Ok(r) => StartSearch::Found(Box::new(r)),
                    Err(Rejected::Disagrees(id)) => StartSearch::Disagrees(id),
                }
            }
        })
    }

    /// Bindings that can be read at every committed world.
    pub fn everywhere(&self) -> HashMap<GivenId, Binding> {
        let all = self.givens.iter().filter(|(g, b)| **b == Binding::Established && !self.only_at_start.contains(g));
        all.map(|(g, b)| (*g, *b)).collect()
    }

    pub fn premises(&self) -> Premises<'m> {
        Premises {
            m: self.m,
            shared: self.shared.clone(),
            options: self.options,
            off: self.off.clone(),
            givens: self.everywhere(),
            proven: self.proven.clone(),
        }
    }

    /// See [`Premises::constraints`].
    pub fn constraints(&self) -> (Vec<&'m Claim>, Vec<String>) {
        self.premises().constraints()
    }

    /// The policies in force.
    pub fn policies(&self) -> pudding_sema::authority::Options {
        pudding_sema::authority::Options {
            open_inventories: self.options.open_inventories,
            without: self.off.clone(),
            ..Default::default()
        }
    }

    /// Why some constraints are not in use.
    pub fn omitted_text(&self) -> String {
        let one = |(i, why): &(usize, Blocked)| format!("{} ({})", self.m.claims[*i].id, blocked_text(self.m, why));
        self.omitted.iter().map(one).collect::<Vec<_>>().join(", ")
    }

    pub fn checks(&self) -> usize {
        self.prover.session.checks + self.searcher.session.checks + self.other_checks
    }
}

/// Outcome of looking for a start that breaks a claim.
#[derive(Clone, Debug)]
pub enum StartSearch {
    Found(Box<Refutation>),
    /// None within the scope.
    Nothing,
    Unknown(String),
    /// Found one, but it might break a constraint that could not be encoded.
    Untrusted,
    /// The evaluator does not confirm the claim with this id.
    Disagrees(String),
    /// The claim itself has no translation.
    Blocked(Blocked),
    /// Written out for this many objects, the claim does not fit into memory.
    Large(Limitation),
}

pub fn blocked_text(m: &Model, why: &Blocked) -> String {
    match why {
        Blocked::Construct { word, .. } => format!("`{word}` needs a history"),
        Blocked::Given(g) => format!("`{}` is not established", m.given(*g).path),
        Blocked::NoMatch(g) => format!("`{0}` is read where it has no unique match ({0}#given)", m.given(*g).path),
        Blocked::Open(r) => format!("it depends on {}, which is left open", m.relation(*r).path),
        Blocked::Others(t) => format!("it depends on whether {} has undeclared participants", m.ty(*t).path),
        Blocked::Large(Some(n)) => format!("it nests too many quantifiers to be written out for {n} objects per type"),
        Blocked::Large(None) => "with all definitions written out it is too large".into(),
        Blocked::Internal(what) => format!("an internal error: {what}"),
    }
}

/// One line about a sample world.
pub fn describe(w: &WorldValue) -> String {
    let names: Vec<&str> = w.objects.iter().filter(|o| !o.finite).map(|o| o.name.as_str()).collect();
    if names.is_empty() {
        "no objects".into()
    } else {
        names.join(", ")
    }
}

/// Whether a formula contains `first`, through definitions.
fn mentions_first(m: &Model, e: &Expr) -> bool {
    let (mut found, mut seen, mut open) = (false, BTreeSet::new(), vec![e]);
    while let Some(e) = open.pop() {
        e.walk(&mut |e| match &e.kind {
            ExprKind::First => found = true,
            ExprKind::Read(r, _) => {
                let realized = m.types.iter().filter_map(|t| m.entity(t.id)).flat_map(|t| &t.realizations);
                for r in realized.filter(|(slot, _)| slot == r).map(|(_, by)| *by).chain([*r]) {
                    if seen.insert(r) {
                        if let Definition::Derived(cases) = &m.relation(r).definition {
                            open.extend(cases.iter().map(|c| &c.body));
                        }
                    }
                }
            }
            _ => {}
        });
    }
    found
}
