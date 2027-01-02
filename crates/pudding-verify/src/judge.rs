//! From a model to verdicts.
//!
//! The pipeline for a goal is `Start → Base → Preservation → Classify`. Everything that looks at
//! one world is here. What needs steps goes through [`StepAnalysis`].

use crate::assumptions;
use crate::behavior::{as_formula, definitions, nature, successes, Film, Nature, Reel};
use crate::encode::Blocked;
use crate::engine::{blocked_text, describe, Engine, StartSearch, When};
use crate::induct::Entries;
use crate::observe::Observations;
use crate::patience;
use crate::prover::{Attempt, Proof};
use crate::result::{Check, *};
use crate::search::{Counterexample, Refutation, Search};
use crate::shield::{shielded, sized};
use crate::trace::{History, Hunt, Hunted, Setting};
use crate::translate::{Env, Translator};
use crate::world::{Before, Scene, WorldValue};
use pudding_sema::authority::{Authority, Finding};
use pudding_sema::core::*;
use pudding_smt::Term;
use pudding_util::profile;
use std::collections::{BTreeMap, BTreeSet};

/// What is known about a goal before any step is considered.
#[derive(Clone, Debug)]
pub enum Base {
    /// Holds at every admitted start.
    Holds(Proof),
    /// The goal says nothing about the start.
    NotAtStart,
}

/// A goal that one-world reasoning leaves open.
pub struct Candidate<'m> {
    pub claim: &'m Claim,
    pub base: Base,
}

/// The final result for a candidate.
#[derive(Clone, Debug)]
pub enum Settled {
    /// Holds at every boundary; the proof covers the base too.
    Proved(Proof),
    /// The same for a clause about invocations, with the entries that the proof covers.
    ProvedFor(Proof, Entries),
    /// The same for a claim about histories: how it was shown, and whether what it speaks about
    /// can happen, if that is a question.
    Shown(Proof, String, Option<bool>),
    Refuted(Refutation),
    Open(Limitation),
    /// Open, with a step that breaks the goal from a world that may or may not be reachable.
    Unreached(Limitation, Box<Counterexample>),
}

/// Everything that needs steps. The driver calls it after the base of each goal is settled, first
/// for the goals of singular givens, then for the others.
pub trait StepAnalysis {
    /// Decide candidates jointly. Returns one result per candidate, in order.
    fn preserve(&self, engine: &mut Engine, candidates: &[Candidate]) -> Result<Vec<Settled>, VerifyError>;
    /// A `requires` of a method, for every method that carries it.
    fn method_goal(
        &self,
        engine: &mut Engine,
        methods: &[&Method],
        goal: &Clause<Expr>,
    ) -> Result<Settled, VerifyError>;
    /// Whether every method can keep its promises. `open` are the goals about single worlds that
    /// are not proved.
    fn feasibility(&self, engine: &mut Engine, open: &[&Claim]) -> Result<Feasibility, VerifyError>;
    /// Whether no input was found that leaves this method without a legal outcome.
    fn has_no_conflict(&self, _: &mut Engine, _: &[&Claim], _: MethodId) -> Result<bool, VerifyError> {
        Ok(false)
    }
    /// Whether it is certain that this method can.
    fn is_feasible(&self, _: &mut Engine, _: &[&Claim], _: MethodId) -> Result<bool, VerifyError> {
        Ok(false)
    }
}

/// Whether methods can keep their promises.
#[derive(Clone, Debug)]
pub struct Feasibility {
    pub check: Check,
    /// One result of kind [`Kind::Method`] per conflict.
    pub conflicts: Vec<ClaimResult>,
    /// Methods with a reachable input that leaves no legal outcome.
    pub stuck: Vec<String>,
    /// Methods that refuse every input.
    pub no_success: Vec<String>,
    /// Methods for which some history has a successful invocation.
    pub succeeds: BTreeSet<String>,
    /// Methods for which the answer covers any number of objects.
    pub unbounded: BTreeSet<String>,
    /// For all others: the number of objects per type before the step up to which it holds.
    pub bound: Option<u32>,
    /// One result of kind [`Kind::Method`] for each method that was not decided (D61).
    pub open: Vec<ClaimResult>,
    /// Which operations are of no use to anybody. No verdict depends on it.
    pub usability: Vec<String>,
}

impl Feasibility {
    pub fn new(check: Check) -> Feasibility {
        Feasibility {
            check,
            conflicts: vec![],
            stuck: vec![],
            no_success: vec![],
            succeeds: BTreeSet::new(),
            unbounded: BTreeSet::new(),
            bound: None,
            open: vec![],
            usability: vec![],
        }
    }
}

/// Analyzes no steps and says so.
pub struct NoSteps;

const NO_STEPS: &str = "this version does not analyze steps";

impl StepAnalysis for NoSteps {
    fn preserve(&self, _: &mut Engine, candidates: &[Candidate]) -> Result<Vec<Settled>, VerifyError> {
        let one = |c: &Candidate| {
            let what = match (&c.base, c.claim.timing) {
                (Base::Holds(_), _) => "it holds at every start, but later worlds are not covered",
                (_, Timing::Behavior) => "it is about histories or occurrences",
                (_, Timing::Attempt) => "it is about attempts of an effect",
                _ => "it is about changes between worlds",
            };
            Settled::Open(Limitation::new(Limit::Steps, format!("{what}; {NO_STEPS}")))
        };
        Ok(candidates.iter().map(one).collect())
    }

    fn method_goal(&self, _: &mut Engine, _: &[&Method], _: &Clause<Expr>) -> Result<Settled, VerifyError> {
        Ok(Settled::Open(Limitation::new(Limit::Steps, format!("it is about invocations; {NO_STEPS}"))))
    }

    fn feasibility(&self, engine: &mut Engine, _: &[&Claim]) -> Result<Feasibility, VerifyError> {
        let count = engine.m.methods.iter().filter(|m| !m.is_abstract).count();
        let check = match count {
            0 => Check::new(Status::Passed, "no actions"),
            _ => Check::new(Status::NotRun, format!("{count} actions; {NO_STEPS} ({})", Limit::Steps.code())),
        };
        Ok(Feasibility::new(check))
    }
}

/// Check a model with what this version can analyze.
pub fn verify(m: &Model, options: &Options) -> Result<Outcome, VerifyError> {
    verify_with(m, options, &crate::steps::Steps::default())
}

/// Results for the copies of one goal, equal in verdict to those of [`verify`], but without what
/// does not bear on them. `None` where only the whole analysis can tell.
///
/// `alone` leaves out the other goals. Then only a proof or a counterexample counts, because another
/// goal could be the lemma that is missing.
pub(crate) fn judge_goal(
    m: &Model,
    options: &Options,
    claim: &str,
    alone: bool,
) -> Result<Option<Vec<ClaimResult>>, VerifyError> {
    let steps = crate::steps::Steps::default();
    let run = || patience::with(options.timeout, || goal_once(m, options, claim, alone, &steps));
    shielded(run).unwrap_or(Ok(None))
}

fn goal_once(
    m: &Model,
    options: &Options,
    claim: &str,
    alone: bool,
    steps: &dyn StepAnalysis,
) -> Result<Option<Vec<ClaimResult>>, VerifyError> {
    let goals: Vec<&Claim> = m.claims.iter().filter(|c| c.kind == ClaimKind::Requires).collect();
    let asked: Vec<&Claim> = goals.iter().copied().filter(|c| c.id == claim || c.declaration == claim).collect();
    if asked.is_empty() || options.world.is_some() {
        return Ok(None);
    }
    let off = withdrawn(m, options)?;
    let mut run = Run { engine: Engine::new(m, options, off)?, steps, results: BTreeMap::new() };
    if run.consistency(&mut 0)?.0.status != Status::Passed {
        return Ok(None);
    }
    let needed = |c: &&Claim| !alone || matches!(c.scope, ClaimScope::Given(_)) || asked.iter().any(|a| a.id == c.id);
    let judged: Vec<&Claim> = goals.iter().copied().filter(needed).collect();
    run.judge(&judged)?;
    let Some(found) = asked.iter().map(|c| run.results.get(&c.id).cloned()).collect::<Option<Vec<_>>>() else {
        return Ok(None);
    };
    let is = |r: &ClaimResult| matches!(r.verdict, Some(Verdict::Satisfied(_)));
    if found.iter().any(|r| matches!(r.verdict, Some(Verdict::Violated(_)))) {
        return Ok(Some(found));
    }
    if !found.iter().all(is) {
        return Ok((!alone).then_some(found));
    }
    // `Run::reconsider` takes back a proof only because of a method that cannot do what it has to: one
    // of which the proof uses a clause, one that may not do it, or one whose success the goal is about.
    let auth = Authority::with(m, run.engine.policies());
    let used: BTreeSet<&String> = found.iter().flat_map(|r| &r.supports).collect();
    let mut suspects: BTreeSet<MethodId> =
        m.methods.iter().filter(|x| clauses(x, true).iter().any(|id| used.contains(id))).map(|x| x.id).collect();
    suspects.extend(
        auth.findings().iter().filter(|f| matches!(f, Finding::ForbiddenRequiredAction { .. })).map(|f| f.method()),
    );
    for c in &asked {
        suspects.extend(successes(&auth, &as_formula(m, c).formula).into_iter().flat_map(|s| s.of));
    }
    let open: Vec<&Claim> = goals
        .iter()
        .copied()
        .filter(|c| matches!(c.timing, Timing::World | Timing::Stable) && !run.proved(&c.id))
        .collect();
    for x in suspects {
        if !steps.has_no_conflict(&mut run.engine, &open, x)? {
            return Ok(None);
        }
    }
    Ok(Some(found))
}

/// Stands in for an analysis that failed: it settles nothing.
struct Failed(Limitation);

impl Failed {
    fn limitation(&self) -> Limitation {
        let text = self.0.text.replacen("internal error:", "internal error in the analysis of steps:", 1);
        Limitation::new(self.0.code, text)
    }
}

impl StepAnalysis for Failed {
    fn preserve(&self, _: &mut Engine, candidates: &[Candidate]) -> Result<Vec<Settled>, VerifyError> {
        Ok(candidates.iter().map(|_| Settled::Open(self.limitation())).collect())
    }

    fn method_goal(&self, _: &mut Engine, _: &[&Method], _: &Clause<Expr>) -> Result<Settled, VerifyError> {
        Ok(Settled::Open(self.limitation()))
    }

    fn feasibility(&self, _: &mut Engine, _: &[&Claim]) -> Result<Feasibility, VerifyError> {
        let why = self.limitation();
        Ok(Feasibility::new(Check::new(Status::Inconclusive, format!("{} ({})", why.text, why.code.code()))))
    }
}

/// [`verify_once`], where a defect that panics costs results and never makes any. What was asserted
/// before the panic is discarded with its sessions.
fn verify_shielded(m: &Model, options: &Options, steps: &dyn StepAnalysis) -> Result<Outcome, VerifyError> {
    let run =
        |steps: &dyn StepAnalysis| shielded(|| patience::with(options.timeout, || verify_once(m, options, steps)));
    match run(steps) {
        Ok(out) => out,
        Err(why) => match run(&Failed(why)) {
            Ok(out) => out,
            Err(why) => nothing(m, options, &why),
        },
    }
}

/// The analysis that the options ask for. With `--no-assumptions` it is made for the design as it is,
/// without the marked restrictions, without the marked grants and demands and without both, and
/// [`assumptions::strict`] says what stands.
fn verify_marked(m: &Model, options: &Options, steps: &dyn StepAnalysis) -> Result<Outcome, VerifyError> {
    if !options.no_assumptions || assumptions::premises(m).is_empty() {
        return verify_shielded(m, options, steps);
    }
    let as_it_is = Options { no_assumptions: false, ..options.clone() };
    let plain = verify_shielded(m, &as_it_is, steps)?;
    let restricted = !assumptions::restrictions(m).is_empty();
    let unrestricted = restricted.then(|| verify_shielded(m, options, steps)).transpose()?;
    let granted = assumptions::grants_and_demands(m);
    let (mut ungranted, mut unmarked) = (None, None);
    if !granted.is_empty() {
        let without: Vec<String> = options.without.iter().cloned().chain(granted).collect();
        ungranted = Some(verify_shielded(m, &Options { without: without.clone(), ..as_it_is }, steps)?);
        if restricted {
            unmarked = Some(verify_shielded(m, &Options { without, ..options.clone() }, steps)?);
        }
    }
    Ok(assumptions::strict(m, assumptions::Analyses { plain, unrestricted, ungranted, unmarked }))
}

/// The outcome when nothing could be analyzed.
fn nothing(m: &Model, options: &Options, limitation: &Limitation) -> Result<Outcome, VerifyError> {
    let wanted = |id: &str, declaration: &str| options.claim.as_ref().is_none_or(|c| c == id || c == declaration);
    let mut claims: Vec<ClaimResult> = vec![];
    for c in m.claims.iter().filter(|c| wanted(&c.id, &c.declaration)) {
        let mut r = result_of(c);
        if c.kind == ClaimKind::Requires {
            r.unsupported(limitation.clone());
        }
        claims.push(r);
    }
    for goal in m.methods.iter().flat_map(|x| &x.contract.requires).filter(|g| wanted(&g.id, &g.id)) {
        if claims.iter().all(|r| r.id != goal.id) {
            let mut r = ClaimResult::new(&goal.id, Kind::Goal, &goal.text, goal.span);
            r.unsupported(limitation.clone());
            claims.push(r);
        }
    }
    let check = || Check::new(Status::Inconclusive, format!("{} ({})", limitation.text, limitation.code.code()));
    let checks = m.checks.iter().filter(|c| wanted(&c.claim, &c.claim));
    let dependency_checks = checks
        .map(|c| DependencyCheck { claim: c.claim.clone(), without: c.without.clone(), check: check() })
        .collect();
    let solver = SolverInfo { version: String::new(), checks: 0 };
    Ok(Outcome {
        consistency: check(),
        feasibility: check(),
        stuck: vec![],
        no_success: vec![],
        unbounded: vec![],
        feasibility_bound: None,
        usability: vec![],
        claims,
        dependency_checks,
        not_applicable: vec![],
        assumptions: vec![],
        solver,
    })
}

pub fn verify_with(m: &Model, options: &Options, steps: &dyn StepAnalysis) -> Result<Outcome, VerifyError> {
    let mut out = verify_marked(m, options, steps)?;
    if options.open_inventories && options.world.is_none() {
        let closed = verify_marked(m, &Options { open_inventories: false, ..options.clone() }, steps)?;
        out.solver.checks += closed.solver.checks;
        for r in out.claims.iter_mut().filter(|r| matches!(r.kind, Kind::Goal | Kind::Given)) {
            if let Some(before) = closed.claims.iter().find(|c| c.id == r.id) {
                let check = survival(m, before, r);
                r.judgments.push(Judgment { name: "open inventories".into(), check });
            }
        }
    }
    Ok(out)
}

/// What became of a claim when inventories and seals were withdrawn.
fn survival(m: &Model, before: &ClaimResult, now: &ClaimResult) -> Check {
    let satisfied = |r: &ClaimResult| matches!(r.verdict, Some(Verdict::Satisfied(_)));
    if !satisfied(before) {
        return Check::new(Status::NotApplicable, "it is not proved with inventories and seals either");
    }
    if satisfied(now) {
        return Check::new(Status::Passed, "it survives without inventories and seals");
    }
    let bounds: BTreeSet<&str> = m
        .seals
        .iter()
        .filter(|s| s.kind.is_inventory())
        .map(|s| s.id.as_str())
        .chain(m.inventories.iter().map(|i| i.id.as_str()))
        .collect();
    let used: Vec<&str> = before.supports.iter().map(String::as_str).filter(|id| bounds.contains(id)).collect();
    let used = if used.is_empty() { "inventories and seals".to_string() } else { used.join(", ") };
    match now.verdict {
        Some(Verdict::Violated(_)) => Check::new(Status::Failed, format!("it depended on {used}")),
        _ => Check::new(Status::Inconclusive, format!("its proof used {used}, and no other was found")),
    }
}

fn verify_once(m: &Model, options: &Options, steps: &dyn StepAnalysis) -> Result<Outcome, VerifyError> {
    let off = withdrawn(m, options)?;
    let selected = |c: &Claim| options.claim.as_ref().is_none_or(|id| c.id == *id || c.declaration == *id);
    let clause = |id: &str| options.claim.as_ref().is_none_or(|want| want == id);
    if let Some(id) = &options.claim {
        let clauses = m.methods.iter().flat_map(|m| m.contract.requires.iter().chain(&m.contract.ensures));
        if !m.claims.iter().any(selected)
            && !clauses.into_iter().any(|c| c.id == *id)
            && !m.methods.iter().any(|m| m.path == *id)
        {
            return Err(VerifyError::Id(format!("no claim `{id}` in this design")));
        }
    }

    let mut run = Run { engine: Engine::new(m, options, off.clone())?, steps, results: BTreeMap::new() };
    let mut checks = 0;
    let (mut consistency, mut conflict) = run.consistency(&mut checks)?;
    let goals: Vec<&Claim> = m.claims.iter().filter(|c| c.kind == ClaimKind::Requires).collect();
    let mut blocked = consistency.status == Status::Failed && !run.engine.is_snapshot();
    if !blocked {
        let waiting = run.engine.omitted.len();
        run.judge(&goals)?;
        // A constraint that reads a binding could not be used before its goal was proved.
        if consistency.status == Status::Inconclusive && run.engine.omitted.len() < waiting {
            (consistency, conflict) = run.consistency(&mut checks)?;
            blocked = consistency.status == Status::Failed && !run.engine.is_snapshot();
            if !conflict.is_empty() && !blocked {
                // Those of the snapshot that contradict it are withdrawn by now.
                run.results.clear();
                run.judge(&goals)?;
            }
        }
    }
    if blocked {
        for c in &goals {
            let mut r = result_of(c);
            r.unsupported(Limitation::new(
                Limit::Conflict,
                format!("no admitted start: {} contradict each other", conflict.join(", ")),
            ));
            run.results.insert(c.id.clone(), r);
        }
    }

    let feasibility = if run.engine.is_snapshot() {
        Feasibility::new(Check::new(Status::NotApplicable, "a snapshot has no operations"))
    } else if blocked {
        Feasibility::new(Check::new(Status::NotApplicable, "there is no admitted start"))
    } else {
        let open: Vec<&Claim> = goals
            .iter()
            .copied()
            .filter(|c| matches!(c.timing, Timing::World | Timing::Stable) && !run.proved(&c.id))
            .collect();
        steps.feasibility(&mut run.engine, &open)?
    };
    // What a method would have to do and cannot, supports nothing.
    let mut relaxed = run.reconsider(&feasibility, &off, &mut checks)?;

    let mut claims = vec![];
    let mut not_applicable = vec![];
    for c in m.claims.iter().filter(|c| selected(c)) {
        if c.kind == ClaimKind::Ensures {
            let mut r = result_of(c);
            if off.contains(&c.id) {
                r.judge("in force", Status::NotApplicable, "withdrawn for this run");
            }
            if conflict.contains(&c.id) {
                r.verdict = Some(Verdict::Conflicted);
                let detail =
                    if run.engine.is_snapshot() { "contradicts the observations" } else { "part of a contradiction" };
                r.judge("consistency", Status::Failed, detail);
            }
            claims.push(r);
        } else if let Some(r) = run.results.remove(&c.id) {
            claims.push(r);
        } else {
            not_applicable.push(c.id.clone());
        }
    }
    let mut seen = BTreeSet::new();
    for method in &m.methods {
        for goal in method.contract.requires.iter().filter(|g| clause(&g.id)) {
            if !seen.insert(goal.id.clone()) {
                continue;
            }
            if run.engine.is_snapshot() {
                not_applicable.push(goal.id.clone());
                continue;
            }
            let mut r = ClaimResult::new(&goal.id, Kind::Goal, &goal.text, goal.span);
            if blocked {
                r.unsupported(Limitation::new(Limit::Conflict, "the model has no admitted start"));
            } else {
                let carriers: Vec<&Method> =
                    m.methods.iter().filter(|m| m.contract.requires.iter().any(|g| g.id == goal.id)).collect();
                let settled = steps.method_goal(&mut run.engine, &carriers, goal)?;
                run.settle(&mut r, settled);
                run.rests(&goal.id, &goal.body, &mut r);
                let conflict = carriers.iter().find(|x| feasibility.conflicts.iter().any(|c| c.id == x.path));
                let lives = carriers.iter().any(|x| feasibility.succeeds.contains(&x.path));
                if matches!(r.verdict, Some(Verdict::Satisfied(_))) {
                    r.vacuity = Some(if lives { Vacuity::Applies } else { Vacuity::Unknown });
                    if carriers.iter().all(|x| feasibility.no_success.contains(&x.path)) {
                        r.vacuity = Some(Vacuity::Vacuous);
                    }
                    if let (Some(x), false) = (conflict, lives) {
                        r.vacuity = None;
                        r.unestablished = vec![x.path.clone()];
                        r.unsupported(Limitation::new(
                            Limit::Conflict,
                            format!("it holds only because {} can never succeed", x.path),
                        ));
                    }
                    let rests = |r: &ClaimResult, on: &Relaxed| {
                        on.forbidden || r.supports.iter().any(|id| on.clauses.contains(id))
                    };
                    if let Some(other) = relaxed.as_mut().filter(|on| conflict.is_none() && rests(&r, on)) {
                        let mut kept = true;
                        for run in &mut other.runs {
                            kept = kept
                                && matches!(
                                    steps.method_goal(&mut run.engine, &carriers, goal)?,
                                    Settled::ProvedFor(..)
                                );
                        }
                        if !kept {
                            r.vacuity = None;
                            r.unestablished = other.methods.clone();
                            r.unsupported(Limitation::new(
                                Limit::Conflict,
                                format!("the only proof uses a promise that {} cannot keep", other.methods.join(", ")),
                            ));
                        }
                    }
                }
            }
            claims.push(r);
        }
    }
    claims.extend(feasibility.conflicts.into_iter().chain(feasibility.open).filter(|r| clause(&r.id)));

    let mut dependency_checks = vec![];
    for c in m.checks.iter().filter(|c| clause(&c.claim)) {
        let _phase = profile::span("dependency check");
        let established = claims.iter().filter(|r| r.id == c.claim || r.id.starts_with(&format!("{}@", c.claim)));
        let established: Vec<&ClaimResult> = established.collect();
        dependency_checks.push(DependencyCheck {
            claim: c.claim.clone(),
            without: c.without.clone(),
            check: run.dependency(c, &established, &off, &mut checks)?,
        });
    }

    crate::usable::label_gaps(m, &mut claims);
    let mut usability = feasibility.usability;
    usability.extend(crate::usable::unused(m, &Authority::with(m, run.engine.policies().for_proofs())));
    let solver =
        SolverInfo { version: run.engine.prover.session.version().into(), checks: checks + run.engine.checks() };
    Ok(Outcome {
        consistency,
        feasibility: feasibility.check,
        stuck: feasibility.stuck,
        no_success: feasibility.no_success,
        unbounded: feasibility.unbounded.into_iter().collect(),
        feasibility_bound: feasibility.bound,
        usability,
        claims,
        dependency_checks,
        not_applicable,
        assumptions: assumptions::listed(m),
        solver,
    })
}

/// Ids of all premises that the options withdraw.
pub(crate) fn withdrawn(m: &Model, options: &Options) -> Result<BTreeSet<String>, VerifyError> {
    let mut off = BTreeSet::new();
    for id in &options.without {
        off.extend(premises(m, id)?);
    }
    if options.no_assumptions {
        off.extend(assumptions::restrictions(m).into_iter().map(String::from));
    }
    if options.open_inventories {
        off.extend(m.seals.iter().filter(|s| s.kind.is_inventory()).map(|s| s.id.clone()));
        off.extend(m.inventories.iter().map(|i| i.id.clone()));
    }
    Ok(off)
}

/// The premises that `id` names: a constraint in all its copies, a clause, policy, inventory or seal.
fn premises(m: &Model, id: &str) -> Result<Vec<String>, VerifyError> {
    let named: Vec<&Claim> = m.claims_named(id).collect();
    if named.iter().any(|c| c.kind == ClaimKind::Requires) {
        return Err(VerifyError::Id(format!("`{id}` is a goal, so nothing rests on it as a premise")));
    }
    if !named.is_empty() {
        return Ok(named.into_iter().map(|c| c.id.clone()).collect());
    }
    let mut ids: BTreeSet<&str> = BTreeSet::new();
    ids.extend(m.seals.iter().map(|s| s.id.as_str()));
    ids.extend(m.inventories.iter().map(|i| i.id.as_str()));
    ids.extend(m.policies.iter().map(|p| p.id.as_str()));
    for c in m.methods.iter().map(|m| &m.contract) {
        ids.extend(c.accepts.iter().map(|x| x.id.as_str()));
        ids.extend(c.rejects.iter().map(|x| x.id.as_str()));
        ids.extend(c.ensures.iter().map(|x| x.id.as_str()));
        ids.extend(c.returns.iter().map(|x| x.id.as_str()));
        ids.extend(c.frames.iter().map(|x| x.id.as_str()));
        ids.extend(c.calls.iter().map(|x| x.id.as_str()));
        ids.extend(c.emissions.iter().map(|x| x.id.as_str()));
        ids.extend(c.bounds.iter().map(|x| x.id.as_str()));
        ids.extend(c.restrictions.iter().map(|x| x.id.as_str()));
        ids.extend(c.policies.iter().map(|x| x.id.as_str()));
    }
    if ids.contains(id) {
        return Ok(vec![id.into()]);
    }
    Err(VerifyError::Id(format!("no constraint, clause, policy, inventory or seal `{id}` in this design")))
}

fn result_of(c: &Claim) -> ClaimResult {
    let kind = match (c.kind, c.scope) {
        (ClaimKind::Ensures, _) => Kind::Constraint,
        (_, ClaimScope::Given(_)) => Kind::Given,
        _ => Kind::Goal,
    };
    ClaimResult::new(&c.id, kind, &c.text, c.span)
}

/// The analysis without what conflicting methods promise.
struct Relaxed<'m, 's> {
    /// One for each way.
    runs: Vec<Run<'m, 's>>,
    /// Ids of everything that these methods say of themselves.
    clauses: BTreeSet<String>,
    /// Some of them have to do what they may not do.
    forbidden: bool,
    methods: Vec<String>,
}

/// Ids of what a method promises, and with `frames` also of what bounds it.
fn clauses(x: &Method, frames: bool) -> Vec<String> {
    let c = &x.contract;
    let mut out: Vec<&String> = c
        .ensures
        .iter()
        .map(|c| &c.id)
        .chain(c.returns.iter().map(|c| &c.id))
        .chain(c.calls.iter().map(|c| &c.id))
        .chain(c.emissions.iter().map(|c| &c.id))
        .collect();
    if frames {
        out.extend(
            c.frames
                .iter()
                .map(|c| &c.id)
                .chain(c.bounds.iter().map(|c| &c.id))
                .chain(c.restrictions.iter().map(|c| &c.id))
                .chain(c.policies.iter().map(|c| &c.id)),
        );
    }
    out.into_iter().cloned().collect()
}

/// Promises of a method of which subsets are tried.
const PROMISES: usize = 5;
/// Ways to withdraw promises that are tried separately.
const WAYS: usize = 8;

fn promises(x: &Method) -> BTreeSet<String> {
    x.contract.ensures.iter().map(|c| c.id.clone()).chain(x.contract.returns.iter().map(|c| c.id.clone())).collect()
}

pub(crate) struct Run<'m, 's> {
    pub(crate) engine: Engine<'m>,
    pub(crate) steps: &'s dyn StepAnalysis,
    pub(crate) results: BTreeMap<String, ClaimResult>,
}

impl<'m, 's> Run<'m, 's> {
    // ---- Start ----

    /// Whether the constraints have a model, and otherwise ids of constraints that contradict each
    /// other. For a snapshot these are withdrawn, so that the goals are judged by what was seen.
    fn consistency(&mut self, checks: &mut usize) -> Result<(Check, Vec<String>), VerifyError> {
        let _phase = profile::span("consistency");
        let (mut conflict, mut failed) = (vec![], None);
        loop {
            let e = &mut self.engine;
            let start = e.start();
            let check = match e.searcher.find(e.w.1, &start)? {
                Search::Found(_) if !e.omitted.is_empty() => Check::new(
                    Status::Inconclusive,
                    format!("not all constraints could be used: {} ({})", e.omitted_text(), Limit::Constraint.code()),
                ),
                Search::Found(mut w) => {
                    if let Some(seen) = e.options.world.as_ref().or(e.options.start.as_ref()) {
                        w.rename(e.layout(), &seen.names());
                    }
                    let what = if e.is_snapshot() { "the observations fit the constraints" } else { "a start exists" };
                    Check::new(Status::Passed, format!("{what}, for example with {}", describe(&w)))
                }
                bounded => match e.prove(&start, &Term::fals())? {
                    Attempt::Proved(p) => {
                        let ids: Vec<String> = p.premises().to_vec();
                        let what = match (e.is_snapshot(), ids.is_empty()) {
                            (_, true) => "the observations contradict the declarations".to_string(),
                            (true, _) => format!("the observations contradict {}", ids.join(", ")),
                            (false, _) => format!("no start satisfies {}", ids.join(", ")),
                        };
                        failed.get_or_insert(what);
                        conflict.extend(ids.iter().cloned());
                        if e.is_snapshot() && !ids.is_empty() {
                            let mut off = e.off.clone();
                            off.extend(ids);
                            *checks += e.checks();
                            self.engine = Engine::new(e.m, e.options, off)?;
                            continue;
                        }
                        Check::new(Status::Failed, "")
                    }
                    Attempt::Refuted => {
                        let text = format!(
                            "only worlds with more than {} objects per type could satisfy the constraints",
                            e.searcher.scope
                        );
                        Check::new(Status::Inconclusive, format!("{text} ({})", Limit::Scope.code()))
                    }
                    Attempt::Unknown(why) => {
                        let tried = if let Search::Unknown(w) = bounded { format!("{w}, then {why}") } else { why };
                        Check::new(
                            Status::Inconclusive,
                            format!("the solver could not decide: {tried} ({})", Limit::Solver.code()),
                        )
                    }
                },
            };
            return Ok((failed.map_or(check, |what| Check::new(Status::Failed, what)), conflict));
        }
    }

    // ---- Goals ----

    pub(crate) fn judge(&mut self, goals: &[&'m Claim]) -> Result<(), VerifyError> {
        let m = self.engine.m;
        for g in given_order(m) {
            let own: Vec<&'m Claim> = goals.iter().copied().filter(|c| c.scope == ClaimScope::Given(g)).collect();
            let at_start = self.batch(&own)?;
            let everywhere = own.iter().all(|c| {
                matches!(self.results.get(&c.id).and_then(|r| r.verdict.as_ref()), Some(Verdict::Satisfied(_)))
            });
            if !own.is_empty() && (everywhere || at_start) {
                if own.iter().any(|c| self.results.get(&c.id).is_some_and(|r| !r.assumptions_relied_on.is_empty())) {
                    self.engine.assuming.insert(format!("{}#given", m.given(g).path));
                }
                self.engine.establish(g, everywhere)?;
            }
        }
        let rest: Vec<&'m Claim> = goals.iter().copied().filter(|c| !matches!(c.scope, ClaimScope::Given(_))).collect();
        self.batch(&rest)?;
        Ok(())
    }

    /// Judge goals together. Returns whether all of them hold at least at every start.
    fn batch(&mut self, goals: &[&'m Claim]) -> Result<bool, VerifyError> {
        let (mut open, mut results, mut all) = (vec![], vec![], true);
        for c in goals {
            let mut r = result_of(c);
            if self.engine.is_snapshot() {
                if self.engine.when(c) == When::Never {
                    all = false;
                    continue;
                }
                self.audit(c, &mut r)?;
                all &= matches!(r.verdict, Some(Verdict::Satisfied(_)));
            } else if let Some(base) = self.base(c, &mut r)? {
                open.push(Candidate { claim: c, base });
                results.push(r);
                continue;
            } else {
                all &= matches!(r.verdict, Some(Verdict::Satisfied(_)));
            }
            self.finish(c, r)?;
        }
        if !open.is_empty() {
            let settled = self.steps.preserve(&mut self.engine, &open)?;
            assert_eq!(settled.len(), open.len(), "one result per candidate");
            for ((candidate, mut r), settled) in open.iter().zip(results).zip(settled) {
                self.settle(&mut r, settled);
                all &= matches!(candidate.base, Base::Holds(_)) && !matches!(r.verdict, Some(Verdict::Violated(_)));
                self.finish(candidate.claim, r)?;
            }
        }
        Ok(all)
    }

    /// Everything one-world reasoning can say about a goal. `None` when it settles the goal.
    fn base(&mut self, c: &'m Claim, r: &mut ClaimResult) -> Result<Option<Base>, VerifyError> {
        let _phase = profile::span("base");
        let when = self.engine.when(c);
        if when == When::Never {
            return Ok(Some(Base::NotAtStart));
        }
        let searched = self.engine.refute_at_start(c)?;
        if let StartSearch::Found(refutation) = searched {
            r.judge("base", Status::Failed, "an admitted start breaks it");
            r.verdict = Some(Verdict::Violated(*refutation));
            return Ok(None);
        }
        let goal = match self.engine.claim_term(c, false, true) {
            Ok(t) => t,
            Err(why) => {
                let code = if matches!(why, Blocked::Large(_)) { Limit::Scope } else { Limit::Steps };
                r.unsupported(Limitation::new(code, blocked_text(self.engine.m, &why)));
                return Ok(None);
            }
        };
        // Without the hypothesis `first`, this speaks about every committed world.
        let mut last = Attempt::Refuted;
        if when == When::Everywhere {
            last = self.engine.prove(&[], &goal)?;
            if let Attempt::Proved(p) = last {
                let at = if c.timing == Timing::Start {
                    "every admitted start satisfies it"
                } else {
                    "every world that meets the constraints satisfies it"
                };
                r.judge(if c.timing == Timing::Start { "base" } else { "every world" }, Status::Passed, at);
                r.verdict = Some(Verdict::Satisfied(p));
                return Ok(None);
            }
        }
        if !matches!(c.timing, Timing::Start) {
            let start = self.engine.start();
            last = self.engine.prove(&start, &goal)?;
            if let Attempt::Proved(p) = last {
                r.judge("base", Status::Passed, "every admitted start satisfies it");
                if cannot_change(self.engine.m, c) {
                    r.judge("preserved", Status::Passed, "its value never changes");
                    r.verdict = Some(Verdict::Satisfied(p));
                    return Ok(None);
                }
                return Ok(Some(Base::Holds(p)));
            }
        }
        // Neither proved nor refuted.
        let m = self.engine.m;
        let scope = self.engine.searcher.scope;
        let limitation = match (&searched, &last) {
            (StartSearch::Blocked(why @ Blocked::Given(_)), _) => Limitation::new(Limit::Binding, blocked_text(m, why)),
            (StartSearch::Blocked(why @ Blocked::Large(_)), _) => Limitation::new(
                Limit::Scope,
                format!("a start may break it, and the search for one is not possible: {}", blocked_text(m, why)),
            ),
            (StartSearch::Blocked(why), _) => Limitation::new(Limit::Steps, blocked_text(m, why)),
            (StartSearch::Large(why), _) => why.clone(),
            (StartSearch::Untrusted, _) => Limitation::new(
                Limit::Constraint,
                format!("a start breaks it, but these constraints could not be used: {}", self.engine.omitted_text()),
            ),
            (StartSearch::Disagrees(id), _) => {
                Limitation::new(Limit::Replay, format!("evaluation does not confirm the counterexample on {id}"))
            }
            (StartSearch::Unknown(why), _) | (_, Attempt::Unknown(why)) => {
                Limitation::new(Limit::Solver, format!("the solver could not decide: {why}"))
            }
            _ => Limitation::new(
                Limit::Scope,
                format!("a start may break it, but none with up to {scope} objects per type does"),
            ),
        };
        r.judge("base", Status::Inconclusive, limitation.text.clone());
        r.unsupported(limitation);
        Ok(None)
    }

    fn settle(&self, r: &mut ClaimResult, settled: Settled) {
        match settled {
            Settled::Proved(p) => {
                r.judge("steps", Status::Passed, "every step keeps it");
                r.verdict = Some(Verdict::Satisfied(p));
            }
            Settled::ProvedFor(p, entries) => {
                let which = match entries {
                    Entries::Any => "all invocations, from any world",
                    Entries::Reached => "all invocations, given the proved goals",
                    Entries::Committed => "all invocations that are steps of their own",
                };
                r.judge("scope", Status::Passed, which);
                r.verdict = Some(Verdict::Satisfied(p));
            }
            Settled::Shown(p, how, used) => {
                r.judge("histories", Status::Passed, how);
                match used {
                    Some(true) => r.judge("usable", Status::Passed, "a history has a success that it speaks about"),
                    Some(false) => r.judge(
                        "usable",
                        Status::Inconclusive,
                        "no history with a success that it speaks about was found",
                    ),
                    None => {}
                }
                r.verdict = Some(Verdict::Satisfied(p));
            }
            Settled::Refuted(x) => {
                r.judge("steps", Status::Failed, "a history from an admitted start breaks it");
                r.verdict = Some(Verdict::Violated(x));
            }
            Settled::Unreached(l, shown) => {
                r.unreached = Some(*shown);
                self.settle(r, Settled::Open(l));
            }
            Settled::Open(l) => {
                let status = if l.code == Limit::Steps { Status::NotRun } else { Status::Inconclusive };
                r.judge("steps", status, l.text.clone());
                r.unsupported(l);
            }
        }
    }

    /// Fill in what a proof rests on.
    fn rests(&self, declaration: &str, formula: &Expr, r: &mut ClaimResult) {
        let m = self.engine.m;
        let Some(Verdict::Satisfied(proof)) = &r.verdict else { return };
        let mut all = BTreeSet::new();
        for id in proof.premises() {
            all.insert(id.clone());
            if let Some(dependencies) = self.given_results(id) {
                r.dependencies.push(id.clone());
                all.extend(dependencies);
            }
        }
        let assumed = assumptions::premises(m);
        // Which implementation a role has says what the text is about, whatever the solver made of it (D79).
        let mut relations = BTreeSet::new();
        formula.walk(&mut |e| {
            if let ExprKind::Read(id, _) = &e.kind {
                relations.insert(*id);
            }
        });
        let mut open: Vec<_> = relations.iter().copied().collect();
        while let Some(id) = open.pop() {
            let Definition::Derived(cases) = &m.relation(id).definition else { continue };
            cases.iter().for_each(|case| {
                case.body.walk(&mut |e| match &e.kind {
                    ExprKind::Read(id, _) if relations.insert(*id) => open.push(*id),
                    _ => {}
                })
            });
        }
        let texts = all.iter().map(|id| m.claims.iter().find(|x| x.id == *id).map_or(id.as_str(), |x| &x.declaration));
        let texts = texts.chain([declaration]).chain(relations.iter().map(|r| m.relation(*r).path.as_str()));
        let chosen: Vec<String> = texts.filter_map(|id| m.readings.get(id)).flatten().cloned().collect();
        all.extend(chosen);
        r.assumptions_relied_on = all.iter().filter(|id| assumed.contains(id.as_str())).cloned().collect();
        let commits = |id: &String| {
            use Timing::*;
            let compares = |c: &Claim| matches!(c.timing, Arrival | StartOrArrival | Step);
            m.claims.iter().any(|c| c.id == *id && c.kind == ClaimKind::Ensures && compares(c))
        };
        r.transaction_boundaries = all.iter().filter(|id| commits(id)).cloned().collect();
        r.supports = all.into_iter().collect();
    }

    /// Fill in supports, dependencies and vacuity, and store the result.
    fn finish(&mut self, c: &'m Claim, mut r: ClaimResult) -> Result<(), VerifyError> {
        let m = self.engine.m;
        self.rests(&c.declaration, &c.formula, &mut r);
        if let Some(Verdict::Satisfied(_)) = &r.verdict {
            r.vacuity = self.vacuity(c)?;
            if !self.engine.is_snapshot() && c.timing == Timing::World {
                self.engine.proven.push((c, r.supports.clone()));
            }
        }
        if matches!(r.verdict, Some(Verdict::Unsupported)) {
            r.unestablished = givens_of(m, &c.formula)
                .into_iter()
                .map(|g| format!("{}#given", m.given(g).path))
                .filter(|id| *id != c.declaration && !self.is_satisfied(id))
                .collect();
        }
        self.results.insert(c.id.clone(), r);
        Ok(())
    }

    fn proved(&self, id: &str) -> bool {
        matches!(self.results.get(id).and_then(|r| r.verdict.as_ref()), Some(Verdict::Satisfied(_)))
    }

    /// Some methods cannot do what they promise, and a proof that uses that proves too much. Prove
    /// the goals that may rest on it again without enough of the promises for the rest to be possible,
    /// in each way to choose them. Returns the analyses without these promises.
    fn reconsider(
        &mut self,
        found: &Feasibility,
        off: &BTreeSet<String>,
        checks: &mut usize,
    ) -> Result<Option<Relaxed<'m, 's>>, VerifyError> {
        let m = self.engine.m;
        let broken: Vec<&Method> =
            found.conflicts.iter().filter_map(|r| m.methods.iter().find(|x| x.path == r.id)).collect();
        if broken.is_empty() {
            return Ok(None);
        }
        let _phase = profile::span("reconsider");
        // No clause of its own need take part in the reason why it may not do what it has to.
        let auth = Authority::with(m, self.engine.policies());
        let forbidden = auth
            .findings()
            .iter()
            .any(|f| matches!(f, Finding::ForbiddenRequiredAction { .. }) && broken.iter().any(|x| x.id == f.method()));
        let all: BTreeSet<String> = broken.iter().flat_map(|x| clauses(x, true)).collect();
        let shaky: Vec<&Claim> = m
            .claims
            .iter()
            .filter(|c| {
                self.proved(&c.id) && (forbidden || self.results[&c.id].supports.iter().any(|s| all.contains(s)))
            })
            .collect();
        let methods = m.methods.iter().any(|x| !x.contract.requires.is_empty());
        let infeasible = |x: &&Method| {
            found.conflicts.iter().any(|r| r.id == x.path && r.judgments.iter().any(|j| j.name == "feasible"))
        };
        let mut ways: Vec<BTreeSet<String>> = vec![BTreeSet::new()];
        for x in broken.iter().filter(|_| methods || !shaky.is_empty()) {
            let mut own = if infeasible(x) { self.ways_out(x, off, checks)? } else { vec![] };
            // Nothing is to rest on what it says of its outcome, even where that is not the trouble.
            if !own.iter().any(|w| promises(x).is_subset(w)) {
                own.push(promises(x));
            }
            ways = ways.iter().flat_map(|w| own.iter().map(move |o| w.union(o).cloned().collect())).collect();
        }
        if ways.len() > WAYS {
            ways = vec![ways.into_iter().flatten().collect()];
        }
        let mut runs = vec![];
        for way in ways.into_iter().filter(|w| !w.is_empty()) {
            let off = off.union(&way).cloned().collect();
            let mut run =
                Run { engine: Engine::new(m, self.engine.options, off)?, steps: self.steps, results: BTreeMap::new() };
            run.judge(&m.claims.iter().filter(|c| c.kind == ClaimKind::Requires).collect::<Vec<_>>())?;
            *checks += run.engine.checks();
            runs.push(run);
        }
        let never: BTreeSet<MethodId> =
            broken.iter().filter(|x| infeasible(x) && !found.succeeds.contains(&x.path)).map(|x| x.id).collect();
        // A step of a claim is never a call inside of another step, so a success there does not count.
        let mut never_outer: Option<BTreeSet<MethodId>> = None;
        for c in shaky {
            let mut idle = None;
            for s in successes(&auth, &as_formula(m, c).formula).into_iter().filter(|s| !s.of.is_empty()) {
                if s.outer && never_outer.is_none() {
                    let mut hunt = Hunt::new(crate::steps::setting(&self.engine));
                    let mut out = never.clone();
                    for x in broken.iter().filter(|x| infeasible(x) && !never.contains(&x.id)) {
                        let own = |h: &History, _: &Setting, k: usize| Ok(h.outer_success(k, x.id));
                        if !matches!(sized(|| hunt.reaches(1, &own)), Ok(Ok(Some(_)))) {
                            out.insert(x.id);
                        }
                    }
                    *checks += hunt.checks();
                    never_outer = Some(out);
                }
                let known = never_outer.as_ref().filter(|_| s.outer).unwrap_or(&never);
                if s.of.is_subset(known) {
                    let all = s.of.is_subset(&never);
                    idle = Some((s.of, all));
                    break;
                }
            }
            let r = match idle {
                None if runs.iter().all(|run| run.proved(&c.id)) => {
                    runs.first().map_or_else(|| self.results[&c.id].clone(), |run| run.results[&c.id].clone())
                }
                _ => {
                    let mut r = result_of(c);
                    let used = &self.results[&c.id].supports;
                    let names = |of: &dyn Fn(&&&Method) -> bool| {
                        broken.iter().filter(of).map(|x| x.path.clone()).collect::<Vec<_>>()
                    };
                    let (who, why) = if let Some((of, all)) = &idle {
                        let who = names(&|x| of.contains(&x.id));
                        let what = if *all {
                            "can never succeed"
                        } else {
                            "never does so as a step of its own, as far as was searched"
                        };
                        let why = format!("it speaks only of successes of {}, which {what}", who.join(", "));
                        (who, why)
                    } else {
                        let mut who = names(&|x| clauses(x, true).iter().any(|id| used.contains(id)));
                        if who.is_empty() {
                            who = names(&|_| true);
                        }
                        let why = format!("the only proof uses a promise that {} cannot keep", who.join(", "));
                        (who, why)
                    };
                    r.unestablished = who;
                    r.judge("without broken promises", Status::Inconclusive, &*why);
                    r.unsupported(Limitation::new(Limit::Conflict, why));
                    r
                }
            };
            self.results.insert(c.id.clone(), r);
        }
        let results = &self.results;
        self.engine.proven.retain_mut(|(c, on)| match &results[&c.id] {
            ClaimResult { verdict: Some(Verdict::Satisfied(_)), supports, .. } => {
                on.clone_from(supports);
                true
            }
            _ => false,
        });
        Ok(Some(Relaxed { runs, clauses: all, forbidden, methods: broken.iter().map(|x| x.path.clone()).collect() }))
    }

    /// Sets of promises, none larger than it has to be, without each of which the method could do the
    /// rest.
    fn ways_out(
        &self,
        x: &Method,
        off: &BTreeSet<String>,
        checks: &mut usize,
    ) -> Result<Vec<BTreeSet<String>>, VerifyError> {
        let m = self.engine.m;
        let all: Vec<String> =
            clauses(x, false).into_iter().filter(|id| !off.contains(id)).collect::<BTreeSet<_>>().into_iter().collect();
        let open: Vec<&Claim> = m
            .claims
            .iter()
            .filter(|c| c.kind == ClaimKind::Requires && matches!(c.timing, Timing::World | Timing::Stable))
            .collect();
        let mut out: Vec<BTreeSet<String>> = vec![];
        if all.len() <= PROMISES {
            let mut choices: Vec<u32> = (1..1u32 << all.len()).collect();
            choices.sort_by_key(|c| c.count_ones());
            for choice in choices {
                let way: BTreeSet<String> =
                    all.iter().enumerate().filter(|(i, _)| choice & (1 << i) != 0).map(|(_, id)| id.clone()).collect();
                if out.iter().any(|w| w.is_subset(&way)) {
                    continue;
                }
                let mut engine = Engine::new(m, self.engine.options, off.union(&way).cloned().collect())?;
                if self.steps.is_feasible(&mut engine, &open, x.id)? {
                    out.push(way);
                }
                *checks += engine.checks();
            }
        }
        // What contradicts itself may also be what it is allowed to do.
        Ok(if out.is_empty() { vec![clauses(x, true).into_iter().collect()] } else { out })
    }

    fn copies<'a>(&'a self, declaration: &'a str) -> impl Iterator<Item = &'a ClaimResult> + 'a {
        self.engine
            .m
            .claims
            .iter()
            .filter(move |c| c.declaration == declaration)
            .filter_map(|c| self.results.get(&c.id))
    }

    fn is_satisfied(&self, declaration: &str) -> bool {
        self.copies(declaration).next().is_some()
            && self.copies(declaration).all(|r| matches!(r.verdict, Some(Verdict::Satisfied(_))))
    }

    /// For the goal of a singular given: what its proof rests on.
    fn given_results(&self, id: &str) -> Option<Vec<String>> {
        id.ends_with("#given").then(|| self.copies(id).flat_map(|r| r.supports.clone()).collect())
    }

    /// Whether the claim ever applies to anything.
    fn vacuity(&mut self, c: &Claim) -> Result<Option<Vacuity>, VerifyError> {
        let _phase = profile::span("vacuity");
        let e = &mut self.engine;
        let start = e.when(c) == When::AtStart;
        let enc = &e.searcher.enc;
        let bounded = enc.if_it_fits(|| Translator::new(enc).applies(c, &e.env(e.w.1, start, &e.givens)));
        let applies = match bounded {
            Ok(None) => return Ok(None),
            Err(_) | Ok(Some(Err(_))) => return Ok(Some(Vacuity::Unknown)),
            Ok(Some(Ok(t))) => t,
        };
        let hypothesis = if start { e.start() } else { vec![] };
        let wanted: Vec<Term> = hypothesis.iter().cloned().chain([applies]).collect();
        // Without room for the search nothing is known.
        let found = sized(|| e.searcher.find(e.w.1, &wanted)).unwrap_or_else(|why| Ok(Search::Unknown(why.text)));
        if let Search::Found(_) = found? {
            return Ok(Some(if e.omitted.is_empty() { Vacuity::Applies } else { Vacuity::Unknown }));
        }
        let unbounded = Translator::new(&e.prover.enc).applies(c, &e.env(e.w.0, start, &e.givens));
        let Some(Ok(applies)) = unbounded else { return Ok(Some(Vacuity::Unknown)) };
        if start && c.timing != Timing::Start {
            // It also speaks about steps, so that nothing meets it at a start says little.
            let arrives = |h: &History, set: &Setting, k: usize| {
                let env = Env::new(h.world(k), h.past(k), &set.givens);
                Translator::new(&h.enc).applies(c, &env).unwrap_or_else(|| Ok(Term::tru()))
            };
            let mut hunt = Hunt::new(crate::steps::setting(e));
            let found = match sized(|| hunt.find(1, &arrives)) {
                Ok(found) => matches!(found?, Hunted::Found(_)),
                Err(_) => false,
            };
            e.other_checks += hunt.checks();
            return Ok(Some(if found { Vacuity::Applies } else { Vacuity::Unknown }));
        }
        Ok(Some(match e.prove(&hypothesis, &Term::not(applies))? {
            Attempt::Proved(_) => Vacuity::Vacuous,
            _ => Vacuity::Unknown,
        }))
    }

    // ---- Snapshots ----

    /// Judge a goal by every completion of the observations.
    fn audit(&mut self, c: &'m Claim, r: &mut ClaimResult) -> Result<(), VerifyError> {
        let seen = self.engine.options.world.as_ref().expect("a snapshot");
        let m = self.engine.m;
        let goal = match self.engine.claim_term(c, false, true) {
            Ok(t) => t,
            Err(why) => {
                r.unsupported(Limitation::new(Limit::Steps, blocked_text(m, &why)));
                return Ok(());
            }
        };
        let holds = self.engine.prove(&[], &goal)?;
        if let Attempt::Proved(p) = holds {
            r.judge("snapshot", Status::Passed, "every completion of the observations satisfies it");
            r.verdict = Some(Verdict::Satisfied(p));
            return Ok(());
        }
        // Reading an unestablished binding as an arbitrary value is right for proofs of the claim
        // and wrong for proofs of its negation.
        let firm = match self.engine.claim_term(c, false, false) {
            Ok(t) => t,
            Err(why) => {
                r.judge("snapshot", Status::Inconclusive, blocked_text(m, &why));
                r.unsupported(Limitation::new(Limit::Binding, blocked_text(m, &why)));
                return Ok(());
            }
        };
        let fails = self.engine.prove(&[], &Term::not(firm))?;
        if let Attempt::Proved(p) = fails {
            r.judge("snapshot", Status::Failed, "every completion of the observations breaks it");
            let shown = self.illustrate(c, seen)?;
            r.supports = p.premises().to_vec();
            r.verdict = Some(Verdict::Violated(Refutation::in_every_completion(&p, shown)));
            return Ok(());
        }
        let limitation = match (&holds, &fails) {
            (Attempt::Unknown(why), _) | (_, Attempt::Unknown(why)) => {
                Limitation::new(Limit::Solver, format!("the solver could not decide: {why}"))
            }
            _ => {
                let missing = seen.uncovered(m, c);
                let missing = if missing.is_empty() { "what was not observed".into() } else { missing.join(", ") };
                Limitation::new(Limit::Coverage, format!("the answer depends on {missing}"))
            }
        };
        r.judge("snapshot", Status::Inconclusive, limitation.text.clone());
        r.unsupported(limitation);
        Ok(())
    }

    /// One completion that breaks the claim, with everything that was not observed left open.
    fn illustrate(&mut self, c: &Claim, seen: &Observations) -> Result<Counterexample, VerifyError> {
        let e = &mut self.engine;
        let mut shown = Counterexample {
            bindings: vec![],
            worlds: vec![],
            steps: vec![],
            note: Some("every completion of the observations breaks the claim".into()),
        };
        let enc = &e.searcher.enc;
        let Ok(Ok(goal)) = enc.if_it_fits(|| e.claim_term(c, true, false)) else { return Ok(shown) };
        let found = sized(|| e.searcher.find(e.w.1, &[Term::not(goal)])).unwrap_or(Ok(Search::Nothing));
        let Search::Found(mut w) = found? else { return Ok(shown) };
        w.rename(e.layout(), &seen.names());
        if let Ok(Some(values)) = Scene::new(e.layout(), &w, Before::Nothing).violation(c) {
            shown.bindings = crate::search::bindings(e.m, &w, &values);
        }
        let observed = seen.names();
        for o in w.objects.iter_mut().filter(|o| !o.finite && !observed.contains_key(&o.elem)) {
            o.entity = format!("{} (not observed)", o.entity);
        }
        for ((r, args), v) in &mut w.facts {
            let rows = seen.relations.get(r);
            if !rows.is_some_and(|rows| rows.complete || rows.rows.contains_key(args)) {
                *v = None;
            }
        }
        shown.worlds = vec![w];
        Ok(shown)
    }

    // ---- Dependencies ----

    /// `checks R without P`: R is proved, and without P it has a counterexample.
    fn dependency(
        &mut self,
        c: &pudding_sema::core::Check,
        now: &[&ClaimResult],
        off: &BTreeSet<String>,
        checks: &mut usize,
    ) -> Result<Check, VerifyError> {
        fn satisfied(r: &ClaimResult) -> bool {
            matches!(r.verdict, Some(Verdict::Satisfied(_)))
        }
        if now.is_empty() {
            return Ok(Check::new(Status::NotApplicable, format!("{} is not judged here", c.claim)));
        }
        if !now.iter().all(|r| satisfied(r)) {
            let status = if now.iter().any(|r| matches!(r.verdict, Some(Verdict::Violated(_)))) {
                Status::Failed
            } else {
                Status::Inconclusive
            };
            return Ok(Check::new(status, format!("{} is not proved in the first place", c.claim)));
        }
        let m = self.engine.m;
        let mut off = off.clone();
        off.extend(premises(m, &c.without)?);
        let mut run =
            Run { engine: Engine::new(m, self.engine.options, off)?, steps: self.steps, results: BTreeMap::new() };
        let mut needed: Vec<&Claim> = m.claims.iter().filter(|k| matches!(k.scope, ClaimScope::Given(_))).collect();
        needed.extend(m.claims.iter().filter(|k| {
            k.kind == ClaimKind::Requires && k.declaration == c.claim && !matches!(k.scope, ClaimScope::Given(_))
        }));
        run.judge(&needed)?;
        *checks += run.engine.checks();
        let carriers: Vec<&Method> =
            m.methods.iter().filter(|x| x.contract.requires.iter().any(|g| g.id == c.claim)).collect();
        if let Some(goal) = carriers.first().and_then(|x| x.contract.requires.iter().find(|g| g.id == c.claim)) {
            // A goal of a method may rest on any goal about the worlds in which it is entered.
            let rest: Vec<&Claim> = m
                .claims
                .iter()
                .filter(|k| k.kind == ClaimKind::Requires && !matches!(k.scope, ClaimScope::Given(_)))
                .collect();
            run.judge(&rest)?;
            let mut r = ClaimResult::new(&goal.id, Kind::Goal, &goal.text, goal.span);
            let settled = self.steps.method_goal(&mut run.engine, &carriers, goal)?;
            run.settle(&mut r, settled);
            run.results.insert(r.id.clone(), r);
        }
        // A proof counts for nothing if it rests on a promise that cannot be kept without P. Methods
        // that could succeed still can, because P is a guarantee and withdrawing it only adds worlds.
        let proved = |run: &Run| now.iter().all(|r| run.results.get(&r.id).is_some_and(satisfied));
        if proved(&run) && !run.engine.is_snapshot() {
            let rest: Vec<&Claim> =
                m.claims.iter().filter(|k| k.kind == ClaimKind::Requires && !run.results.contains_key(&k.id)).collect();
            run.judge(&rest)?;
            let open: Vec<&Claim> = m
                .claims
                .iter()
                .filter(|k| {
                    k.kind == ClaimKind::Requires
                        && matches!(k.timing, Timing::World | Timing::Stable)
                        && !run.proved(&k.id)
                })
                .collect();
            let feasibility = self.steps.feasibility(&mut run.engine, &open)?;
            let off = run.engine.off.clone();
            run.reconsider(&feasibility, &off, checks)?;
        }
        let after: Vec<&ClaimResult> = now.iter().filter_map(|r| run.results.get(&r.id)).collect();
        Ok(if after.iter().any(|r| matches!(r.verdict, Some(Verdict::Violated(_)))) {
            Check::new(Status::Passed, format!("without {} there is a counterexample", c.without))
        } else if !after.is_empty() && after.iter().all(|r| satisfied(r)) {
            let other: BTreeSet<&str> = after.iter().flat_map(|r| r.supports.iter().map(String::as_str)).collect();
            let other = if other.is_empty() {
                "without any premise".into()
            } else {
                format!("from {}", other.into_iter().collect::<Vec<_>>().join(", "))
            };
            Check::new(Status::Failed, format!("without {} it is still proved, {other}", c.without))
        } else {
            Check::new(Status::Inconclusive, format!("without {} it is neither proved nor refuted", c.without))
        })
    }
}

/// The truth value is the same in every world of a history, so the base settles it.
fn cannot_change(m: &Model, c: &Claim) -> bool {
    !c.formula.flags.state
        && !c.formula.flags.two_state
        && !c.formula.flags.behavioral
        && c.binders.iter().all(|v| !m.is_ordinary(&m.var(*v).ty))
}

/// Singular givens that a formula reads, through definitions.
pub(crate) fn givens_of(m: &Model, e: &Expr) -> BTreeSet<GivenId> {
    let (mut found, mut seen, mut open) = (BTreeSet::new(), BTreeSet::new(), vec![e]);
    while let Some(e) = open.pop() {
        e.walk(&mut |e| match &e.kind {
            ExprKind::Given(g, _) if found.insert(*g) => open.extend(m.given(*g).cases.iter().map(|c| &c.filter)),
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

/// Dependencies first. Definitions are not circular.
fn given_order(m: &Model) -> Vec<GivenId> {
    fn visit(m: &Model, g: GivenId, out: &mut Vec<GivenId>) {
        if !out.contains(&g) {
            for c in &m.given(g).cases {
                givens_of(m, &c.filter).into_iter().for_each(|h| visit(m, h, out));
            }
            out.push(g);
        }
    }
    let mut out = vec![];
    m.givens.iter().for_each(|g| visit(m, g.id, &mut out));
    out
}

// ---- Witnesses ----

/// The result of `witness snapshot`.
#[derive(Clone, Debug, PartialEq)]
pub struct Witness {
    /// A world and the values for which the predicate holds in it.
    pub found: Option<(WorldValue, Vec<(String, String)>)>,
    /// For `witness reach`: the history that ends in this world.
    pub history: Option<Counterexample>,
    /// Why nothing can be shown, or a remark.
    pub note: Option<String>,
    pub solver: SolverInfo,
}

/// Look for a world that satisfies the constraints and a predicate or claim for some live values
/// of its parameters. It need not be reachable, and nothing beyond the constraints is assumed.
pub fn witness_snapshot(m: &Model, options: &Options, name: &str) -> Result<Witness, VerifyError> {
    shielded(|| patience::with(options.timeout, || snapshot_witness(m, options, name)))
        .unwrap_or_else(|why| Ok(no_witness(&why)))
}

/// Nothing is shown when the search itself fails.
fn no_witness(why: &Limitation) -> Witness {
    let note = Some(format!("{} ({})", why.text, why.code.code()));
    Witness { found: None, history: None, note, solver: SolverInfo { version: String::new(), checks: 0 } }
}

fn snapshot_witness(m: &Model, options: &Options, name: &str) -> Result<Witness, VerifyError> {
    let relation = m.relations.iter().find(|r| r.path == name);
    let claims: Vec<&Claim> = m.claims_named(name).collect();
    if relation.is_none() && claims.is_empty() {
        return Err(VerifyError::Id(format!("no predicate or claim `{name}` in this design")));
    }
    let pairs = relation.is_some_and(|r| r.two_state || r.behavioral);
    if pairs || claims.iter().any(|c| c.formula.flags.two_state || c.formula.flags.behavioral) {
        return Err(VerifyError::Id(format!("`{name}` is not a predicate on one world; try `pudding witness reach`")));
    }

    // Snapshot mode, if need be without observations: every world counts, and none is a start.
    let mut options = options.clone();
    options.world.get_or_insert_with(Observations::default);
    let engine = Engine::new(m, &options, withdrawn(m, &options)?)?;
    let mut run = Run { engine, steps: &NoSteps, results: BTreeMap::new() };
    let bindings: Vec<&Claim> = m.claims.iter().filter(|c| matches!(c.scope, ClaimScope::Given(_))).collect();
    run.judge(&bindings)?;

    let e = &mut run.engine;
    let wanted = {
        let tr = Translator::new(&e.searcher.enc);
        let env = e.env(e.w.1, false, &e.givens);
        match relation {
            Some(r) => tr.some_tuple(r.id, &env),
            None => {
                let one = |c: &&Claim| {
                    tr.over_binders(c, pudding_smt::Quantifier::Exists, &env, &|env| tr.formula(&c.formula, env))
                };
                claims.iter().map(one).collect::<Result<Vec<_>, _>>().map(Term::or)
            }
        }
    };
    let (mut found, mut note) = (None, None);
    match wanted {
        Err(why) => note = Some(format!("cannot be searched for: {}", blocked_text(m, &why))),
        Ok(t) => match e.searcher.find(e.w.1, &[t])? {
            Search::Nothing => {
                note = Some(format!("not found within scope {}; this is no proof that there is none", e.searcher.scope))
            }
            Search::Unknown(why) => note = Some(format!("the solver could not decide: {why}")),
            Search::Found(_) if !e.omitted.is_empty() => {
                note = Some(format!(
                    "not all constraints could be used: {} ({})",
                    e.omitted_text(),
                    Limit::Constraint.code()
                ))
            }
            Search::Found(mut w) => {
                w.rename(e.layout(), &options.world.as_ref().expect("set above").names());
                let scene = Scene::new(e.layout(), &w, Before::Nothing);
                let fits = e.loaded.iter().all(|i| scene.violation(&m.claims[*i]) == Ok(None));
                let values = match relation {
                    Some(r) => scene.some_tuple(r.id).ok().flatten(),
                    None => claims.iter().find_map(|c| scene.some_binders(c).ok().flatten()),
                };
                match values.filter(|_| fits) {
                    Some(values) => {
                        let values = values.into_iter().map(|(n, x)| (n, w.show(m, x))).collect();
                        found = Some((w, values));
                    }
                    None => {
                        note = Some(format!(
                            "evaluation does not confirm the world that was found ({})",
                            Limit::Replay.code()
                        ))
                    }
                }
            }
        },
    }
    let solver = SolverInfo { version: e.prover.session.version().into(), checks: e.checks() };
    Ok(Witness { found, history: None, note, solver })
}

/// Look for a history from an admitted start to a committed world in which a predicate or claim
/// holds for some live values of its parameters. The start itself counts.
pub fn witness_reach(m: &Model, options: &Options, name: &str) -> Result<Witness, VerifyError> {
    shielded(|| patience::with(options.timeout, || reach_witness(m, options, name)))
        .unwrap_or_else(|why| Ok(no_witness(&why)))
}

fn reach_witness(m: &Model, options: &Options, name: &str) -> Result<Witness, VerifyError> {
    let relation = m.relations.iter().find(|r| r.path == name);
    let claims: Vec<&Claim> = m.claims_named(name).collect();
    if relation.is_none() && claims.is_empty() {
        return Err(VerifyError::Id(format!("no predicate or claim `{name}` in this design")));
    }
    let engine = Engine::new(m, options, withdrawn(m, options)?)?;
    let mut run = Run { engine, steps: &crate::steps::Steps::default(), results: BTreeMap::new() };
    // Constraints may read bindings, which are usable where their goals are proved.
    let bindings: Vec<&Claim> = m.claims.iter().filter(|c| matches!(c.scope, ClaimScope::Given(_))).collect();
    run.judge(&bindings)?;
    let e = &run.engine;
    let mut out = Witness {
        found: None,
        history: None,
        note: None,
        solver: SolverInfo { version: e.prover.session.version().into(), checks: 0 },
    };
    let (_, omitted) = e.constraints();
    if !omitted.is_empty() {
        out.note =
            Some(format!("not all constraints could be used: {} ({})", omitted.join(", "), Limit::Constraint.code()));
        return Ok(out);
    }
    // One history shows that something can come about, not that something always holds.
    let formulas: Vec<&Expr> = match relation {
        Some(r) => definitions(m, r.id).into_iter().map(|c| &c.body).collect(),
        None => claims.iter().map(|c| &c.formula).collect(),
    };
    if formulas.iter().any(|f| !matches!(nature(m, f), Nature::Plain | Nature::Reach)) {
        out.note = Some(format!("`{name}` is about all histories, which no single history shows; state it as a `requires` to have it proved ({})", Limit::Steps.code()));
        return Ok(out);
    }
    let target = |h: &History, set: &Setting, k: usize| {
        let tr = Translator::new(&h.enc);
        let reel = Reel::new(h, k);
        let env = Env { occurrences: &reel, ..Env::new(h.world(k), h.past(k), &set.givens) };
        match relation {
            Some(r) => tr.some_tuple(r.id, &env),
            None => claims
                .iter()
                .map(|c| tr.over_binders(c, pudding_smt::Quantifier::Exists, &env, &|env| tr.formula(&c.formula, env)))
                .collect::<Result<Vec<_>, _>>()
                .map(Term::or),
        }
    };
    let mut hunt = Hunt::new(crate::steps::setting(e));
    match hunt.find(0, &target)? {
        Hunted::Found(history) => {
            let (now, _) = history.last();
            let auth = Authority::new(m);
            let scene = Film::scene(&auth, &history);
            let values = match relation {
                Some(r) => scene.some_tuple(r.id).ok().flatten(),
                None => claims.iter().find_map(|c| scene.some_binders(c).ok().flatten()),
            };
            match values {
                Some(values) => {
                    let values: Vec<(String, String)> = values.into_iter().map(|(n, x)| (n, now.show(m, x))).collect();
                    out.history = Some(Counterexample {
                        bindings: values.clone(),
                        worlds: history.worlds().to_vec(),
                        steps: history.steps().to_vec(),
                        note: None,
                    });
                    out.found = Some((now.clone(), values));
                }
                None => {
                    out.note = Some(format!(
                        "evaluation does not confirm the history that was found ({})",
                        Limit::Replay.code()
                    ))
                }
            }
        }
        Hunted::Nothing(k) => {
            let left = hunt.left_out();
            let left = if left.is_empty() { String::new() } else { format!("; not tried: {}", left.join(", ")) };
            out.note = Some(format!("no history of up to {k} steps and {} objects per type gets there ({}); this is no proof that there is none{left}", hunt.set.scope, Limit::Bound.code()));
        }
        Hunted::Unknown(why) => {
            out.note = Some(format!("the search was not finished: {why} ({})", Limit::Solver.code()))
        }
        Hunted::Broken(why) => {
            out.note = Some(format!("a history was found, but running it failed: {why} ({})", Limit::Replay.code()))
        }
        Hunted::Blocked(why) => out.note = Some(format!("cannot be searched for: {}", blocked_text(m, &why))),
    }
    out.solver.checks = run.engine.checks() + hunt.checks();
    Ok(out)
}
