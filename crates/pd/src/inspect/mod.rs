//! Commands that explain a design and its proofs: `scope`, `explain`, `why-not` and `ways`.
//!
//! They take verdicts from the verifier as they are. What an explanation adds on its own, such as
//! which declarations bear on an action, is marked as a pointer and never as a result.

mod diff;
mod explain;
mod routes;
mod scope;
mod ways;
mod why;

use crate::engine::{failed, observations, targeted, verifier_options, Design, Request, Stop};
use crate::lookup::pick;
use crate::render::{at, Page};
use crate::report::{self, Codec, Report};
use crate::{evidence, verdicts};
use pudding_sema::core::*;
use pudding_util::Json;
use pudding_verify::explain::{element_id, elements, Element};
use pudding_verify::{self as verify, ClaimResult, Outcome};

pub(crate) use explain::explain;
pub(crate) use scope::scope;
pub(crate) use ways::ways;
pub(crate) use why::why_not;

/// What an ID of the command line names.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Subject {
    /// A `requires`, in a method or not, or the uniqueness of a `given`.
    Goal(String),
    /// Something that proofs rest on.
    Premise(String),
    /// A method, for its feasibility.
    Method(String),
}

/// Find a claim by its ID, or by the end of its ID if that is unambiguous.
pub(crate) fn resolve(m: &Model, asked: &str) -> Result<Subject, Stop> {
    let mut all: Vec<(String, Subject)> = vec![];
    let mut add = |id: &str, s: fn(String) -> Subject| {
        if !all.iter().any(|(known, _)| known == id) {
            all.push((id.to_string(), s(id.to_string())));
        }
    };
    m.claims.iter().filter(|c| c.kind == ClaimKind::Requires).for_each(|c| add(&c.declaration, Subject::Goal));
    m.methods.iter().flat_map(|x| &x.contract.requires).for_each(|c| add(&c.id, Subject::Goal));
    elements(m).iter().for_each(|e| add(&e.id, Subject::Premise));
    m.methods.iter().for_each(|x| add(&x.path, Subject::Method));
    pick("claim", asked, all)
}

/// The ID that has to be there for this command.
pub(crate) fn asked(d: &Design, request: &Request) -> Result<String, Stop> {
    let id = request.target.id.clone().ok_or_else(|| Stop::Environment("name a claim or declaration".into()))?;
    if d.model.owners.iter().any(|o| o.kind == OwnerKind::Model && o.path == id) {
        let help = format!("`{id}` is a model; select it with --model {id}, and name a claim or declaration in it");
        return Err(Stop::Environment(help));
    }
    Ok(id)
}

/// The options of the verifier, with observation files read.
pub(crate) fn run_options(d: &Design, request: &Request) -> Result<verify::Options, Stop> {
    let mut run = verifier_options(&d.model, request.options)?;
    if let Some(path) = &request.options.world {
        run.world = Some(observations(&d.model, path)?.1);
    } else if let Some(path) = &request.options.start {
        run.start = Some(observations(&d.model, path)?.1);
    }
    Ok(run)
}

pub(crate) fn check(m: &Model, run: &verify::Options) -> Result<Outcome, Stop> {
    verify::verify(m, run).map_err(failed)
}

/// Results for a claim, one per copy.
pub(crate) fn results<'o>(m: &Model, o: &'o Outcome, id: &str) -> Vec<&'o ClaimResult> {
    o.claims.iter().filter(|r| r.id == id || element_id(m, &r.id) == id).collect()
}

pub(crate) fn is_satisfied(r: &ClaimResult) -> bool {
    matches!(r.verdict, Some(verify::Verdict::Satisfied(_)))
}

/// The same results as `pudding check` reports them, with evidence as far as it may run.
pub(crate) fn full_report(d: &Design, request: &Request, o: &Outcome, id: &str) -> Report {
    let mut r = Report::new("check", &request.target.entry.display().to_string(), request.options);
    verdicts::fill(&mut r, &d.model, &d.set, o);
    let place = evidence::Place { model: &d.model, sources: &d.sources, set: &d.set };
    evidence::fill(&mut r, &place, request.options, request.evidence_trusted(), Some(id), None);
    r
}

/// What kind of trouble a claim is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Trouble {
    ReachableViolation,
    /// In every completion of a snapshot.
    ObservedViolation,
    InductionGap,
    MissingCoverage,
    SolverInconclusive,
    BoundReached,
    MissingAnalysis,
    MissingDependency,
    /// Only under `--no-assumptions`.
    Assumed,
    ConflictingPremises,
    Infeasible,
}

impl Trouble {
    pub fn code(self) -> &'static str {
        match self {
            Trouble::ReachableViolation => "reachable-violation",
            Trouble::ObservedViolation => "observed-violation",
            Trouble::InductionGap => "induction-gap",
            Trouble::MissingCoverage => "missing-coverage",
            Trouble::SolverInconclusive => "solver-inconclusive",
            Trouble::BoundReached => "bound-reached",
            Trouble::MissingAnalysis => "missing-analysis",
            Trouble::MissingDependency => "missing-dependency",
            Trouble::Assumed => "assumed",
            Trouble::ConflictingPremises => "conflicting-premises",
            Trouble::Infeasible => "infeasible",
        }
    }

    pub fn text(self) -> &'static str {
        match self {
            Trouble::ReachableViolation => "reachable violation: an admitted start or history breaks it",
            Trouble::ObservedViolation => "observed violation: every completion of the snapshot breaks it",
            Trouble::InductionGap => {
                "induction gap: some step may break it from a world that meets the constraints; no history was found that gets there, which proves nothing either way"
            }
            Trouble::MissingCoverage => "missing coverage: the observations leave the answer open",
            Trouble::SolverInconclusive => "solver inconclusive: it gave up or ran out of time",
            Trouble::BoundReached => "bound reached: neither a proof nor a counterexample within the bounds",
            Trouble::MissingAnalysis => "missing analysis: this version cannot decide it",
            Trouble::MissingDependency => "missing dependency: it needs a claim that is not established",
            Trouble::Assumed => "assumed: it is proved only with a clause that is marked as an assumption",
            Trouble::ConflictingPremises => "conflicting premises: they contradict each other, so nothing is concluded from them",
            Trouble::Infeasible => "infeasible: an action cannot do what it promises",
        }
    }

    pub fn of(r: &ClaimResult) -> Option<Trouble> {
        use verify::{Limit, Verdict};
        Some(match r.verdict.as_ref()? {
            Verdict::Satisfied(_) => return None,
            Verdict::Violated(_) if r.judgments.iter().any(|j| j.name == "snapshot") => Trouble::ObservedViolation,
            Verdict::Violated(_) => Trouble::ReachableViolation,
            Verdict::Conflicted if r.kind == verify::Kind::Method => Trouble::Infeasible,
            Verdict::Conflicted => Trouble::ConflictingPremises,
            Verdict::Unsupported => match r.limitation.as_ref().map(|l| l.code) {
                Some(Limit::Induction) => Trouble::InductionGap,
                Some(Limit::Bound | Limit::Scope) => Trouble::BoundReached,
                Some(Limit::Solver) => Trouble::SolverInconclusive,
                Some(Limit::Coverage) => Trouble::MissingCoverage,
                Some(Limit::Conflict) => Trouble::ConflictingPremises,
                Some(Limit::Assumption) => Trouble::Assumed,
                Some(Limit::Binding) => Trouble::MissingDependency,
                None if !r.unestablished.is_empty() => Trouble::MissingDependency,
                Some(Limit::Steps | Limit::Constraint | Limit::Replay | Limit::Internal) | None => {
                    Trouble::MissingAnalysis
                }
            },
        })
    }
}

/// The step of the argument that did not go through.
pub(crate) fn failing(r: &ClaimResult) -> Option<&verify::Judgment> {
    let bad = |s| matches!(s, verify::Status::Failed | verify::Status::Inconclusive | verify::Status::NotRun);
    r.judgments.iter().find(|j| bad(j.check.status))
}

pub(crate) fn strings<S: AsRef<str>>(items: impl IntoIterator<Item = S>) -> Json {
    Json::Array(items.into_iter().map(|s| s.as_ref().into()).collect())
}

/// `id`, `kind`, `text`, `assumption` and `span` of a declaration.
pub(crate) fn element_json(d: &Design, e: &Element) -> Json {
    Json::obj([
        ("id", e.id.as_str().into()),
        ("kind", e.sort.word().into()),
        ("text", e.text.as_str().into()),
        ("assumption", e.assumption.clone().into()),
        ("span", d.set.locate(e.span).to_json()),
    ])
}

pub(crate) fn place(d: &Design, span: pudding_util::Span) -> String {
    at(&Some(d.set.locate(span)))
}

/// The heading of an explanation: verdict, ID, position and source text.
pub(crate) fn title(p: &mut Page, c: &report::Claim) {
    let verdict = c.verdict.map_or("no verdict", report::Verdict::name);
    p.line(0, format!("{} [{}]: {verdict}{}", c.id, c.kind.name(), at(&c.span)));
    if let Some(s) = &c.statement {
        p.line(2, s);
    }
}

/// Bindings, steps and facts of a counterexample or of a world that nobody has reached.
pub(crate) fn shown(m: &Model, x: &verify::search::Counterexample, label: &str) -> report::Counterexample {
    report::Counterexample {
        bindings: x
            .bindings
            .iter()
            .map(|(name, value)| report::Binding { name: name.clone(), value: value.clone() })
            .collect(),
        worlds: verdicts::history(m, x, label),
        note: x.note.clone(),
    }
}
