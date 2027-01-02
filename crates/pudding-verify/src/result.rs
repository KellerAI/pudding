//! What a verification run asks for and returns.

use crate::observe::Observations;
use crate::prover::Proof;
use crate::search::{Counterexample, Refutation};
use pudding_smt::SmtError;
use pudding_util::Span;
use std::fmt;
use std::time::Duration;

#[derive(Clone, Debug)]
pub struct Options {
    /// Objects per concrete type in bounded searches.
    pub scope: u32,
    /// Outer steps in bounded histories; 3 unless given.
    pub steps: Option<u32>,
    /// For each solver query.
    pub timeout: Duration,
    pub seed: Option<u32>,
    /// Ids of premises to withdraw.
    pub without: Vec<String>,
    /// Rely on nothing that is marked `:: assumption`, see `assumptions.rs`. It never makes a result better.
    pub no_assumptions: bool,
    /// Withdraw seals and inventories.
    pub open_inventories: bool,
    /// Audit this snapshot. No history is implied.
    pub world: Option<Observations>,
    /// Constrain the start.
    pub start: Option<Observations>,
    /// Report only this claim.
    pub claim: Option<String>,
    /// Threads, each with a solver process at a time. Results do not depend on it.
    pub jobs: usize,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            scope: 3,
            steps: None,
            timeout: Duration::from_secs(10),
            seed: None,
            without: vec![],
            no_assumptions: false,
            open_inventories: false,
            world: None,
            start: None,
            claim: None,
            jobs: crate::default_jobs(),
        }
    }
}

impl Options {
    /// Limit for a kind of query that gets `usual` of the default time. A shorter `timeout` holds for
    /// every query, a longer one lengthens all of them alike.
    pub(crate) fn share(&self, usual: Duration) -> Duration {
        let whole = Options::default().timeout;
        if self.timeout <= whole {
            self.timeout.min(usual)
        } else {
            usual.mul_f64(self.timeout.as_secs_f64() / whole.as_secs_f64())
        }
    }
}

/// Why there is no outcome at all.
#[derive(Clone, Debug, PartialEq)]
pub enum VerifyError {
    /// An id given by the user names nothing suitable. A complete message.
    Id(String),
    Solver(SmtError),
    /// Something that everything else needs could not be done.
    Limit(Limitation),
}

impl From<SmtError> for VerifyError {
    fn from(e: SmtError) -> VerifyError {
        VerifyError::Solver(e)
    }
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VerifyError::Id(m) => f.write_str(m),
            VerifyError::Solver(e) => e.fmt(f),
            VerifyError::Limit(l) => write!(f, "{} ({})", l.text, l.code.code()),
        }
    }
}

/// The result for one claim. `Satisfied` and `Violated` carry their evidence, and the evidence can
/// only be made where it is found: see [`Proof`] and [`Refutation`].
#[derive(Clone, Debug, PartialEq)]
pub enum Verdict {
    Satisfied(Proof),
    Violated(Refutation),
    Conflicted,
    /// Always with a limitation or an unestablished dependency.
    Unsupported,
}

macro_rules! limits {
    ($($(#[$m:meta])* $name:ident = $code:literal,)*) => {
        /// What this implementation could not decide. The codes are stable.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum Limit { $($(#[$m])* $name,)* }
        impl Limit {
            pub const ALL: &'static [Limit] = &[$(Limit::$name),*];
            pub fn code(self) -> &'static str {
                match self { $(Limit::$name => $code,)* }
            }
        }
    };
}

limits! {
    /// The claim depends on steps, occurrences or histories, which are not analyzed yet.
    Steps = "L-steps",
    /// Some step may break the goal from a world that satisfies it, but no history from an admitted
    /// start was found that gets there.
    Induction = "L-induction",
    /// Not found within the bounds on objects, steps and calls.
    Bound = "L-bound",
    /// No proof, and no counterexample within the scope.
    Scope = "L-scope",
    /// The solver gave up or ran out of time.
    Solver = "L-solver",
    /// A constraint of the model could not be used, so a counterexample could not be trusted.
    Constraint = "L-constraint",
    /// The claim needs the binding of a singular `given` that is not established.
    Binding = "L-binding",
    /// The constraints contradict each other, so everything would follow from them.
    Conflict = "L-conflict",
    /// It relies on a marked clause that grants or demands something, and `--no-assumptions` was given.
    Assumption = "L-assumption",
    /// The observations admit completions with either answer.
    Coverage = "L-coverage",
    /// Evaluating a counterexample did not confirm it. A defect in the encoding.
    Replay = "L-replay",
    /// The verifier failed on this model. A defect in the verifier.
    Internal = "L-internal",
}

#[derive(Clone, Debug, PartialEq)]
pub struct Limitation {
    pub code: Limit,
    pub text: String,
}

impl Limitation {
    pub fn new(code: Limit, text: impl Into<String>) -> Limitation {
        Limitation { code, text: text.into() }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Passed,
    Failed,
    /// Undecided. Never counts as passed.
    Inconclusive,
    /// Without meaning in this mode.
    NotApplicable,
    /// Not attempted. Never counts as passed.
    NotRun,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Check {
    pub status: Status,
    pub detail: Option<String>,
}

impl Check {
    pub fn new(status: Status, detail: impl Into<String>) -> Check {
        Check { status, detail: Some(detail.into()) }
    }
}

/// One step of the argument for a claim.
#[derive(Clone, Debug, PartialEq)]
pub struct Judgment {
    pub name: String,
    pub check: Check,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A `requires`.
    Goal,
    /// The implicit goal of a singular `given`.
    Given,
    /// An `ensures`.
    Constraint,
    /// Feasibility or refinement of a method.
    Method,
}

/// Whether a proved universal claim ever applies to anything.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Vacuity {
    /// It cannot apply in any world that meets the constraints.
    Vacuous,
    /// A concrete world exists in which it applies.
    Applies,
    Unknown,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ClaimResult {
    pub id: String,
    pub kind: Kind,
    /// `None` for a constraint, unless it is part of a contradiction.
    pub verdict: Option<Verdict>,
    pub judgments: Vec<Judgment>,
    /// Ids of the premises that the proof uses, through established bindings.
    pub supports: Vec<String>,
    /// Those among them that are marked `:: assumption`. The proof does without an `ensures` if it can. For a clause
    /// of another kind no such proof is looked for, because part of its effect is in how a step is encoded.
    pub assumptions_relied_on: Vec<String>,
    /// Constraints among them that compare a committed world with the one before. They are what the
    /// proof knows about where an outside caller commits (D57).
    pub transaction_boundaries: Vec<String>,
    /// Established bindings that the proof uses.
    pub dependencies: Vec<String>,
    /// Goals this claim needs that are not established.
    pub unestablished: Vec<String>,
    pub vacuity: Option<Vacuity>,
    pub limitation: Option<Limitation>,
    /// Why the proof fails: a step that breaks the goal from a world that meets the constraints and
    /// all proved goals. Nobody has shown that a history gets there, so it decides nothing.
    pub unreached: Option<Counterexample>,
    /// Canonical source text.
    pub text: String,
    pub span: Span,
}

impl ClaimResult {
    pub fn new(id: &str, kind: Kind, text: &str, span: Span) -> ClaimResult {
        ClaimResult {
            id: id.into(),
            kind,
            verdict: None,
            judgments: vec![],
            supports: vec![],
            assumptions_relied_on: vec![],
            transaction_boundaries: vec![],
            dependencies: vec![],
            unestablished: vec![],
            vacuity: None,
            limitation: None,
            unreached: None,
            text: text.into(),
            span,
        }
    }

    pub fn counterexample(&self) -> Option<&Counterexample> {
        match &self.verdict {
            Some(Verdict::Violated(r)) => Some(r.counterexample()),
            _ => None,
        }
    }

    pub(crate) fn judge(&mut self, name: &str, status: Status, detail: impl Into<String>) {
        self.judgments.push(Judgment { name: name.into(), check: Check::new(status, detail) });
    }

    pub(crate) fn unsupported(&mut self, limitation: Limitation) {
        self.verdict = Some(Verdict::Unsupported);
        self.limitation = Some(limitation);
    }
}

/// `checks claim without premise`.
#[derive(Clone, Debug, PartialEq)]
pub struct DependencyCheck {
    pub claim: String,
    pub without: String,
    pub check: Check,
}

/// A claim, clause, policy, inventory or seal that is marked `:: assumption`.
#[derive(Clone, Debug, PartialEq)]
pub struct Assumption {
    pub id: String,
    pub reason: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SolverInfo {
    pub version: String,
    /// Checks made in all sessions.
    pub checks: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Outcome {
    /// An admitted start exists; for a snapshot, the observations fit the constraints.
    pub consistency: Check,
    /// Every known method can keep its promises.
    pub feasibility: Check,
    /// Methods for which an input can be reached that leaves no legal outcome.
    pub stuck: Vec<String>,
    /// Methods that refuse every input.
    pub no_success: Vec<String>,
    /// Methods proved to have a legal outcome for every input, for any number of objects.
    pub unbounded: Vec<String>,
    /// If `feasibility` passed: up to how many objects per type before a step it was searched for the
    /// other methods. `None` if there are none, and everything is proved.
    pub feasibility_bound: Option<u32>,
    /// Operations that nobody can use, and goals that hold for want of an operation. Remarks: a
    /// property of a system that does nothing may be proved, and that shows no service that works.
    pub usability: Vec<String>,
    pub claims: Vec<ClaimResult>,
    pub dependency_checks: Vec<DependencyCheck>,
    /// Claims without meaning in this mode.
    pub not_applicable: Vec<String>,
    pub assumptions: Vec<Assumption>,
    pub solver: SolverInfo,
}

impl Options {
    /// Whether methods can finish is searched for steps from worlds with up to this many objects per
    /// type.
    pub fn room_before(&self) -> u32 {
        self.scope.saturating_sub(1).max(1)
    }
}

impl Outcome {
    pub fn claim(&self, id: &str) -> Option<&ClaimResult> {
        self.claims.iter().find(|c| c.id == id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_time_limit_reaches_every_query() {
        let (ms, usual) = (Duration::from_millis, Duration::from_secs(4));
        let share = |t| Options { timeout: ms(t), ..Options::default() }.share(usual);
        assert_eq!(share(10_000), usual);
        assert_eq!(share(1_000), ms(1_000));
        assert_eq!(share(30_000), 3 * usual);
    }
}
