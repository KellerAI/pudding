//! The report of `pudding check`: a versioned JSON document and the matching structures.
//!
//! Formal results, assumptions, inventories and evidence stay in separate sections. The verifier
//! fills a [`Report`] and calls [`Report::conclude`], the only place that decides acceptance and
//! the exit code. `REPORT.md` describes the format for readers of the JSON.

use crate::args::{Depth, Options};
use crate::exit::Exit;
use pudding_util::{sha256, Json};

/// Changes whenever a reader of the previous version could misread a document.
pub const VERSION: u32 = 2;

/// The selector of `--fail-on-warning` that takes in every warning.
pub const ALL_WARNINGS: &str = "all";

/// Conversion to and from JSON. Errors name the path of the offending value.
pub trait Codec: Sized {
    fn to_json(&self) -> Json;
    fn from_json(json: &Json, path: &str) -> Result<Self, String>;
    /// Value of a member that is absent. Only optional members have one.
    fn absent() -> Option<Self> {
        None
    }
    /// Not to be written at all.
    fn is_omitted(&self) -> bool {
        false
    }
}

fn mismatch<T>(json: &Json, path: &str, expected: &str) -> Result<T, String> {
    Err(format!("{path}: expected {expected}, found {}", json.type_name()))
}

impl Codec for String {
    fn to_json(&self) -> Json {
        self.as_str().into()
    }
    fn from_json(json: &Json, path: &str) -> Result<String, String> {
        json.as_str().map_or_else(|| mismatch(json, path, "a string"), |s| Ok(s.into()))
    }
}

impl Codec for bool {
    fn to_json(&self) -> Json {
        (*self).into()
    }
    fn from_json(json: &Json, path: &str) -> Result<bool, String> {
        json.as_bool().map_or_else(|| mismatch(json, path, "a boolean"), Ok)
    }
}

macro_rules! integer {
    ($($t:ty),*) => {$(
        impl Codec for $t {
            fn to_json(&self) -> Json {
                // Saturates far beyond any limit a run can use.
                Json::Int(i64::try_from(*self).unwrap_or(i64::MAX))
            }
            fn from_json(json: &Json, path: &str) -> Result<$t, String> {
                let n = json.as_i64().and_then(|n| <$t>::try_from(n).ok());
                n.map_or_else(|| mismatch(json, path, "a whole number in range"), Ok)
            }
        }
    )*};
}
integer!(u32, u64);

impl<T: Codec> Codec for Option<T> {
    fn to_json(&self) -> Json {
        self.as_ref().map_or(Json::Null, T::to_json)
    }
    fn from_json(json: &Json, path: &str) -> Result<Option<T>, String> {
        if json.is_null() {
            return Ok(None);
        }
        T::from_json(json, path).map(Some)
    }
    fn absent() -> Option<Option<T>> {
        Some(None)
    }
}

impl<T: Codec> Codec for Vec<T> {
    fn to_json(&self) -> Json {
        Json::Array(self.iter().map(T::to_json).collect())
    }
    fn from_json(json: &Json, path: &str) -> Result<Vec<T>, String> {
        let Some(items) = json.as_array() else { return mismatch(json, path, "an array") };
        items.iter().enumerate().map(|(i, v)| T::from_json(v, &format!("{path}[{i}]"))).collect()
    }
}

impl Codec for Exit {
    fn to_json(&self) -> Json {
        self.code().into()
    }
    fn from_json(json: &Json, path: &str) -> Result<Exit, String> {
        json.as_i64().and_then(Exit::from_code).map_or_else(|| mismatch(json, path, "an exit code from 0 to 4"), Ok)
    }
}

impl Codec for Depth {
    fn to_json(&self) -> Json {
        match self {
            Depth::Levels(n) => (*n).into(),
            Depth::All => "all".into(),
        }
    }
    fn from_json(json: &Json, path: &str) -> Result<Depth, String> {
        if json.as_str() == Some("all") {
            return Ok(Depth::All);
        }
        u32::from_json(json, path).map(Depth::Levels)
    }
}

/// Operations that nobody can use, written only if there is something to say.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Usability(pub Vec<String>);

impl Codec for Usability {
    fn to_json(&self) -> Json {
        self.0.to_json()
    }
    fn from_json(json: &Json, path: &str) -> Result<Usability, String> {
        Codec::from_json(json, path).map(Usability)
    }
    fn absent() -> Option<Usability> {
        Some(Usability::default())
    }
    fn is_omitted(&self) -> bool {
        self.0.is_empty()
    }
}

/// A structure stored as an object with one member per field. Unknown members are ignored.
macro_rules! record {
    ($($(#[$meta:meta])* pub struct $name:ident { $($(#[$fmeta:meta])* pub $field:ident: $t:ty,)* })*) => {$(
        $(#[$meta])*
        #[derive(Clone, Debug, PartialEq)]
        pub struct $name { $($(#[$fmeta])* pub $field: $t,)* }

        impl Codec for $name {
            fn to_json(&self) -> Json {
                let mut out = Json::Object(vec![]);
                $(if !self.$field.is_omitted() {
                    out.set(stringify!($field), self.$field.to_json());
                })*
                out
            }
            fn from_json(json: &Json, path: &str) -> Result<$name, String> {
                if json.as_object().is_none() {
                    return mismatch(json, path, "an object");
                }
                Ok($name { $($field: {
                    let path = format!("{path}.{}", stringify!($field));
                    match json.get(stringify!($field)) {
                        Some(value) => Codec::from_json(value, &path)?,
                        None => Codec::absent().ok_or_else(|| format!("{path}: missing"))?,
                    }
                },)* })
            }
        }
    )*};
}

/// An enumeration stored as a string.
macro_rules! names {
    ($($(#[$meta:meta])* pub enum $name:ident { $($(#[$vmeta:meta])* $variant:ident = $text:literal,)* })*) => {$(
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $name { $($(#[$vmeta])* $variant,)* }

        impl $name {
            pub const ALL: &'static [$name] = &[$($name::$variant),*];
            /// The spelling used in JSON.
            pub fn name(self) -> &'static str {
                match self { $($name::$variant => $text,)* }
            }
        }

        impl Codec for $name {
            fn to_json(&self) -> Json {
                self.name().into()
            }
            fn from_json(json: &Json, path: &str) -> Result<$name, String> {
                let Some(text) = json.as_str() else { return mismatch(json, path, "a string") };
                $name::ALL.iter().copied().find(|v| v.name() == text)
                    .ok_or_else(|| format!("{path}: unknown value `{text}`"))
            }
        }
    )*};
}

names! {
    pub enum Severity { Error = "error", Warning = "warning", Note = "note", }

    pub enum ClaimKind {
        /// A `requires`.
        Goal = "goal",
        /// The uniqueness goal of a singular `given`.
        Given = "given",
        /// An `ensures`: part of the model, so it has no verdict unless it is contradictory.
        Constraint = "constraint",
        /// Feasibility or refinement of a method.
        Method = "action",
    }

    /// What a target of `pudding check` is.
    pub enum TargetKind { Model = "model", Entity = "entity", Action = "action", Claim = "claim", }

    /// What `source.observations` stands for.
    pub enum ObservationMode {
        /// One snapshot, without a history.
        World = "world",
        /// The first world, and what can follow.
        Start = "start",
    }

    pub enum Verdict {
        Satisfied = "Satisfied",
        Violated = "Violated",
        Conflicted = "Conflicted",
        Unsupported = "Unsupported",
    }

    /// Outcome of one solver judgment or one model-wide check.
    pub enum Status {
        Passed = "passed",
        Failed = "failed",
        /// Undecided. Never counts as passed.
        Inconclusive = "inconclusive",
        /// Has no meaning in this mode, such as start guards under `--world`.
        NotApplicable = "not_applicable",
        /// Should have been decided and was not attempted. Never counts as passed.
        NotRun = "not_run",
    }

    pub enum EvidenceStatus {
        Passed = "passed",
        Failed = "failed",
        /// Not run because evidence commands are not trusted.
        Blocked = "blocked",
        /// Ran on files that differ from the current ones.
        Stale = "stale",
        /// The checker or cited file is missing.
        Unavailable = "unavailable",
        /// Timeout, malformed result, or a checker that reached no conclusion.
        Inconclusive = "inconclusive",
        SkippedOffline = "skipped-offline",
    }

    /// What became of a proved claim when inventories and seals were withdrawn.
    pub enum OpenOutcome {
        /// Still proved.
        Survived = "survived",
        /// There is a counterexample now.
        Depended = "depended",
        /// Neither.
        Undecided = "undecided",
        /// It was not proved with them either.
        NotProved = "not-proved",
    }

    /// What a run did. Whoever reads `acceptance` can see here what it covers.
    pub enum Phase {
        /// Names, types and permissions.
        Link = "link",
        /// Consistency, feasibility and goals.
        Verification = "verification",
        Evidence = "evidence",
    }

    pub enum ReceiptStatus { Matched = "matched", Missing = "missing", Stale = "stale", }
}

record! {
    /// Position in a source file. Lines and columns count from 1, columns in bytes; the end is
    /// exclusive.
    pub struct Span {
        pub file: String,
        pub line: u32,
        pub column: u32,
        pub end_line: u32,
        pub end_column: u32,
    }

    pub struct Related {
        pub label: String,
        pub span: Span,
    }

    pub struct DiagnosticEntry {
        pub code: String,
        pub severity: Severity,
        pub message: String,
        pub file: String,
        pub line: u32,
        pub column: u32,
        pub end_line: u32,
        pub end_column: u32,
        pub help: Option<String>,
        pub related: Vec<Related>,
    }

    pub struct Report {
        pub version: u32,
        /// `check` or `evidence`.
        pub command: String,
        /// What ran. Absent in reports of older versions.
        pub phases: Option<Vec<Phase>>,
        pub source: SourceSection,
        /// Absent in reports of older versions.
        pub settings: Option<Settings>,
        /// Set by [`Report::check_freshness`]: sources and observations that are not what they were.
        pub stale_files: Option<Vec<String>>,
        /// Warnings and notes. A report never has errors.
        pub diagnostics: Vec<DiagnosticEntry>,
        pub checks: Checks,
        pub claims: Vec<Claim>,
        /// Everything in scope that is marked `:: assumption`, relied on or not.
        pub assumptions: Vec<Assumption>,
        /// Seals and inventories some proof relied on.
        pub inventories: Vec<Inventory>,
        pub evidence: EvidenceSection,
        /// Absent when no solver ran.
        pub solver: Option<Solver>,
        pub acceptance: Acceptance,
        pub exit: Exit,
    }

    /// What the run was asked to do, apart from what `source`, `solver` and `acceptance.mode` have.
    pub struct Settings {
        /// Evidence commands were allowed to run, with `--trust-evidence`.
        pub trust_evidence: bool,
        pub reuse_receipts: bool,
        /// `scoped`, `graph` or `source`.
        pub review: String,
        pub depth: Depth,
        pub evidence_timeout_ms: u64,
        /// Null if `--jobs` was not given.
        pub jobs: Option<u32>,
        /// The solver as it was named. Null when none was needed.
        pub z3: Option<String>,
    }

    pub struct SourceSection {
        /// Entry file.
        pub entry: String,
        /// The design: the model that `--model` selects. Null for the whole entry file.
        pub root: Option<String>,
        /// The design declares nothing that could be checked.
        pub empty: Option<bool>,
        /// The target: the claim or other declaration to which the request is limited. Null for all of
        /// the design.
        pub claim: Option<String>,
        /// What the target is, if it is one of these.
        pub target_kind: Option<TargetKind>,
        pub files: Vec<SourceFile>,
        pub selections: Vec<Selection>,
        /// Observation file given with `--world` or `--start`.
        pub observations: Option<SourceFile>,
        /// Which of the two it was.
        pub observation_mode: Option<ObservationMode>,
        /// IDs withdrawn with `--without`.
        pub without: Vec<String>,
        /// Whether `--open-inventories` was given.
        pub open_inventories: bool,
    }

    pub struct SourceFile {
        pub path: String,
        pub sha256: String,
    }

    /// `requires implementation realization` for a role.
    pub struct Selection {
        pub role: String,
        pub realization: String,
    }

    pub struct Checks {
        pub link: Check,
        pub consistency: Check,
        /// Every method has a legal outcome for every input: a success where one is owed. Unless it says so, this is the result of
        /// a search among small worlds, not a proof: see `feasibility_bound`.
        pub feasibility: Check,
        /// If feasibility passed: up to how many objects per type before a step it was searched. Null
        /// if it is proved for all methods, or did not pass.
        pub feasibility_bound: Option<u32>,
        /// Methods proved to have a legal outcome for every input, for any number of objects.
        pub feasibility_proved: Option<Vec<String>>,
        /// The `checks R without P` lines of the source. Absent when there are none.
        pub dependencies: Option<Check>,
        /// Claims of kind `goal` and `given` that were judged. Set by [`Report::conclude`].
        pub goals: u32,
        /// Goals without meaning in this mode. Set by [`Report::conclude`].
        pub goals_inapplicable: Option<u32>,
        /// Methods with a reachable input that leaves them without a legal continuation.
        pub stuck: Vec<String>,
        /// Remarks about operations that nobody can use. Nothing depends on them.
        pub usability: Usability,
        /// Consistent methods that can never succeed.
        pub no_success: Vec<String>,
        /// Goals without meaning in this mode. They neither passed nor failed.
        pub not_applicable: Vec<String>,
        /// What each of them would need.
        pub missing_context: Option<Vec<MissingContext>>,
    }

    pub struct MissingContext {
        pub id: String,
        /// Completes "requires", such as `an initial world`.
        pub requires: String,
    }

    pub struct Check {
        pub status: Status,
        pub detail: Option<String>,
    }

    pub struct Claim {
        /// `Owner.name` or a generated `Owner.member#kind[n]`.
        pub id: String,
        pub kind: ClaimKind,
        /// Absent only for a constraint, which is not something to prove.
        pub verdict: Option<Verdict>,
        /// Canonical source text.
        pub statement: Option<String>,
        pub judgments: Vec<Judgment>,
        /// IDs in the proof that was found.
        pub supports: Vec<String>,
        /// Supports that are marked `:: assumption`. An `ensures` is missing here if there is a proof without
        /// it.
        pub assumptions_relied_on: Vec<String>,
        /// Constraints in the proof that compare consecutive commits. Null if it needs none.
        pub transaction_boundaries: Option<Vec<String>>,
        /// Goals this claim needed that are not established.
        pub unestablished: Vec<String>,
        /// Why the claim holds without saying anything, such as an empty domain.
        pub vacuity: Option<String>,
        /// Present for every `Unsupported` that is not explained by `unestablished`.
        pub limitation: Option<Limitation>,
        pub counterexample: Option<Counterexample>,
        pub span: Option<Span>,
        /// Only for goals under `--open-inventories`.
        pub open_inventories: Option<OpenInventories>,
    }

    pub struct OpenInventories {
        pub outcome: OpenOutcome,
        /// Inventories and seals in the proof that was found with them.
        pub bounds: Vec<String>,
        /// The step that now breaks the claim.
        pub action: Option<String>,
        /// Whether a history from an admitted start performs it.
        pub reachable: bool,
    }

    /// One step of the argument, such as `base` or `preserved by Queue.push`.
    pub struct Judgment {
        pub name: String,
        pub status: Status,
        pub detail: Option<String>,
    }

    pub struct Limitation {
        /// Stable code from `docs/limitations.md`, such as `L-bound`.
        pub code: String,
        pub text: String,
    }

    /// A history from an admitted start, in source names. One world means a snapshot.
    pub struct Counterexample {
        /// Values of the claim's variables.
        pub bindings: Vec<Binding>,
        pub worlds: Vec<World>,
        pub note: Option<String>,
    }

    pub struct Binding {
        pub name: String,
        pub value: String,
    }

    pub struct World {
        /// Such as `start` or `after 1`.
        pub label: String,
        /// The outer operation that led here from the previous world.
        pub step: Option<String>,
        /// What happened inside that operation: nested calls, attempts, deliveries.
        pub events: Vec<String>,
        pub objects: Vec<Object>,
        pub facts: Vec<Fact>,
    }

    pub struct Object {
        pub name: String,
        pub entity: String,
    }

    pub struct Fact {
        /// Such as `Job.~owner`.
        pub relation: String,
        pub arguments: Vec<String>,
        /// Absent when either value refutes the claim.
        pub value: Option<bool>,
    }

    pub struct Assumption {
        pub id: String,
        pub reason: String,
        pub span: Option<Span>,
    }

    pub struct Inventory {
        pub id: String,
        /// Such as `action seal`, `descendant seal` or `direct inventory`.
        pub kind: String,
        /// Claims whose proof used it.
        pub relied_on_by: Vec<String>,
        pub span: Option<Span>,
    }

    pub struct EvidenceSection {
        /// One entry per supplied evidence annotation.
        pub items: Vec<EvidenceItem>,
        pub gaps: Vec<Gap>,
        /// Goals that need no evidence of their own, because a proof hands on that of its premises.
        pub covered: Option<Vec<Covered>>,
        pub receipts: Vec<Receipt>,
    }

    pub struct Covered {
        pub id: String,
        /// What the proof rests on. Empty for a proof from the declarations alone.
        pub via: Vec<String>,
        pub detail: String,
    }

    pub struct EvidenceItem {
        /// Claim or declaration the annotation is attached to.
        pub id: String,
        /// Canonical source text of the annotation.
        pub annotation: String,
        pub status: EvidenceStatus,
        pub detail: Option<String>,
        /// `sampled` or `exhaustive`, as the annotation asks. Null for a citation, like the next two.
        pub requested_coverage: Option<String>,
        /// The same as the checker reports it. Null if it reports nothing.
        pub reported_coverage: Option<String>,
        /// What a check that passed established.
        pub coverage: Option<String>,
        /// When the check really ran, if a receipt was used in its place (`--reuse-receipts`).
        pub reused: Option<String>,
        pub span: Option<Span>,
    }

    /// A claim in scope without evidence.
    pub struct Gap {
        pub id: String,
        /// Demanded by `:: requires evidence`, so it always prevents acceptance. Other gaps do so
        /// only under `--require-evidence`.
        pub required: bool,
        pub detail: Option<String>,
    }

    pub struct Receipt {
        pub id: String,
        pub status: ReceiptStatus,
        pub detail: Option<String>,
    }

    pub struct Solver {
        pub name: String,
        pub version: String,
        pub seed: Option<u32>,
        pub scope: Option<u32>,
        pub depth: Option<Depth>,
        pub steps: Option<u32>,
        pub timeout_ms: Option<u64>,
    }

    pub struct Acceptance {
        /// Of the target alone, if there is one. Null if the design was not verified, as with `pudding evidence`.
        pub accepted: Option<bool>,
        /// The target that acceptance is limited to. Null if it is about the whole design.
        pub target: Option<String>,
        pub mode: Mode,
        /// Everything that prevents acceptance, or for `pudding evidence` what its evidence lacks. Empty exactly
        /// when there is nothing of the kind.
        pub reasons: Vec<String>,
    }

    /// Acceptance rules in force.
    pub struct Mode {
        pub no_assumptions: bool,
        pub require_evidence: bool,
        /// Evidence was not run, so nothing can be accepted.
        pub offline: bool,
        /// Codes of the warnings that prevent acceptance, or `all`. Absent if none does.
        pub fail_on_warning: Option<Vec<String>>,
    }
}

impl From<&Options> for Mode {
    fn from(o: &Options) -> Mode {
        Mode {
            no_assumptions: o.no_assumptions,
            require_evidence: o.require_evidence,
            offline: o.offline,
            fail_on_warning: (!o.fail_on_warning.is_empty()).then(|| o.fail_on_warning.clone()),
        }
    }
}

impl Check {
    pub fn new(status: Status) -> Check {
        Check { status, detail: None }
    }
    pub fn with_detail(status: Status, detail: impl Into<String>) -> Check {
        Check { status, detail: Some(detail.into()) }
    }
}

impl Claim {
    pub fn new(id: impl Into<String>, kind: ClaimKind, verdict: Option<Verdict>) -> Claim {
        Claim {
            id: id.into(),
            kind,
            verdict,
            statement: None,
            judgments: Vec::new(),
            supports: Vec::new(),
            assumptions_relied_on: Vec::new(),
            transaction_boundaries: None,
            unestablished: Vec::new(),
            vacuity: None,
            limitation: None,
            counterexample: None,
            span: None,
            open_inventories: None,
        }
    }
}

impl Report {
    /// A report with nothing checked: every check is `NotRun`, so it cannot be accepted as is.
    pub fn new(command: &str, entry: &str, options: &Options) -> Report {
        Report {
            version: VERSION,
            command: command.into(),
            phases: None,
            settings: None,
            stale_files: None,
            source: SourceSection {
                entry: entry.into(),
                root: None,
                empty: None,
                claim: None,
                target_kind: None,
                files: Vec::new(),
                selections: Vec::new(),
                observations: None,
                observation_mode: None,
                without: options.without.clone(),
                open_inventories: options.open_inventories,
            },
            diagnostics: Vec::new(),
            checks: Checks {
                link: Check::new(Status::NotRun),
                consistency: Check::new(Status::NotRun),
                feasibility: Check::new(Status::NotRun),
                feasibility_bound: None,
                feasibility_proved: None,
                usability: Usability::default(),
                dependencies: None,
                goals: 0,
                goals_inapplicable: None,
                stuck: Vec::new(),
                no_success: Vec::new(),
                not_applicable: Vec::new(),
                missing_context: None,
            },
            claims: Vec::new(),
            assumptions: Vec::new(),
            inventories: Vec::new(),
            evidence: EvidenceSection { items: Vec::new(), gaps: Vec::new(), covered: None, receipts: Vec::new() },
            solver: None,
            acceptance: Acceptance { accepted: Some(false), target: None, mode: options.into(), reasons: Vec::new() },
            exit: Exit::Fail,
        }
    }

    /// Limit the report to a target. The design stays as it is in `source.root`.
    pub fn focus(&mut self, target: Option<(&str, Option<TargetKind>)>) {
        self.source.claim = target.map(|(id, _)| id.into());
        self.source.target_kind = target.and_then(|(_, kind)| kind);
        self.acceptance.target = self.source.claim.clone();
    }

    /// Compare the sources and observations of a saved report with the files as they are now. What the
    /// run found stays as it was. A report does not say where it ran, so relative paths are looked up
    /// from the working directory.
    pub fn check_freshness(&mut self) {
        let current = |f: &SourceFile| {
            // A document can name anything, and reading a device or a pipe may never end.
            std::fs::metadata(&f.path).is_ok_and(|m| m.is_file())
                && std::fs::read(&f.path).is_ok_and(|bytes| sha256::hex(sha256::sha256(bytes)) == f.sha256)
        };
        let files = self.source.files.iter().chain(&self.source.observations);
        let stale: Vec<String> = files.filter(|f| !current(f)).map(|f| f.path.clone()).collect();
        self.stale_files = (!stale.is_empty()).then_some(stale);
    }

    /// Whether the design was verified. `pudding evidence` runs the evidence alone and says nothing about the design.
    pub fn is_verified(&self) -> bool {
        self.command != "evidence"
    }

    /// Count the goals and derive acceptance and the exit code from everything else. An empty design is
    /// never accepted.
    ///
    /// `pudding check --offline` is never accepted, yet exits 0 when the formal result passes: the
    /// preview that was asked for succeeded.
    ///
    /// `pudding evidence` neither accepts nor refuses a design. Its exit code is about the evidence.
    pub fn conclude(&mut self) {
        let goal = |c: &&Claim| matches!(c.kind, ClaimKind::Goal | ClaimKind::Given);
        self.checks.goals = self.claims.iter().filter(goal).count() as u32;
        self.checks.goals_inapplicable = Some(self.checks.not_applicable.len() as u32);

        let mut formal = Vec::new();
        if self.source.empty == Some(true) {
            formal.push("the design is empty".to_string());
        }
        let verified = self.is_verified();
        if verified {
            self.formal_reasons(&mut formal);
        }
        let mode = &self.acceptance.mode;
        let ran = [(Phase::Link, true), (Phase::Verification, verified), (Phase::Evidence, !mode.offline)];
        self.phases = Some(ran.into_iter().filter(|(_, ran)| *ran).map(|(phase, _)| phase).collect());
        let mut evidence = Vec::new();
        if mode.offline {
            evidence.push("evidence was not run (--offline)".to_string());
        } else {
            for item in self.evidence.items.iter().filter(|i| i.status != EvidenceStatus::Passed) {
                evidence.push(format!("evidence for {} is {}", item.id, item.status.name()));
            }
            for gap in &self.evidence.gaps {
                if gap.required {
                    evidence.push(format!("{} requires evidence and has none", gap.id));
                } else if mode.require_evidence {
                    evidence.push(format!("{} has no evidence (--require-evidence)", gap.id));
                }
            }
        }
        let failed = !formal.is_empty() || !mode.offline && !evidence.is_empty();
        self.exit = if failed { Exit::Fail } else { Exit::Pass };
        formal.extend(evidence);
        self.acceptance.accepted = verified.then_some(formal.is_empty());
        self.acceptance.reasons = formal;
    }

    fn formal_reasons(&self, reasons: &mut Vec<String>) {
        let fatal = self.acceptance.mode.fail_on_warning.as_deref().unwrap_or_default();
        let fatal = |d: &&DiagnosticEntry| {
            d.severity == Severity::Warning && fatal.iter().any(|w| *w == ALL_WARNINGS || *w == d.code)
        };
        for d in self.diagnostics.iter().filter(fatal) {
            reasons.push(format!("warning {} at {}:{}:{} (--fail-on-warning)", d.code, d.file, d.line, d.column));
        }
        let checks = &self.checks;
        let named =
            [("link", &checks.link), ("consistency", &checks.consistency), ("feasibility", &checks.feasibility)];
        for (name, check) in named.into_iter().chain(checks.dependencies.iter().map(|c| ("dependency check", c))) {
            let state = match check.status {
                Status::Passed | Status::NotApplicable => continue,
                Status::Failed => "failed",
                Status::Inconclusive => "is inconclusive",
                Status::NotRun => "was not run",
            };
            reasons.push(format!("{name} {state}"));
        }
        for method in &checks.stuck {
            reasons.push(format!("{method} can get stuck"));
        }
        for claim in &self.claims {
            match claim.verdict {
                Some(Verdict::Satisfied) => {}
                None if claim.kind == ClaimKind::Constraint => {}
                None => reasons.push(format!("{} has no verdict", claim.id)),
                Some(v) => reasons.push(format!("{} is {}", claim.id, v.name())),
            }
            if self.acceptance.mode.no_assumptions && !claim.assumptions_relied_on.is_empty() {
                let list = claim.assumptions_relied_on.join(", ");
                reasons.push(format!("{} relies on {list} (--no-assumptions)", claim.id));
            }
        }
    }

    pub fn to_json(&self) -> Json {
        Codec::to_json(self)
    }

    pub fn from_json(json: &Json) -> Result<Report, String> {
        let Some(version) = json.get("version") else { return Err("report.version: missing".into()) };
        if version.as_i64() != Some(VERSION.into()) {
            return Err(format!("report.version: {version} is not supported; this pudding reads version {VERSION}"));
        }
        if json.get("claims").is_none() {
            return Err("this is not a report of `pudding check` or `pudding evidence`".into());
        }
        Codec::from_json(json, "report")
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    fn passing() -> Report {
        let mut r = Report::new("check", "queue.pudding", &Options::default());
        for check in [&mut r.checks.link, &mut r.checks.consistency, &mut r.checks.feasibility] {
            check.status = Status::Passed;
        }
        r
    }

    fn span() -> Option<Span> {
        Some(Span { file: "queue.pudding".into(), line: 3, column: 5, end_line: 4, end_column: 1 })
    }

    /// Every section filled, every optional member present at least once.
    pub(crate) fn full() -> Report {
        let mut r = passing();
        r.source.root = Some("Production".into());
        r.focus(Some(("Queue.consistent", Some(TargetKind::Claim))));
        r.source.files = vec![SourceFile { path: "queue.pudding".into(), sha256: "ab".repeat(32) }];
        r.source.empty = Some(false);
        r.source.observations = Some(SourceFile { path: "w.json".into(), sha256: "cd".repeat(32) });
        r.source.observation_mode = Some(ObservationMode::Start);
        r.settings = Some(Settings {
            trust_evidence: true,
            reuse_receipts: false,
            review: "graph".into(),
            depth: Depth::Levels(2),
            evidence_timeout_ms: 60_000,
            jobs: Some(4),
            z3: Some("z3".into()),
        });
        r.source.selections = vec![Selection { role: "Storage".into(), realization: "Disk".into() }];
        r.source.without = vec!["Relay.block".into()];
        r.diagnostics = vec![DiagnosticEntry {
            code: "W0001".into(),
            severity: Severity::Warning,
            message: "unused \"name\"".into(),
            file: "queue.pudding".into(),
            line: 1,
            column: 1,
            end_line: 1,
            end_column: 4,
            help: Some("remove it".into()),
            related: vec![Related { label: "declared here".into(), span: span().unwrap() }],
        }];
        r.checks.feasibility = Check::with_detail(Status::Inconclusive, "timeout");
        r.checks.dependencies = Some(Check::with_detail(Status::Passed, "Q without P: refuted"));
        r.checks.feasibility_bound = Some(2);
        r.checks.feasibility_proved = Some(vec!["Queue.push".into()]);
        r.checks.stuck = vec!["Dispatch.submit".into()];
        r.checks.no_success = vec!["Gate.check".into()];
        r.checks.not_applicable = vec!["seeded".into()];
        r.checks.missing_context =
            Some(vec![MissingContext { id: "seeded".into(), requires: "an initial world".into() }]);

        let mut proved = Claim::new("Queue.consistent", ClaimKind::Goal, Some(Verdict::Satisfied));
        proved.statement = Some("!(~empty and ~full)".into());
        proved.judgments = vec![
            Judgment { name: "base".into(), status: Status::Passed, detail: None },
            Judgment { name: "preserved by Queue.push".into(), status: Status::Passed, detail: Some("frame".into()) },
        ];
        proved.supports = vec!["Queue.start".into(), "Queue.push#ensures[1]".into()];
        proved.assumptions_relied_on = vec!["Queue.start".into()];
        proved.vacuity = Some("no Queue exists".into());
        proved.span = span();
        proved.open_inventories = Some(OpenInventories {
            outcome: OpenOutcome::Depended,
            bounds: vec!["Queue#closed[1]".into()],
            action: Some("an undeclared action of Queue".into()),
            reachable: true,
        });

        let fact = |relation: &str, args: &[&str], value| Fact {
            relation: relation.into(),
            arguments: args.iter().map(|a| a.to_string()).collect(),
            value,
        };
        let world = |label: &str, step: Option<&str>, facts| World {
            label: label.into(),
            step: step.map(String::from),
            events: step.iter().map(|_| "emits Mail(m1)".to_string()).collect(),
            objects: vec![Object { name: "j1".into(), entity: "Job".into() }],
            facts,
        };
        let mut refuted = Claim::new("Job.owner#given", ClaimKind::Given, Some(Verdict::Violated));
        refuted.counterexample = Some(Counterexample {
            bindings: vec![Binding { name: "self".into(), value: "j1".into() }],
            worlds: vec![
                world("start", None, vec![fact("Job.~owner", &["j1", "w1"], Some(true))]),
                world(
                    "after 1",
                    Some("Job.drop(j1)"),
                    vec![fact("Job.~owner", &["j1", "w1"], Some(false)), fact("Job.~late", &["j1"], None)],
                ),
            ],
            note: Some("replayed".into()),
        });
        let mut open = Claim::new("Job.ownerActive", ClaimKind::Goal, Some(Verdict::Unsupported));
        open.unestablished = vec!["Job.owner#given".into()];
        open.limitation = Some(Limitation { code: "L-bound".into(), text: "no history within 3 steps".into() });
        r.claims = vec![
            proved,
            refuted,
            open,
            Claim::new("Queue.start", ClaimKind::Constraint, None),
            Claim::new("Queue.reset", ClaimKind::Method, Some(Verdict::Conflicted)),
        ];
        r.assumptions =
            vec![Assumption { id: "Queue.start".into(), reason: "The operator provisions it.".into(), span: span() }];
        r.inventories = vec![Inventory {
            id: "Queue.writers".into(),
            kind: "direct inventory".into(),
            relied_on_by: vec!["Queue.consistent".into()],
            span: None,
        }];
        r.evidence.items = EvidenceStatus::ALL
            .iter()
            .map(|s| EvidenceItem {
                id: "Queue.writers".into(),
                annotation: "exhaustive verify-writers()".into(),
                status: *s,
                detail: Some("exit status 1".into()),
                requested_coverage: Some("exhaustive".into()),
                reported_coverage: Some("sampled".into()),
                coverage: Some("sampled".into()),
                reused: Some("2026-12-29T08:30:00Z".into()),
                span: None,
            })
            .collect();
        r.evidence.gaps = vec![
            Gap { id: "Queue.pop".into(), required: true, detail: None },
            Gap { id: "Queue.push".into(), required: false, detail: Some("no annotation".into()) },
        ];
        r.evidence.covered = Some(vec![Covered {
            id: "Queue.consistent".into(),
            via: vec!["Queue.start".into()],
            detail: "covered via Queue.start".into(),
        }]);
        r.evidence.receipts = vec![Receipt { id: "Queue.pop".into(), status: ReceiptStatus::Stale, detail: None }];
        r.solver = Some(Solver {
            name: "z3".into(),
            version: "4.13.3".into(),
            seed: Some(0),
            scope: Some(3),
            depth: Some(Depth::All),
            steps: None,
            timeout_ms: Some(10_000),
        });
        r.conclude();
        r
    }

    #[test]
    fn json_round_trip() {
        let stale = Report { stale_files: Some(vec!["queue.pudding".into()]), ..full() };
        for r in [full(), stale, passing()] {
            let text = r.to_json().to_pretty();
            let back = Report::from_json(&Json::parse(&text).unwrap()).unwrap();
            assert_eq!(back, r);
            assert_eq!(back.to_json().to_pretty(), text);
        }
    }

    #[test]
    fn reading_is_strict_about_shape_and_lenient_about_additions() {
        let mut json = full().to_json();
        json.set("added_later", 1);
        assert_eq!(Report::from_json(&json), Ok(full()));

        let error = |key: &str, value: Json| {
            let mut json = full().to_json();
            json.set(key, value);
            Report::from_json(&json).unwrap_err()
        };
        assert!(error("version", 1.into()).contains("not supported"));
        assert!(error("exit", 9.into()).contains("report.exit"));
        let claim = Json::obj([("id", "A".into()), ("kind", "goal".into()), ("verdict", "Fine".into())]);
        assert_eq!(error("claims", Json::Array(vec![claim])), "report.claims[0].verdict: unknown value `Fine`");
        assert_eq!(
            error("assumptions", Json::arr([Json::obj([("id", "A".into())])])),
            "report.assumptions[0].reason: missing"
        );
        let other = Json::obj([("version", VERSION.into()), ("files", Json::Array(vec![]))]);
        assert!(Report::from_json(&other).unwrap_err().contains("not a report"));
    }

    #[test]
    fn nothing_run_is_not_accepted() {
        let mut r = Report::new("check", "a.pudding", &Options::default());
        r.conclude();
        assert_eq!((r.acceptance.accepted, r.exit, r.acceptance.reasons.len()), (Some(false), Exit::Fail, 3));
    }

    #[test]
    fn acceptance() {
        let run = |change: &dyn Fn(&mut Report)| {
            let mut r = passing();
            change(&mut r);
            r.conclude();
            assert_eq!(r.acceptance.accepted, r.is_verified().then_some(r.acceptance.reasons.is_empty()));
            (r.acceptance.accepted, r.exit)
        };
        let item = |status| EvidenceItem { status, ..full().evidence.items[0].clone() };
        let gap = |required| Gap { id: "A".into(), required, detail: None };
        let (yes, no) = ((Some(true), Exit::Pass), (Some(false), Exit::Fail));

        assert_eq!(run(&|_| ()), yes);
        assert_eq!(run(&|r| r.checks.consistency.status = Status::Inconclusive), no);
        assert_eq!(run(&|r| r.checks.consistency.status = Status::NotApplicable), yes);
        assert_eq!(run(&|r| r.checks.no_success.push("M".into())), yes);
        assert_eq!(run(&|r| r.checks.dependencies = Some(Check::new(Status::Passed))), yes);
        assert_eq!(run(&|r| r.checks.dependencies = Some(Check::new(Status::Inconclusive))), no);
        for v in Verdict::ALL {
            let want = if *v == Verdict::Satisfied { yes } else { no };
            assert_eq!(run(&|r| r.claims.push(Claim::new("A", ClaimKind::Goal, Some(*v)))), want);
        }
        assert_eq!(run(&|r| r.claims.push(Claim::new("A", ClaimKind::Constraint, None))), yes);
        assert_eq!(run(&|r| r.claims.push(Claim::new("A", ClaimKind::Goal, None))), no);
        for s in EvidenceStatus::ALL {
            let want = if *s == EvidenceStatus::Passed { yes } else { no };
            assert_eq!(run(&|r| r.evidence.items.push(item(*s))), want);
        }
        assert_eq!(run(&|r| r.evidence.gaps.push(gap(true))), no);
        assert_eq!(run(&|r| r.evidence.gaps.push(gap(false))), yes);
        assert_eq!(
            run(&|r| {
                r.acceptance.mode.require_evidence = true;
                r.evidence.gaps.push(gap(false));
            }),
            no
        );
        let relying = |r: &mut Report| {
            let mut c = Claim::new("A", ClaimKind::Goal, Some(Verdict::Satisfied));
            c.assumptions_relied_on.push("S".into());
            r.claims.push(c);
        };
        assert_eq!(run(&relying), yes);
        assert_eq!(
            run(&|r| {
                r.acceptance.mode.no_assumptions = true;
                relying(r);
            }),
            no
        );
        let warned = |selected: &'static [&'static str], severity| {
            run(&move |r| {
                r.acceptance.mode.fail_on_warning = Some(selected.iter().map(|s| s.to_string()).collect());
                r.diagnostics =
                    vec![DiagnosticEntry { code: "W3001".into(), severity, ..full().diagnostics[0].clone() }];
            })
        };
        assert_eq!(warned(&["W3001"], Severity::Warning), no);
        assert_eq!(warned(&["W1001", "W3001"], Severity::Warning), no);
        assert_eq!(warned(&["all"], Severity::Warning), no);
        assert_eq!(warned(&["W1001"], Severity::Warning), yes);
        assert_eq!(warned(&["all"], Severity::Note), yes);
        // Nothing at all is no acceptance, even if there is nothing to object to.
        assert_eq!(run(&|r| r.source.empty = Some(false)), yes);
        assert_eq!(run(&|r| r.source.empty = Some(true)), no);
        // A preview is never accepted; its exit follows the formal result alone.
        assert_eq!(
            run(&|r| {
                r.acceptance.mode.offline = true;
                r.evidence.items.push(item(EvidenceStatus::SkippedOffline));
            }),
            (Some(false), Exit::Pass)
        );
        assert_eq!(
            run(&|r| {
                r.acceptance.mode.offline = true;
                r.source.empty = Some(true);
            }),
            no
        );
        assert_eq!(
            run(&|r| {
                r.acceptance.mode.offline = true;
                r.claims.push(Claim::new("A", ClaimKind::Goal, Some(Verdict::Violated)));
            }),
            no
        );
    }

    #[test]
    fn evidence_alone_neither_accepts_nor_refuses() {
        let mut r = Report::new("evidence", "queue.pudding", &Options::default());
        r.conclude();
        assert_eq!((r.acceptance.accepted, r.exit), (None, Exit::Pass));
        r.evidence.items.push(EvidenceItem { status: EvidenceStatus::Failed, ..full().evidence.items[0].clone() });
        r.conclude();
        assert_eq!((r.acceptance.accepted, r.exit, r.acceptance.reasons.len()), (None, Exit::Fail, 1));
        assert_eq!(r.phases, Some(vec![Phase::Link, Phase::Evidence]));
    }

    #[test]
    fn goals_count_requirements_and_singular_givens() {
        assert_eq!(full().checks.goals, 3);
    }
}
