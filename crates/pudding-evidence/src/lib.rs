//! Evidence: connects the claims of a model to a real system.
//!
//! [`evaluate`] runs the checks a design supplies with `:: evidence`, compares them with
//! `:: requires evidence`, and reports what is not covered. The result stands beside the formal
//! verification and never changes it: a check that fails withdraws support for a claim, it does
//! not refute the claim.
//!
//! Only [`evaluate`] and [`evaluate_with`] execute anything. The protocol between pudding and checker
//! programs is provisional and lives in [`protocol`]. See README.md.

mod citation;
mod coverage;
pub mod pattern;
pub mod protocol;
pub mod receipt;
mod record;
pub mod runner;
pub mod subject;

pub use coverage::{Covered, Others, Premise, Proofs, Retry, Search, SupportMap};
pub use protocol::{Coverage, InputSet};
pub use receipt::{Receipt, Receipts, Stored};
pub use runner::{Invocation, Outcome, ProcessRunner, Runner};
pub use subject::{ClaimKey, Subject};

use pattern::{argument_strings, evidence_text, kind_name};
use pudding_sema::core::*;
use pudding_sema::Source;
use pudding_syntax::ast::CheckKind;
use pudding_util::{sha256, Json, Span};
use receipt::{Binding, Input, Origin, Store};
use record::Records;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub const DEFAULT_TIMEOUT: Duration = Duration::from_secs(60);

#[derive(Clone, Debug)]
pub struct EvidenceOptions {
    /// Trust that the user grants for this run, with `--trust-evidence`. Without it commands are
    /// `blocked`. Nothing in the project or the environment can set it.
    pub trusted: bool,
    /// Run nothing, not even citation checks.
    pub offline: bool,
    pub require_evidence: bool,
    pub timeout: Duration,
    pub depth: Depth,
    pub review: Review,
    /// Claims and declarations to look at, with everything they need. Empty means all.
    pub scope: Vec<String>,
    /// Accept a current receipt of a passing run instead of running its check. Off by default,
    /// because every supplied check runs. Applies only to receipts whose checker declared its inputs
    /// complete: nothing else shows that the system is still the same. Trust is needed all the same,
    /// and the run has to be on record in `records`.
    pub reuse_receipts: bool,
    /// Record receipts below the module root.
    pub record: bool,
    /// Directory outside the project for the user's own runs. It tells their receipts from those that
    /// somebody else wrote. Without it no receipt is reused.
    pub records: Option<PathBuf>,
}

impl Default for EvidenceOptions {
    fn default() -> EvidenceOptions {
        EvidenceOptions {
            trusted: false,
            offline: false,
            require_evidence: false,
            timeout: DEFAULT_TIMEOUT,
            depth: Depth::All,
            review: Review::Graph,
            scope: vec![],
            reuse_receipts: false,
            record: true,
            records: None,
        }
    }
}

/// Call edges a checker should follow from the subject. pudding records it and passes it on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Depth {
    Levels(u32),
    All,
}

/// What makes a new review necessary. pudding records it and passes it on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Review {
    Scoped,
    Graph,
    Source,
}

impl Depth {
    pub fn name(self) -> String {
        match self {
            Depth::Levels(n) => n.to_string(),
            Depth::All => "all".into(),
        }
    }
    pub(crate) fn to_json(self) -> Json {
        match self {
            Depth::Levels(n) => Json::Int(n.into()),
            Depth::All => "all".into(),
        }
    }
    pub(crate) fn from_json(json: &Json) -> Option<Depth> {
        match json {
            Json::Str(s) if s == "all" => Some(Depth::All),
            v => v.as_i64().and_then(|n| u32::try_from(n).ok()).map(Depth::Levels),
        }
    }
}

impl Review {
    pub fn name(self) -> &'static str {
        match self {
            Review::Scoped => "scoped",
            Review::Graph => "graph",
            Review::Source => "source",
        }
    }
    pub fn parse(s: &str) -> Option<Review> {
        [Review::Scoped, Review::Graph, Review::Source].into_iter().find(|r| r.name() == s)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Passed,
    /// Ran and did not pass. Says nothing against the claim itself.
    Failed,
    /// Not run for lack of trust, or a citation of a file outside the project.
    Blocked,
    /// Ran, but on files that differ from the current ones.
    Stale,
    /// The program or cited file is missing.
    Unavailable,
    /// Timeout, malformed result, or no conclusion.
    Inconclusive,
    SkippedOffline,
}

impl Status {
    const ALL: [Status; 7] = [
        Status::Passed,
        Status::Failed,
        Status::Blocked,
        Status::Stale,
        Status::Unavailable,
        Status::Inconclusive,
        Status::SkippedOffline,
    ];
    pub fn name(self) -> &'static str {
        match self {
            Status::Passed => "passed",
            Status::Failed => "failed",
            Status::Blocked => "blocked",
            Status::Stale => "stale",
            Status::Unavailable => "unavailable",
            Status::Inconclusive => "inconclusive",
            Status::SkippedOffline => "skipped-offline",
        }
    }
    pub(crate) fn parse(s: &str) -> Option<Status> {
        Status::ALL.into_iter().find(|x| x.name() == s)
    }
}

/// One supplied check.
#[derive(Clone, Debug)]
pub struct ItemResult {
    /// Claim or declaration the annotation is attached to.
    pub id: String,
    pub annotation: String,
    pub kind: CheckKind,
    pub status: Status,
    /// What the annotation asks for. Absent for a citation, which covers no behavior.
    pub requested: Option<Coverage>,
    /// What the checker reported, whatever the result.
    pub reported: Option<Coverage>,
    /// What the check established. Only for a `shell` check that passed.
    pub coverage: Option<Coverage>,
    /// When the check really ran, if a receipt was used in place of a run. Seconds since 1970, UTC.
    pub reused: Option<i64>,
    pub detail: Option<String>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RequirementStatus {
    /// Matching evidence is supplied and passed.
    Met,
    /// Matching evidence is supplied but did not pass. The item already prevents acceptance.
    Unpassed,
    /// No matching evidence. Always prevents acceptance.
    Unmet,
    /// An abstract declaration that nothing in this design implements. Listed only.
    NoProvider,
}

/// One `:: requires evidence` and one declaration that owes it.
#[derive(Clone, Debug)]
pub struct RequirementResult {
    /// Declaration that carries the requirement.
    pub id: String,
    pub provider: Option<String>,
    pub requirement: String,
    pub status: RequirementStatus,
    pub detail: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gap {
    pub id: String,
    /// Demanded by `:: requires evidence`. Other gaps count only under `require_evidence`.
    pub required: bool,
    pub detail: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReceiptStatus {
    /// A receipt speaks for this claim and check as they are now.
    Matched,
    Missing,
    /// There is a receipt, but what it is bound to has changed or no longer passes.
    Stale,
}

impl ReceiptStatus {
    pub fn name(self) -> &'static str {
        match self {
            ReceiptStatus::Matched => "matched",
            ReceiptStatus::Missing => "missing",
            ReceiptStatus::Stale => "stale",
        }
    }
}

/// State of the receipt of one check at the end of the run. Claims without any check and receipts
/// without a current claim have entries too.
#[derive(Clone, Debug)]
pub struct ReceiptResult {
    /// For a receipt whose clause is gone, the owner and kind without an ordinal.
    pub id: String,
    pub annotation: Option<String>,
    pub status: ReceiptStatus,
    pub detail: String,
    /// The receipt on disk.
    pub file: Option<PathBuf>,
}

#[derive(Clone, Debug)]
pub struct EvidenceReport {
    pub items: Vec<ItemResult>,
    pub requirements: Vec<RequirementResult>,
    pub gaps: Vec<Gap>,
    /// Goals that are covered through a verified proof and not by a check of their own.
    pub covered: Vec<Covered>,
    pub receipts: Vec<ReceiptResult>,
    /// The evidence allows acceptance. The formal result is a separate matter.
    pub accepted: bool,
    /// Everything that prevents it.
    pub reasons: Vec<String>,
}

/// Run the supplied checks with real processes. `sources` come from the same analysis as `model`.
pub fn evaluate(model: &Model, sources: &[Source], options: &EvidenceOptions, supports: &SupportMap) -> EvidenceReport {
    evaluate_with(model, sources, options, supports, &ProcessRunner::default())
}

/// [`evaluate`] with another way to run programs.
pub fn evaluate_with(
    model: &Model,
    sources: &[Source],
    options: &EvidenceOptions,
    supports: &SupportMap,
    runner: &dyn Runner,
) -> EvidenceReport {
    evaluate_searching(model, sources, options, supports, runner, None)
}

/// [`evaluate_with`], looking for other proofs. If coverage is required and a goal rests on something
/// without evidence, `search` tells whether the goal can be proved without it.
pub fn evaluate_searching(
    model: &Model,
    sources: &[Source],
    options: &EvidenceOptions,
    supports: &SupportMap,
    runner: &dyn Runner,
    search: Option<&Search>,
) -> EvidenceReport {
    let session = Session::new(model, sources, options, runner);
    let mut selected = subject::select(model, &options.scope, supports);
    let mut done = Done::default();
    let mut requirements = session.extend(&mut selected, &mut done);

    let mut proofs = supports.clone();
    let mut cover = coverage::Cover::new(model, &done.items, &proofs);
    if let Some(search) = search.filter(|_| options.require_evidence && !options.offline) {
        let mut withdrawn = vec![];
        loop {
            let open = cover.unsupported(&selected);
            // A premise that nobody looked at yet may have evidence, unless nothing is attached to it.
            let unknown = |id: &str| !selected.has(id) && session.has_command(id);
            let without: Vec<String> = cover.uncovered_premises().filter(|id| !unknown(id)).collect();
            if open.is_empty() || without.is_empty() || without == withdrawn {
                break;
            }
            let mut found = search(&without);
            for id in open {
                let known = proofs.entry(id.clone()).or_default();
                known.others = match found.remove(&id) {
                    Some(Retry::Proof(used)) => {
                        // Its premises may lie outside the selection, and count with their evidence.
                        used.iter().for_each(|p| selected.add(p));
                        if !known.verified.contains(&used) {
                            known.verified.push(used);
                        }
                        Others::NotSearched
                    }
                    Some(Retry::NoProof) => Others::None,
                    Some(Retry::Unresolved(why)) => Others::Unresolved(why),
                    None => Others::Unresolved("the search gave no answer".into()),
                };
            }
            requirements = session.extend(&mut selected, &mut done);
            cover = coverage::Cover::new(model, &done.items, &proofs);
            withdrawn = without;
        }
    }
    let Done { items, mut receipts, .. } = done;
    receipts.extend(session.without_check(&selected));

    let requirements: Vec<_> = requirements.iter().flat_map(|r| coverage::check(model, r, &items)).collect();
    let mut gaps = vec![];
    for r in &requirements {
        match r.status {
            RequirementStatus::Unmet => {
                let id = r.provider.clone().unwrap_or_else(|| r.id.clone());
                gaps.push(Gap { id, required: true, detail: r.detail.clone() });
            }
            RequirementStatus::NoProvider => {
                gaps.push(Gap { id: r.id.clone(), required: false, detail: r.detail.clone() });
            }
            RequirementStatus::Met | RequirementStatus::Unpassed => {}
        }
    }
    // What only a proof needs that is no longer relied on, needs no evidence. What was selected for
    // its own sake does, whatever other proofs there are.
    let needed = subject::select(model, &options.scope, &cover.relied_on());
    gaps.extend(cover.gaps(&needed));
    let covered = cover.covered(&needed);
    for r in receipts.iter_mut().filter(|r| r.annotation.is_none() && r.status == ReceiptStatus::Missing) {
        if let Some(c) = covered.iter().find(|c| subject::bare(&c.id) == r.id) {
            r.detail = format!("none needed: {}", c.text());
        }
    }

    let mut reasons: Vec<String> =
        selected.unknown.iter().map(|id| format!("no active claim or declaration is named {id}")).collect();
    if options.offline {
        reasons.push("evidence was not run (--offline)".into());
        if options.require_evidence {
            reasons.push("--require-evidence cannot be met with --offline".into());
        }
    } else {
        let bad = items.iter().filter(|i| i.status != Status::Passed);
        reasons.extend(bad.map(|i| format!("evidence for {} is {}", i.id, i.status.name())));
    }
    for g in &gaps {
        if g.required {
            reasons.push(format!("{} lacks required evidence: {}", g.id, g.detail));
        } else if options.require_evidence && !options.offline {
            reasons.push(format!("{} has no evidence (--require-evidence): {}", g.id, g.detail));
        }
    }
    EvidenceReport { items, requirements, gaps, covered, receipts, accepted: reasons.is_empty(), reasons }
}

/// Compare the receipts on disk with the design, for `pudding receipts`. Executes nothing.
pub fn inspect_receipts(
    model: &Model,
    sources: &[Source],
    options: &EvidenceOptions,
    supports: &SupportMap,
    runner: &dyn Runner,
) -> Vec<ReceiptResult> {
    let selected = subject::select(model, &options.scope, supports);
    let session = Session::new(model, sources, options, runner);
    let checks = session.checks.iter().filter(|c| selected.has(&c.annotation.target));
    let mut out: Vec<_> = checks.map(|c| session.receipt_state(c, None)).collect();
    out.extend(session.without_check(&selected));
    out
}

/// Read the receipts below a module root, all or those of one claim. Get the key of a claim from
/// [`subject::describe`]; an id alone cannot select receipts, since its ordinal may have moved.
pub fn list_receipts(module_root: &Path, claim: Option<&ClaimKey>) -> Receipts {
    let mut all = Store::new(module_root).load();
    if let Some(key) = claim {
        all.items.retain(|s| s.receipt.binding.key() == *key);
    }
    all
}

/// Whether an id, with or without `@Heir`, names something active that a scope can select.
pub fn is_known(model: &Model, id: &str) -> bool {
    subject::known_ids(model).contains(subject::bare(id))
}

/// Everything that a scope can select.
pub fn known_ids(model: &Model) -> BTreeSet<String> {
    subject::known_ids(model)
}

/// Directory of the entry file. Receipts live below it.
pub fn module_root(sources: &[Source]) -> PathBuf {
    sources.first().and_then(|s| s.path.parent()).map(Path::to_path_buf).unwrap_or_default()
}

// ---- One run ----

/// One supplied annotation with everything its result is bound to.
struct Check<'a> {
    annotation: &'a Annotation,
    source: &'a Source,
    subject: Subject,
    binding: Binding,
    check: &'a EvidenceCheck,
    exhaustive: bool,
    dir: PathBuf,
}

/// What was evaluated so far, in the order of the checks.
#[derive(Default)]
struct Done {
    items: Vec<ItemResult>,
    receipts: Vec<ReceiptResult>,
    checks: BTreeSet<usize>,
}

struct Session<'a> {
    root: PathBuf,
    model: &'a Model,
    options: &'a EvidenceOptions,
    runner: &'a dyn Runner,
    checks: Vec<Check<'a>>,
    store: Store,
    records: Records,
    /// Receipts as they were before this run.
    found: Receipts,
    /// Places of all current checks.
    slots: BTreeSet<String>,
    roles: Json,
}

/// The receipt that a check can be compared with.
struct Baseline<'a> {
    stored: &'a Stored,
    /// Why it is not current.
    stale: Vec<String>,
}

impl<'a> Session<'a> {
    fn new(
        model: &'a Model,
        sources: &'a [Source],
        options: &'a EvidenceOptions,
        runner: &'a dyn Runner,
    ) -> Session<'a> {
        let root = module_root(sources);
        let role = |r: &RoleChoice| {
            let origin = match r.origin {
                RoleOrigin::Uses => "uses",
                RoleOrigin::Default => "default",
            };
            Json::obj([
                ("scope", model.owner(r.scope).path.as_str().into()),
                ("role", r.role.as_str().into()),
                ("implementation", r.implementation.as_str().into()),
                ("origin", origin.into()),
            ])
        };
        let mut roles: Vec<String> = model
            .roles
            .iter()
            .map(|r| format!("{}: {} = {}", model.owner(r.scope).path, r.role, r.implementation))
            .collect();
        roles.sort();
        roles.dedup();
        let mut checks = vec![];
        for annotation in &model.annotations {
            let AnnotationKind::Evidence { exhaustive, check } = &annotation.kind else { continue };
            let source = &sources[annotation.file.0 as usize];
            let dir = source.path.parent().map(Path::to_path_buf).unwrap_or_default();
            let subject = subject::describe(model, sources, &annotation.target, Some(annotation.span));
            let arguments = argument_strings(check);
            let program = (check.kind == CheckKind::Shell).then(|| arguments.first()).flatten();
            let binding = Binding {
                entry: model.files.first().cloned().unwrap_or_default(),
                root: model.root_name.clone(),
                claim_id: subject.id.clone(),
                subject: subject.owner.clone(),
                kind: subject.kind.clone(),
                anonymous: subject.anonymous,
                normalized_claim: subject.text.clone(),
                resolved: subject.resolved.clone(),
                roles: roles.clone(),
                check: kind_name(check.kind).into(),
                exhaustive: *exhaustive,
                program_sha256: program.and_then(|p| runner.identify(p, &dir)),
                arguments,
                declaring_file: source.name.clone(),
                declaring_sha256: digest(&source.text),
                working_dir: match dir.strip_prefix(&root) {
                    Ok(p) if p.as_os_str().is_empty() => ".".into(),
                    Ok(p) => p.display().to_string(),
                    Err(_) => dir.display().to_string(),
                },
                runner: protocol::runner_version(),
                depth: options.depth,
                review: options.review,
            };
            checks.push(Check { annotation, source, subject, binding, check, exhaustive: *exhaustive, dir });
        }
        let store = Store::new(&root);
        let records = Records::new(options.records.as_deref(), &root);
        let found = store.load();
        let slots = checks.iter().map(|c| c.binding.slot()).collect();
        let roles = Json::Array(model.roles.iter().map(role).collect());
        Session { root, model, options, runner, checks, store, records, found, slots, roles }
    }

    /// Evaluate the checks in the selection that were not evaluated yet, and those that the
    /// requirements in it look for.
    fn extend(&self, selected: &mut subject::Selected, done: &mut Done) -> Vec<coverage::Requirement<'a>> {
        let requirements: Vec<_> = coverage::requirements(self.model)
            .into_iter()
            .filter(|r| selected.has(r.target()) || r.providers.iter().any(|p| selected.has(p)))
            .collect();
        // A requirement in scope brings the evidence that is to meet it.
        requirements.iter().flat_map(|r| &r.providers).for_each(|p| selected.add(p));
        for (i, check) in self.checks.iter().enumerate() {
            if selected.has(&check.annotation.target) && done.checks.insert(i) {
                let (item, receipt) = self.evaluate(check);
                done.items.push(item);
                done.receipts.push(receipt);
            }
        }
        requirements
    }

    fn has_command(&self, id: &str) -> bool {
        let command = |c: &Check| c.check.kind == CheckKind::Shell && c.annotation.target == subject::bare(id);
        self.checks.iter().any(command)
    }

    /// The receipt in the place of this check, or else the newest one of a check with the same
    /// program on the same claim that is no longer declared: its arguments were edited.
    fn baseline(&self, c: &Check) -> Option<Baseline<'_>> {
        let slot = c.binding.slot();
        let all = || self.found.items.iter().filter(|s| s.baseline);
        let edited = |s: &&Stored| {
            let b = &s.receipt.binding;
            b.same_claim(&c.binding)
                && b.check == c.binding.check
                && b.arguments.first() == c.binding.arguments.first()
                && !self.slots.contains(&b.slot())
        };
        let stored = all()
            .find(|s| s.receipt.binding.slot() == slot)
            .or_else(|| all().filter(edited).max_by_key(|s| s.receipt.timestamp))?;
        Some(Baseline { stored, stale: stored.receipt.staleness(&c.binding, &self.root, &c.dir) })
    }

    /// The last run at this place, if it could not become the baseline.
    fn later_run(&self, c: &Check) -> Option<&Stored> {
        let slot = c.binding.slot();
        self.found.items.iter().find(|s| !s.baseline && s.receipt.binding.slot() == slot)
    }

    fn evaluate(&self, c: &Check) -> (ItemResult, ReceiptResult) {
        let shell = c.check.kind == CheckKind::Shell;
        let asked = if c.exhaustive { Coverage::Exhaustive } else { Coverage::Sampled };
        let item = |status, detail| ItemResult {
            id: c.annotation.target.clone(),
            annotation: evidence_text(c.exhaustive, c.check),
            kind: c.check.kind,
            status,
            requested: shell.then_some(asked),
            reported: None,
            coverage: None,
            reused: None,
            detail,
            span: c.annotation.span,
        };
        if self.options.offline {
            return (item(Status::SkippedOffline, None), self.receipt_state(c, None));
        }
        let baseline = self.baseline(c);
        // Why a receipt did not do, if one was to be used.
        let mut again = None;
        if shell {
            if !self.options.trusted {
                return (item(Status::Blocked, Some(protocol::TRUST_HELP.into())), self.receipt_state(c, None));
            }
            if self.options.reuse_receipts {
                match self.reusable(c, baseline.as_ref()) {
                    Ok(r) => {
                        let when = receipt::utc(r.timestamp);
                        let detail = format!("{}; not run again: receipt of {when}", r.coverage_text());
                        let (coverage, reused) = (Some(r.coverage()), Some(r.timestamp));
                        let item = item(Status::Passed, Some(detail));
                        let item = ItemResult { reported: r.reported, coverage, reused, ..item };
                        return (item, self.receipt_state(c, None));
                    }
                    Err(why) => again = Some(format!("no receipt could be reused: {why}")),
                }
            }
        }
        let receipt = self.run(c);
        let passed = receipt.result == Status::Passed;
        if !passed {
            // The pass before it no longer counts, whatever becomes of the receipts.
            self.record_name(c).into_iter().for_each(|name| self.records.remove(&name));
        }
        let detail = match (passed, shell) {
            (true, false) => Some("the text is present".into()),
            (true, true) => {
                let notes = receipt.notes.iter().cloned();
                let parts: Vec<String> = std::iter::once(receipt.coverage_text()).chain(notes).chain(again).collect();
                Some(parts.join("; "))
            }
            (false, _) => receipt.failure.clone(),
        };
        let state = self.record(c, baseline, &receipt);
        let coverage = (passed && shell).then(|| receipt.coverage());
        (ItemResult { reported: receipt.reported, coverage, ..item(receipt.result, detail) }, state)
    }

    /// The receipt that can stand in for a run of the check, or why there is none.
    fn reusable<'b>(&self, c: &Check, baseline: Option<&Baseline<'b>>) -> Result<&'b Receipt, String> {
        let slot = c.binding.slot();
        let places = [true, false].map(|b| self.store.file(&slot, b));
        if let Some((_, why)) = self.found.damaged.iter().find(|(f, _)| places.contains(f)) {
            return Err(why.clone());
        }
        let b = baseline.ok_or("no passing run is recorded")?;
        if let Some(why) = b.stale.first() {
            return Err(why.clone());
        }
        // An older pass is no answer to a newer failure.
        if let Some(last) = self.later_run(c).filter(|l| l.receipt.result != Status::Passed) {
            return Err(format!("the last run was {}", last.receipt.result.name()));
        }
        let receipt = &b.stored.receipt;
        if let Some(why) = receipt.untracked(&c.dir) {
            return Err(why);
        }
        // An argument that named nothing then may name a file now.
        if let Some(new) = argument_files(c, &receipt.inputs).first() {
            return Err(format!("input {} is new", new.path));
        }
        // Whoever can edit the project can write a receipt, but not the record of a run.
        let known = self.record_name(c).and_then(|name| self.records.read(&name));
        if known.is_none() || known != self.run_digest(c, receipt) {
            return Err("no matching run of this user is on record".into());
        }
        Ok(receipt)
    }

    fn record_name(&self, c: &Check) -> Option<String> {
        Some(digest(Json::arr([self.root.to_str()?, &c.binding.slot()]).to_compact()))
    }

    /// Stands for a run in the records: the whole receipt, with the inputs, the settings and the content
    /// of the checker, and besides it where the check ran and where the checker was found.
    fn run_digest(&self, c: &Check, receipt: &Receipt) -> Option<String> {
        let checker = self.runner.locate(c.binding.arguments.first()?, &c.dir)?;
        let parts = [c.dir.to_str()?.into(), checker.to_str()?.into(), receipt.to_json()];
        Some(digest(Json::Array(parts.into()).to_compact()))
    }

    /// Put a passing run on record, so that its receipt can stand in for the next one.
    fn remember(&self, c: &Check, run: &Receipt) {
        let checker = || c.binding.arguments.first().and_then(|p| self.runner.identify(p, &c.dir));
        // If the checker was replaced meanwhile, the receipt may name another one than the one that ran.
        if run.inputs_complete && run.binding.program_sha256.is_some() && checker() == run.binding.program_sha256 {
            if let (Some(name), Some(run)) = (self.record_name(c), self.run_digest(c, run)) {
                // Without a record the check runs again, and nothing is lost but time.
                let _ = self.records.write(&name, &run);
            }
        }
    }

    /// Execute the check now. The result is not stored yet.
    fn run(&self, c: &Check) -> Receipt {
        let mut out = Receipt {
            binding: c.binding.clone(),
            result: Status::Passed,
            reported: None,
            inputs: vec![],
            input_sets: vec![],
            inputs_complete: false,
            build: None,
            mapping: Json::Null,
            notes: None,
            failure: None,
            timestamp: now(),
        };
        if c.check.kind == CheckKind::Citation {
            (out.result, out.failure, out.inputs) = citation::check(&self.root, &c.dir, &c.binding.arguments);
        } else {
            let context = protocol::context(&protocol::Request {
                subject: &c.subject,
                entry: &c.binding.entry,
                root: &c.binding.root,
                roles: self.roles.clone(),
                exhaustive: c.exhaustive,
                argv: &c.binding.arguments,
                depth: self.options.depth,
                review: self.options.review,
                working_dir: c.dir.display().to_string(),
            });
            let outcome = self.runner.run(&Invocation {
                argv: c.binding.arguments.clone(),
                working_dir: c.dir.clone(),
                context: context.to_pretty(),
                timeout: self.options.timeout,
            });
            let judged = protocol::judge(c.exhaustive, &outcome);
            (out.result, out.failure) = (judged.status, judged.detail);
            (out.reported, out.input_sets) = (judged.coverage, judged.input_sets);
            out.inputs_complete = judged.inputs_complete;
            out.build = if out.inputs_complete { protocol::build() } else { None };
            (out.mapping, out.notes) = (judged.mapping, judged.notes);
            out.inputs = judged
                .inputs
                .into_iter()
                .map(|(path, sha256)| Input { path, sha256, origin: Origin::Checker })
                .collect();
            let files = argument_files(c, &out.inputs);
            out.inputs.extend(files);
        }
        if out.result == Status::Passed {
            // The check may have seen files that are no longer the current ones.
            let edited = std::fs::read(&c.source.path).map(digest).ok().as_ref() != Some(&c.binding.declaring_sha256);
            let changed =
                edited.then(|| format!("{} changed", c.source.name)).or_else(|| out.changed_input(&self.root, &c.dir));
            if let Some(what) = changed {
                (out.result, out.failure) = (Status::Stale, Some(format!("the result is for other files: {what}")));
            }
        }
        out
    }

    /// Store the result of a run. A failed or weaker run never replaces the baseline.
    fn record(&self, c: &Check, baseline: Option<Baseline>, run: &Receipt) -> ReceiptResult {
        // Nothing was looked at, so there is nothing to record.
        if !self.options.record || matches!(run.result, Status::Unavailable | Status::Blocked) {
            return self.receipt_state(c, None);
        }
        let slot = c.binding.slot();
        let write = |as_baseline| {
            self.store.write(run, as_baseline).err().map(|e| format!("the receipt cannot be stored: {e}"))
        };
        if run.result != Status::Passed {
            let problem = write(false);
            let mut state = self.receipt_state(c, Some(run.result));
            if let Some(p) = problem {
                state.detail = format!("{}; {p}", state.detail);
            }
            return state;
        }
        let approved = baseline.as_ref().map(|b| &b.stored.receipt);
        // A receipt for another text of the claim is no yardstick for this one.
        let comparable = approved.filter(|a| a.binding.normalized_claim == run.binding.normalized_claim);
        let weaker = comparable.map(|a| run.weaker_than(a)).unwrap_or_default();
        if !weaker.is_empty() {
            // A failure at the stronger settings must stay visible.
            let failed_before = self.later_run(c).is_some_and(|l| l.receipt.result != Status::Passed);
            let problem = if failed_before { None } else { write(false) };
            let mut state = self.receipt_state(c, None);
            state.detail = format!(
                "this run is weaker and does not replace the baseline: {}; {}",
                weaker.join(", "),
                state.detail
            );
            if let Some(p) = problem {
                state.detail = format!("{}; {p}", state.detail);
            }
            return state;
        }
        if let Some(problem) = write(true) {
            let mut state = self.receipt_state(c, None);
            state.detail = format!("{problem}; {}", state.detail);
            return state;
        }
        self.store.remove(&slot, false);
        self.remember(c, run);
        let mut detail = match &baseline {
            None => "recorded by this run".to_string(),
            Some(b) if b.stale.is_empty() => "confirmed by this run".into(),
            Some(b) => format!("renewed by this run, since {}", b.stale.join(" and ")),
        };
        if let Some(old) = approved {
            let old_slot = old.binding.slot();
            if old_slot != slot {
                self.store.remove(&old_slot, true);
                self.store.remove(&old_slot, false);
            }
            if old.mapping != run.mapping {
                detail += "; the checker reports another mapping than before";
            }
        }
        self.receipt(c, ReceiptStatus::Matched, detail, Some(self.store.file(&slot, true)))
    }

    fn receipt(&self, c: &Check, status: ReceiptStatus, detail: String, file: Option<PathBuf>) -> ReceiptResult {
        let annotation = Some(evidence_text(c.exhaustive, c.check));
        ReceiptResult { id: c.annotation.target.clone(), annotation, status, detail, file }
    }

    /// The receipts found before this run, judged for the check as it is now. `outcome` is the
    /// result of a run that did not pass.
    fn receipt_state(&self, c: &Check, outcome: Option<Status>) -> ReceiptResult {
        let later = self.later_run(c).map(|l| l.receipt.result).filter(|r| *r != Status::Passed);
        let bad = outcome.or(later).map(|s| format!("the last run was {}", s.name()));
        let Some(b) = self.baseline(c) else {
            let place = self.store.file(&c.binding.slot(), true);
            if let Some((file, why)) = self.found.damaged.iter().find(|(f, _)| *f == place) {
                return self.receipt(c, ReceiptStatus::Stale, format!("unusable receipt: {why}"), Some(file.clone()));
            }
            return self.receipt(
                c,
                ReceiptStatus::Missing,
                bad.unwrap_or_else(|| "no passing run is recorded".into()),
                None,
            );
        };
        let file = Some(b.stored.file.clone());
        let mut why = b.stale;
        why.extend(bad);
        if why.is_empty() {
            let detail = format!("recorded {}", receipt::utc(b.stored.receipt.timestamp));
            self.receipt(c, ReceiptStatus::Matched, detail, file)
        } else {
            self.receipt(c, ReceiptStatus::Stale, why.join("; "), file)
        }
    }

    /// Claims that no check is attached to, and receipts that no current check accounts for.
    fn without_check(&self, selected: &subject::Selected) -> Vec<ReceiptResult> {
        let checked: BTreeSet<&str> = self.checks.iter().map(|c| c.annotation.target.as_str()).collect();
        let mut out = vec![];
        let mut seen = BTreeSet::new();
        for id in coverage::claim_ids(self.model) {
            let id = subject::bare(&id).to_string();
            let owner = id.strip_suffix("#given").unwrap_or(&id);
            if checked.contains(id.as_str())
                || checked.contains(owner)
                || !selected.has(&id)
                || !seen.insert(id.clone())
            {
                continue;
            }
            let detail = "no check is attached".to_string();
            out.push(ReceiptResult { id, annotation: None, status: ReceiptStatus::Missing, detail, file: None });
        }
        let accounted: BTreeSet<PathBuf> =
            self.checks.iter().filter_map(|c| self.baseline(c)).map(|b| b.stored.file.clone()).collect();
        let entry = self.model.files.first().map_or("", String::as_str);
        for s in self.found.items.iter().filter(|s| s.baseline && !accounted.contains(&s.file)) {
            let b = &s.receipt.binding;
            if b.entry != entry
                || b.root != self.model.root_name
                || !(selected.is_everything() || selected.has(&b.subject))
            {
                continue;
            }
            let id = if b.anonymous { format!("{}#{}", b.subject, b.kind) } else { b.subject.clone() };
            let detail =
                format!("recorded for `{}`, which no current check covers", b.normalized_claim.replace('\n', "; "));
            out.push(ReceiptResult {
                id,
                annotation: None,
                status: ReceiptStatus::Stale,
                detail,
                file: Some(s.file.clone()),
            });
        }
        out
    }
}

/// Files that the arguments name. The checker need not report them.
fn argument_files(c: &Check, reported: &[Input]) -> Vec<Input> {
    const LARGEST: u64 = 256 * 1024 * 1024;
    let mut out: Vec<Input> = vec![];
    for path in c.binding.arguments.iter().skip(1) {
        let file = c.dir.join(path);
        let small = std::fs::metadata(&file).is_ok_and(|m| m.is_file() && m.len() <= LARGEST);
        if small && !reported.iter().chain(&out).any(|i| i.path == *path) {
            if let Ok(bytes) = std::fs::read(&file) {
                out.push(Input { path: path.clone(), sha256: digest(bytes), origin: Origin::Argument });
            }
        }
    }
    out
}

/// SHA-256 in hexadecimal.
pub(crate) fn digest(bytes: impl AsRef<[u8]>) -> String {
    sha256::hex(sha256::sha256(bytes))
}

fn now() -> i64 {
    SystemTime::now().duration_since(UNIX_EPOCH).ok().and_then(|d| i64::try_from(d.as_secs()).ok()).unwrap_or(0)
}
