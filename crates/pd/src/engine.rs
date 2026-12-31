//! The seam between the command line and the analyses.
//!
//! Each function below is called from exactly one place in `cli.rs`. To plug an analysis in,
//! replace its body; nothing else in this crate has to change. An analysis that cannot answer
//! says so. It must never return an invented verdict.

use crate::args::{Command, Depth, Options, Review};
use crate::exit::Exit;
use crate::focus::Focus;
use crate::report::{ObservationMode, Report, Settings, TargetKind};
use crate::source::SourceSet;
use crate::source::{self, Source};
use crate::target::Target;
use crate::{evidence as evidence_layer, inspect, lookup, verdicts};
use pudding_sema::{codes, core::Model, Analysis};
use pudding_util::profile;
use pudding_util::Json;
use pudding_verify::{self as verify, Observations, VerifyError};
use std::path::Path;
use std::time::Duration;

/// One analysis request. Source at `target.entry` exists and has no syntax error.
pub struct Request<'a> {
    pub command: Command,
    pub target: &'a Target,
    pub options: &'a Options,
}

impl Request<'_> {
    /// Evidence commands may run. Only `--trust-evidence` says so: a variable may have been set long
    /// ago, by somebody else or for another design.
    pub fn evidence_trusted(&self) -> bool {
        self.options.trust_evidence
    }
}

/// Why there is no result.
#[derive(Debug)]
pub enum Stop {
    /// Exit 2. Holds at least one error.
    InvalidSource(SourceSet),
    /// Exit 3: a missing file or tool, an unreadable observation file, an unknown ID.
    Environment(String),
}

/// Result of a command other than `check` and `evidence`.
#[derive(Debug)]
pub struct Answer {
    /// `Fail` for an absent requested witness.
    pub exit: Exit,
    pub text: String,
    /// Becomes `result` in the JSON output.
    pub result: Json,
}

/// Where long analyses report progress (standard error).
pub type Progress<'a> = &'a mut dyn FnMut(&str);

/// Load the entry file with its imports, then resolve and check it without solver or evidence.
/// `None` means this build has no static analysis, and callers must say so.
pub fn static_check(entry: &Path) -> Option<Result<SourceSet, String>> {
    let analysis = pudding_sema::analyze(entry, None);
    if analysis.is_unreadable() {
        let what = analysis.diagnostics.first().map(|d| d.message.clone()).unwrap_or_default();
        return Some(Err(format!("{}: {what}", entry.display())));
    }
    Some(Ok(sources(entry, &analysis)))
}

/// The files of an analysis under the names a user knows.
fn sources(entry: &Path, analysis: &Analysis) -> SourceSet {
    let here = std::fs::canonicalize(".").unwrap_or_default();
    let files = analysis.sources.iter().enumerate().map(|(i, s)| {
        let shown = if i == 0 { entry } else { s.path.strip_prefix(&here).unwrap_or(&s.path) };
        Source { path: shown.display().to_string(), text: s.text.clone() }
    });
    SourceSet { files: files.collect(), diagnostics: analysis.diagnostics.clone() }
}

/// The design a request is about.
pub(crate) struct Design {
    pub model: Model,
    pub set: SourceSet,
    /// The same files with their locations.
    pub sources: Vec<pudding_sema::Source>,
}

/// The whole entry file, or the model that `--model` names. A target never selects a design, and a
/// name that is no model is never taken for something else.
pub(crate) fn design(request: &Request) -> Result<Design, Stop> {
    let _phase = profile::span("load, resolve, check");
    let entry = &request.target.entry;
    let analysis = pudding_sema::analyze(entry, request.options.model.as_deref());
    if analysis.is_unreadable() {
        return Err(Stop::Environment(format!("{}: cannot be read", entry.display())));
    }
    if let Some(d) = analysis.errors().find(|d| d.code == codes::ROOT_NOT_FOUND) {
        return Err(Stop::Environment(format!("--model: {}", d.message)));
    }
    let set = sources(entry, &analysis);
    match analysis.model {
        Some(model) => Ok(Design { model, set, sources: analysis.sources }),
        None => Err(Stop::InvalidSource(set)),
    }
}

/// Look up a target. If it is only missing from the selected model, say so.
pub(crate) fn targeted<T>(request: &Request, asked: &str, found: Result<T, Stop>) -> Result<T, Stop> {
    let (Err(Stop::Environment(why)), Some(model)) = (&found, &request.options.model) else { return found };
    let whole = pudding_sema::analyze(&request.target.entry, None);
    if !why.contains("ambiguous") && whole.model.is_some_and(|m| lookup::declaration(&m, asked).is_ok()) {
        return Err(Stop::Environment(format!(
            "`{asked}` is not active in the design of `{model}`; include its model there, or leave out --model"
        )));
    }
    found
}

/// Digest of an observation file and its contents.
pub(crate) fn observations(m: &Model, path: &str) -> Result<(crate::report::SourceFile, Observations), Stop> {
    let file = source::read(Path::new(path)).map_err(Stop::Environment)?;
    let seen = Observations::parse(m, &file.text).map_err(|e| Stop::Environment(format!("{path}: {e}")))?;
    Ok((crate::report::SourceFile { path: path.into(), sha256: source::digest(&file.text) }, seen))
}

/// Options for the verifier. `--depth` is not among them: it is the depth of the review and
/// independent of any bound on histories.
pub(crate) fn verifier_options(m: &Model, o: &Options) -> Result<verify::Options, Stop> {
    let default = verify::Options::default();
    let without = o.without.iter().map(|id| lookup::support(m, id)).collect::<Result<_, _>>()?;
    Ok(verify::Options {
        scope: o.scope.unwrap_or(default.scope),
        steps: o.steps,
        timeout: o.timeout_ms.map_or(default.timeout, Duration::from_millis),
        seed: o.seed,
        without,
        no_assumptions: o.no_assumptions,
        open_inventories: o.open_inventories,
        jobs: o.jobs.map_or(default.jobs, |n| n as usize),
        ..default
    })
}

/// Set up the solver as the options say.
pub(crate) fn prepare(o: &Options) -> Result<(), String> {
    if let Some(dir) = &o.dump_smt {
        std::fs::create_dir_all(dir).map_err(|e| format!("{dir}: {e}"))?;
    }
    pudding_smt::configure(pudding_smt::Setup {
        program: o.z3.as_ref().map(Into::into),
        dump: o.dump_smt.as_ref().map(Into::into),
    });
    Ok(())
}

/// A remark about a solver that this version was not tested with.
pub(crate) fn untested(version: &str) -> Option<String> {
    (version != pudding_smt::TESTED).then(|| {
        format!("Z3 {version} was not tested with this version of pudding; it was tested with {}", pudding_smt::TESTED)
    })
}

pub(crate) fn failed(e: VerifyError) -> Stop {
    Stop::Environment(e.to_string())
}

/// What reports of either kind say about the run and its design.
fn describe(r: &mut Report, request: &Request, model: &Model, set: &SourceSet) {
    let o = request.options;
    let review = match o.review {
        Some(Review::Scoped) => "scoped",
        Some(Review::Graph) | None => "graph",
        Some(Review::Source) => "source",
    };
    r.settings = Some(Settings {
        trust_evidence: request.evidence_trusted(),
        reuse_receipts: o.reuse_receipts,
        review: review.into(),
        depth: o.depth.unwrap_or(Depth::All),
        evidence_timeout_ms: o.timeout_ms.unwrap_or(pudding_evidence::DEFAULT_TIMEOUT.as_millis() as u64),
        jobs: o.jobs,
        z3: request.command.is_solving().then(|| pudding_smt::Z3Config::default().program.display().to_string()),
    });
    r.source.root = (!model.root_name.is_empty()).then(|| model.root_name.clone());
    r.source.empty = Some(declares_nothing(model));
    r.source.files = set.digests();
    r.diagnostics = set.entries();
}

/// Imports and models that hold nothing do not make a design.
fn declares_nothing(m: &Model) -> bool {
    m.types.is_empty()
        && m.relations.is_empty()
        && m.givens.is_empty()
        && m.effects.is_empty()
        && m.methods.is_empty()
        && m.claims.is_empty()
}

/// Full `pudding check`. Evidence runs last, whatever the formal result, and does not change it.
pub fn check(request: &Request, _progress: Progress) -> Result<Report, Stop> {
    let Design { model, set, sources } = design(request)?;
    let options = request.options;
    let focus = request.target.id.as_deref().map(|id| targeted(request, id, Focus::resolve(&model, id))).transpose()?;
    let mut run = verifier_options(&model, options)?;
    run.claim = focus.as_ref().filter(|f| f.kind == TargetKind::Claim).map(|f| f.id.clone());
    let mut r = Report::new("check", &request.target.entry.display().to_string(), options);
    if let Some(path) = &options.world {
        let (file, seen) = observations(&model, path)?;
        (r.source.observations, run.world) = (Some(file), Some(seen));
        r.source.observation_mode = Some(ObservationMode::World);
    } else if let Some(path) = &options.start {
        let (file, seen) = observations(&model, path)?;
        (r.source.observations, run.start) = (Some(file), Some(seen));
        r.source.observation_mode = Some(ObservationMode::Start);
    }
    profile::add("actions", model.methods.len());
    profile::add("relations", model.relations.len());
    profile::add("types", model.types.len());
    profile::add("claims", model.claims.len());
    let mut outcome = {
        let _phase = profile::span("verify");
        verify::verify(&model, &run).map_err(failed)?
    };
    if let Some(f) = &focus {
        f.narrow(&model, &mut outcome);
    }
    let _phase = profile::span("report");

    describe(&mut r, request, &model, &set);
    r.source.without = run.without.clone();
    r.focus(focus.as_ref().map(|f| (f.id.as_str(), Some(f.kind))));
    verdicts::fill(&mut r, &model, &set, &outcome);
    let place = evidence_layer::Place { model: &model, sources: &sources, set: &set };
    let id = focus.as_ref().map(|f| f.id.as_str());
    let search = |without: &[String]| evidence_layer::prove_again(&model, &run, without);
    evidence_layer::fill(&mut r, &place, options, request.evidence_trusted(), id, Some(&search));
    r.solver = Some(crate::report::Solver {
        name: "z3".into(),
        version: pudding_smt::number(&outcome.solver.version).into(),
        seed: run.seed,
        scope: Some(run.scope),
        depth: options.depth,
        steps: run.steps,
        timeout_ms: Some(run.timeout.as_millis() as u64),
    });
    r.conclude();
    Ok(r)
}

/// `pudding witness`. Exits 1 when no witness is found, which proves nothing.
fn witness(request: &Request) -> Result<Answer, Stop> {
    let Design { model, .. } = design(request)?;
    let asked = request.target.id.as_deref().unwrap_or_default();
    let name = targeted(request, asked, lookup::predicate(&model, asked))?;
    let mut run = verifier_options(&model, request.options)?;
    if let Some(path) = &request.options.world {
        run.world = Some(observations(&model, path)?.1);
    } else if let Some(path) = &request.options.start {
        run.start = Some(observations(&model, path)?.1);
    }
    let search =
        if request.command == Command::WitnessReach { verify::witness_reach } else { verify::witness_snapshot };
    let found = search(&model, &run, &name).map_err(failed)?;
    let (text, result) = verdicts::witness(&model, &name, &found);
    Ok(Answer { exit: if found.found.is_some() { Exit::Pass } else { Exit::Fail }, text, result })
}

/// The evidence layer selects by any declaration, so an ID has to name one.
fn known(request: &Request, model: &Model) -> Result<Option<String>, Stop> {
    let one = |id: &String| targeted(request, id, lookup::declaration(model, id));
    request.target.id.as_ref().map(one).transpose()
}

/// `pudding evidence`: a report whose `checks` are all `not_run` apart from `link`.
pub fn evidence(request: &Request, _progress: Progress) -> Result<Report, Stop> {
    let Design { model, set, sources } = design(request)?;
    let id = known(request, &model)?;
    let mut r = Report::new("evidence", &request.target.entry.display().to_string(), request.options);
    r.checks.link.status = crate::report::Status::Passed;
    describe(&mut r, request, &model, &set);
    let place = evidence_layer::Place { model: &model, sources: &sources, set: &set };
    evidence_layer::fill(&mut r, &place, request.options, request.evidence_trusted(), id.as_deref(), None);
    let kind = id.as_ref().and_then(|id| Focus::resolve(&model, id).ok().filter(|f| f.id == *id)).map(|f| f.kind);
    r.focus(id.as_deref().map(|id| (id, kind)));
    r.conclude();
    Ok(r)
}

/// `pudding receipts`. An answer is a success, whatever state the receipts are in.
fn receipts(request: &Request) -> Result<Answer, Stop> {
    let Design { model, sources, .. } = design(request)?;
    let id = known(request, &model)?;
    let (text, result) = evidence_layer::receipts(&model, &sources, request.options, id.as_deref());
    Ok(Answer { exit: Exit::Pass, text, result })
}

/// Every other analysis command, by `request.command`.
pub fn answer(request: &Request, _progress: Progress) -> Result<Answer, Stop> {
    if matches!(request.command, Command::WitnessSnapshot | Command::WitnessReach) {
        return witness(request);
    }
    if request.command == Command::Receipts {
        return receipts(request);
    }
    match request.command {
        Command::Scope => inspect::scope(request),
        Command::Explain => inspect::explain(request),
        Command::WhyNot => inspect::why_not(request),
        Command::Ways => inspect::ways(request),
        Command::Receipts | Command::WitnessSnapshot | Command::WitnessReach => unreachable!("answered above"),
        Command::Check | Command::Evidence | Command::Report | Command::Fmt => {
            unreachable!("`{}` does not produce an answer", request.command.name())
        }
    }
}
