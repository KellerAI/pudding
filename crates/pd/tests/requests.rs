//! What is asked of a design and what the answer covers: `--model`, targets, IDs, warnings, snapshots,
//! exit codes, and evidence that proofs hand on.

use pudding_cli::golden::TempDir;
use pudding_cli::report::{EvidenceStatus, Report, Status, TargetKind, Verdict};
use pudding_util::Json;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn pd_in(dir: &Path, args: &[&str]) -> (i32, String, String) {
    output(Command::new(env!("CARGO_BIN_EXE_pudding")).args(args).current_dir(dir))
}

fn output(c: &mut Command) -> (i32, String, String) {
    let out = c.output().unwrap();
    let text = |b| String::from_utf8(b).unwrap();
    (out.status.code().unwrap(), text(out.stdout), text(out.stderr))
}

/// The project, and what the user's own runs leave outside it.
struct Project(TempDir, TempDir);

impl Project {
    fn new(files: &[(&str, &str)]) -> Project {
        let p = Project(TempDir::new("requests").unwrap(), TempDir::new("requests-state").unwrap());
        files.iter().for_each(|(name, text)| p.write(name, text));
        p
    }
    fn write(&self, name: &str, text: &str) {
        fs::write(self.0.path().join(name), text).unwrap();
    }
    fn pd(&self, args: &[&str]) -> (i32, String, String) {
        let mut c = Command::new(env!("CARGO_BIN_EXE_pudding"));
        output(c.args(args).current_dir(self.0.path()).env("XDG_STATE_HOME", self.1.path()))
    }
    fn report(&self, args: &[&str]) -> (i32, Report) {
        let (exit, out, err) = self.pd(&[args, &["--json"]].concat());
        let json = Json::parse(&out).unwrap_or_else(|e| panic!("{args:?}: {e}: {out}{err}"));
        (exit, Report::from_json(&json).unwrap_or_else(|e| panic!("{args:?}: {e}: {out}")))
    }
    /// The message of a request that is refused.
    fn refused(&self, args: &[&str]) -> String {
        let (exit, out, err) = self.pd(args);
        assert_eq!((exit, out.as_str()), (3, ""), "{args:?}: {err}");
        err
    }
}

fn claims(r: &Report) -> Vec<&str> {
    r.claims.iter().map(|c| c.id.as_str()).collect()
}

// ---- Designs and targets (issue 10) ----

/// `Server` stands beside the model that speaks of it.
const BESIDE: &str = "\
entity Server:
    attribute ~up(self) := opaque \"Up\"
    requires ~known := self.~up() or !self.~up()

model Production:
    entity Gate:
        attribute ~shut(self) := opaque \"Shut\"
        requires ~either := self.~shut() or !self.~shut()
    requires ~anyUp := some Server or !(some Server)
";

const INCLUDED: &str = "\
model Infrastructure:
    entity Server:
        attribute ~up(self) := opaque \"Up\"
        requires ~known := self.~up() or !self.~up()

model Production:
    includes Infrastructure
    entity Gate:
        attribute ~shut(self) := opaque \"Shut\"
        requires ~either := self.~shut() or !self.~shut()
    requires ~anyUp := some Infrastructure.Server or !(some Infrastructure.Server)
";

#[test]
fn a_target_never_selects_a_design() {
    let p = Project::new(&[("m.pudding", BESIDE)]);
    let (exit, r) = p.report(&["check", "m.pudding"]);
    assert_eq!((exit, r.claims.len(), r.source.root.clone(), r.acceptance.target.clone()), (0, 3, None, None));

    // The model as a target: its own obligations, in the design of the file.
    let (exit, r) = p.report(&["check", "m.pudding", "Production"]);
    let mut own = claims(&r);
    own.sort();
    assert_eq!((exit, own), (0, vec!["Production.Gate.either", "Production.anyUp"]));
    assert_eq!((r.source.root.clone(), r.source.claim.as_deref()), (None, Some("Production")));
    assert_eq!((r.source.target_kind, r.acceptance.target.as_deref()), (Some(TargetKind::Model), Some("Production")));
    let (_, text, _) = p.pd(&["check", "m.pudding", "Production"]);
    assert!(text.contains("ACCEPTED: Production alone, not the whole design"), "{text}");

    // The model as the design: what it does not include is inactive.
    let (exit, out, err) = p.pd(&["check", "m.pudding", "--model", "Production"]);
    assert!(exit == 2 && out.is_empty() && err.contains("E1008"), "{err}");
}

#[test]
fn targets_are_looked_up_in_the_selected_design() {
    let p = Project::new(&[("m.pudding", INCLUDED)]);
    let model = ["check", "m.pudding", "--model", "Production"];
    // Without a target everything that is included counts.
    let (exit, r) = p.report(&model);
    let mut all = claims(&r);
    all.sort();
    assert_eq!((exit, all), (0, vec!["Infrastructure.Server.known", "Production.Gate.either", "Production.anyUp"]));
    assert_eq!((r.source.root.as_deref(), r.acceptance.target), (Some("Production"), None));

    let (exit, r) = p.report(&[&model[..], &["Infrastructure.Server"]].concat());
    assert_eq!((exit, claims(&r)), (0, vec!["Infrastructure.Server.known"]));
    assert_eq!((r.source.root.as_deref(), r.source.target_kind), (Some("Production"), Some(TargetKind::Entity)));

    // An inactive target does not bring back the file, and says what is wrong.
    let why = p.refused(&["check", "m.pudding", "--model", "Infrastructure", "Production.Gate"]);
    assert!(why.contains("not active in the design of `Infrastructure`"), "{why}");
    assert!(p.refused(&["check", "m.pudding", "--model", "Production", "Nothing"]).contains("no model, entity"));
}

#[test]
fn only_models_can_be_selected() {
    let p = Project::new(&[("m.pudding", INCLUDED)]);
    for command in [&["check"][..], &["scope"], &["receipts"], &["evidence"]] {
        for bad in ["Nope", "Production.Gate", "Production.anyUp", "Server", ""] {
            let why = p.refused(&[command, &["m.pudding", "--model", bad]].concat());
            assert!(why.contains("--model"), "{command:?} {bad}: {why}");
        }
    }
    let (exit, out, _) = p.pd(&["scope", "m.pudding", "--model", "Infrastructure"]);
    assert!(exit == 0 && !out.contains("Production"), "{out}");
    // `scope` has no positional model any more.
    assert!(p.refused(&["scope", "m.pudding", "Production"]).contains("--model"));
    // `explain` and its kin look only at the selected design.
    assert_eq!(p.pd(&["explain", "m.pudding", "Gate.either", "--model", "Production"]).0, 0);
    assert!(p.refused(&["explain", "m.pudding", "Gate.either", "--model", "Infrastructure"]).contains("not active"));
    assert!(p.refused(&["explain", "m.pudding", "Production"]).contains("--model"));
}

/// `Lamp.dim` breaks the claim beside it.
const WRITER: &str = "\
entity Lamp:
    attribute ~lit(self) := opaque \"Lit\"
    ensures ~start := self.~lit() if (first or new(self))
    requires ~shining := self.~lit()

    action dim():
        changes only self.~lit()
        ensures !self.~lit()
        requires !self.~lit()

entity Shelf:
    attribute ~full(self) := opaque \"Full\"
    requires ~either := self.~full() or !self.~full()
";

#[test]
fn narrowing_keeps_the_rest_of_the_design() {
    let p = Project::new(&[("m.pudding", WRITER)]);
    let verdict = |r: &Report, id: &str| r.claims.iter().find(|c| c.id == id).and_then(|c| c.verdict);
    for target in [None, Some("Lamp.shining"), Some("Lamp")] {
        let args: Vec<&str> = ["check", "m.pudding"].into_iter().chain(target).collect();
        let (exit, r) = p.report(&args);
        assert_eq!((exit, verdict(&r, "Lamp.shining")), (1, Some(Verdict::Violated)), "{target:?}");
        let broken = r.claims.iter().find(|c| c.id == "Lamp.shining").unwrap();
        assert!(broken.counterexample.is_some(), "{target:?}");
    }
    // An action is asked about with everything that it requires, which another goal does not spoil.
    let (exit, r) = p.report(&["check", "m.pudding", "Lamp.dim"]);
    assert_eq!((exit, claims(&r)), (0, vec!["Lamp.dim#requires[1]"]), "{:?}", r.acceptance.reasons);
    assert_eq!(r.checks.feasibility.status, Status::Passed);
    let (exit, r) = p.report(&["check", "m.pudding", "Shelf"]);
    assert_eq!((exit, claims(&r)), (0, vec!["Shelf.either"]));
}

/// What a target needs is not left out, and neither is what makes the whole design worthless.
#[test]
fn a_target_does_not_hide_a_contradiction() {
    let extra = "\nensures ~yes := some Shelf\nensures ~no := !(some Shelf)\n";
    let p = Project::new(&[("m.pudding", &format!("{WRITER}{extra}"))]);
    for target in ["Lamp.shining", "Lamp", "Lamp.dim", "Shelf"] {
        let (exit, r) = p.report(&["check", "m.pudding", target]);
        assert_eq!((exit, r.checks.consistency.status), (1, Status::Failed), "{target}");
    }
}

#[test]
fn an_heir_owes_what_it_inherits() {
    let source = "\
abstract entity Store:
    attribute ~full(self) := opaque \"Full\"
    requires ~either := self.~full() or !self.~full()

entity Disk(Store):
    pass

entity Other:
    attribute ~on(self) := opaque \"On\"
    requires ~dark := !self.~on()
";
    let p = Project::new(&[("m.pudding", source)]);
    let (exit, r) = p.report(&["check", "m.pudding", "Disk"]);
    assert_eq!((exit, r.claims.len(), r.claims[0].id.starts_with("Store.either")), (0, 1, true), "{:?}", claims(&r));
}

/// The same entity in two designs with different policies.
#[test]
fn one_entity_in_two_designs() {
    let source = "\
model Lamps:
    final entity Lamp:
        attribute ~lit(self) := opaque \"Lit\"
        ensures ~start := self.~lit() if (first or new(self))
        guarded action dim():
            changes only self.~lit()
            ensures !self.~lit()
        closes action *
        requires ~shining := self.~lit()

model Robots:
    final entity Robot:
        pass

model Strict:
    includes Lamps
    includes Robots

model Loose:
    includes Lamps
    includes Robots
    permits Robots.Robot invokes Lamps.Lamp.dim
";
    let p = Project::new(&[("m.pudding", source)]);
    let of = |model: &str| {
        let (_, r) = p.report(&["check", "m.pudding", "Lamps.Lamp.shining", "--model", model]);
        r.claims.iter().find(|c| c.id == "Lamps.Lamp.shining").unwrap().verdict
    };
    assert_eq!(of("Strict"), Some(Verdict::Satisfied));
    assert_eq!(of("Loose"), Some(Verdict::Violated));
}

// ---- IDs (issue 22) ----

const SERVICES: &str = "\
model Operations:
    entity Billing:
        attribute ~open(self) := opaque \"Open\"
        requires ~summary := self.~open() or !self.~open()

model Preview:
    entity Draft:
        attribute ~open(self) := opaque \"Open\"
        requires ~summary := self.~open() or !self.~open()
";

#[test]
fn ids_do_not_depend_on_the_name_of_an_import() {
    let id = "services.Operations.Billing.summary";
    for alias in ["svc", "other"] {
        let main = format!("imports services as {alias}\n\nmodel Production:\n    includes {alias}.Operations\n");
        let p = Project::new(&[("services.pudding", SERVICES), ("m.pudding", &main)]);
        // `Preview` is not included, so its `summary` is no candidate.
        for asked in [id, "Operations.Billing.summary", "Billing.summary", "summary"] {
            for command in ["check", "explain"] {
                let (exit, out, err) = p.pd(&[command, "m.pudding", "--model", "Production", asked]);
                assert!(exit == 0 && out.contains(id), "{command} {asked}: {out}{err}");
            }
        }
        for bad in [&format!("{alias}.Operations.Billing.summary"), "illing.summary", "Draft.summary"] {
            p.refused(&["check", "m.pudding", "--model", "Production", bad]);
        }
    }
}

#[test]
fn an_end_of_an_id_must_be_unique_and_a_whole_id_wins() {
    let both = format!("{SERVICES}\nrequires summary := true\n");
    let p = Project::new(&[("m.pudding", SERVICES), ("both.pudding", &both)]);
    for command in [&["check"][..], &["explain"], &["why-not"], &["receipts"], &["evidence"], &["witness", "snapshot"]]
    {
        let args = match command {
            ["witness", _] => [command, &["summary", "m.pudding"]].concat(),
            _ => [command, &["m.pudding", "summary"]].concat(),
        };
        let why = p.refused(&args);
        assert!(
            why.contains("Operations.Billing.summary") && why.contains("Preview.Draft.summary"),
            "{command:?}: {why}"
        );
    }
    let (_, r) = p.report(&["check", "both.pudding", "summary"]);
    assert_eq!(claims(&r), ["summary"]);
    // `--without` and `--candidates` look up what they name in the same way.
    let p = Project::new(&[("m.pudding", &format!("model Home:\n{}", indented(WRITER)))]);
    let (_, r) = p.report(&["check", "m.pudding", "--without", "Lamp.start"]);
    assert_eq!(r.source.without, ["Home.Lamp.start"]);
}

fn indented(source: &str) -> String {
    source.lines().map(|l| if l.is_empty() { "\n".into() } else { format!("    {l}\n") }).collect()
}

// ---- Warnings (issue 13) ----

/// Causes W2001 and W2002 and nothing else.
const WARNED: &str = "\
entity Job:
    attribute ~done(self) := opaque \"Done\"
    requires ~either := self.~done() or !self.~done()
        :: assumption \"obvious\"
    action finish():
        ensures !new(self)
";

#[test]
fn warnings_prevent_acceptance_only_if_asked() {
    let p = Project::new(&[("m.pudding", WARNED), ("bad.pudding", "entity Job:\n    assumes true\n")]);
    let (exit, plain) = p.report(&["check", "m.pudding"]);
    let codes: Vec<&str> = plain.diagnostics.iter().map(|d| d.code.as_str()).collect();
    assert_eq!((exit, plain.acceptance.accepted, codes.clone()), (0, Some(true), vec!["W2002", "W2001"]));

    let run = |selected: &[&str]| {
        let flags = selected.iter().flat_map(|s| ["--fail-on-warning", s]);
        p.report(&["check", "m.pudding"].into_iter().chain(flags).collect::<Vec<_>>())
    };
    for (selected, reasons) in [
        (&["W2001"][..], 1),
        (&["never-new"], 1),
        (&["assumption-target"], 1),
        (&["W2001", "never-new"], 1),
        (&["W2001", "W2002"], 2),
        (&["all"], 2),
        (&["partial-grant"], 0),
    ] {
        let (exit, r) = run(selected);
        assert_eq!((exit, r.acceptance.reasons.len()), (i32::from(reasons > 0), reasons), "{selected:?}");
        assert_eq!(r.acceptance.accepted, Some(reasons == 0));
        // Codes, severities and verdicts stay.
        assert_eq!((&r.diagnostics, &r.claims), (&plain.diagnostics, &plain.claims));
    }
    let why = p.refused(&["check", "m.pudding", "--fail-on-warning", "never"]);
    assert!(why.contains("never-new"), "{why}");
    // Wrong usage comes before invalid source, and that before the warning.
    assert_eq!(p.pd(&["check", "bad.pudding", "--fail-on-warning", "never"]).0, 3);
    assert_eq!(p.pd(&["check", "bad.pudding", "--fail-on-warning", "all"]).0, 2);
}

// ---- Snapshots (D85) ----

#[test]
fn a_snapshot_names_what_it_cannot_judge() {
    let dir = repo().join("tests/decisions/Q9-observations");
    let world = ["check", "start-guards.pudding", "--world", "one-job.json"];
    let (exit, text, _) = pd_in(&dir, &world);
    assert_eq!(exit, 0);
    assert!(
        text.contains("0 applicable, 1 inapplicable") && text.contains("seeded requires an initial world"),
        "{text}"
    );
    assert!(!text.contains("states nothing to prove"), "{text}");
    let json = Json::parse(&pd_in(&dir, &[&world[..], &["--json"]].concat()).1).unwrap();
    let r = Report::from_json(&json).unwrap();
    assert_eq!((r.checks.goals, r.checks.goals_inapplicable), (0, Some(1)));
    let missing = &r.checks.missing_context.unwrap()[0];
    assert_eq!((missing.id.as_str(), missing.requires.as_str()), ("seeded", "an initial world"));
    // With the same file as a start the goal is judged.
    let (exit, text, _) = pd_in(&dir, &["check", "start-guards.pudding", "--start", "one-job.json"]);
    assert!(exit == 0 && text.contains("Satisfied    seeded") && !text.contains("inapplicable"), "{text}");
    // A goal that applies and lacks data is not skipped.
    let (exit, text, _) = pd_in(&dir, &["check", "jobs.pudding", "--world", "one-owner-partial.json"]);
    assert!(exit == 1 && text.contains("Unsupported  Job.oneOwner"), "{text}");
}

#[test]
fn inapplicable_goals_do_not_excuse_others() {
    let source = "\
entity Job:
    attribute ~done(self) := opaque \"Done\"
    requires ~kept := self.~done() if old(self.~done())
    requires ~finished := self.~done()

requires ~seeded := some Job if first
";
    let seen = |done: &str| {
        format!(
            r#"{{"entities": {{"Job": {{"instances": ["j"], "coverage": "complete"}}}},
                "relations": {{"Job.done": {{"true": [{done}], "false": [], "coverage": "complete"}}}}}}"#
        )
    };
    let p = Project::new(&[("m.pudding", source), ("yes.json", &seen("[\"j\"]")), ("no.json", &seen(""))]);
    let (exit, r) = p.report(&["check", "m.pudding", "--world", "yes.json"]);
    assert_eq!((exit, r.checks.goals, r.checks.goals_inapplicable), (0, 1, Some(2)), "{:?}", r.acceptance.reasons);
    let missing: Vec<(String, String)> =
        r.checks.missing_context.unwrap().into_iter().map(|m| (m.id, m.requires)).collect();
    let expected = [("seeded", "an initial world"), ("Job.kept", "two consecutive worlds")];
    assert_eq!(missing, expected.map(|(id, what)| (id.to_string(), what.to_string())));
    let (exit, r) = p.report(&["check", "m.pudding", "--world", "no.json"]);
    assert_eq!((exit, r.claims[0].verdict), (1, Some(Verdict::Violated)));
}

/// D87. The verdicts are pinned by `tests/decisions/D87-observed-conflict`.
#[test]
fn a_goal_says_that_it_rests_on_a_guarantee_and_not_on_data() {
    let dir = repo().join("tests/decisions/D87-observed-conflict");
    let run = |file: &str| {
        let out = pd_in(&dir, &["check", "lamps.pudding", "--world", file, "--json"]).1;
        Report::from_json(&Json::parse(&out).unwrap()).unwrap()
    };
    let supports = |r: &Report, id: &str| r.claims.iter().find(|c| c.id == id).unwrap().supports.clone();
    assert_eq!(supports(&run("omitted.json"), "Lamp.shining"), ["Lamp.on"]);
    let broken = run("unlit.json");
    assert_eq!(broken.checks.consistency.status, Status::Failed);
    assert!(broken.checks.consistency.detail.unwrap().contains("Lamp.on"));
    assert_eq!(broken.source.observations.unwrap().path, "unlit.json");
}

// ---- Exit codes (D92) ----

const LAMP: &str = "\
entity Lamp:
    attribute ~lit(self) := opaque \"Lit\"
    requires ~shining := self.~lit()
    requires ~either := self.~lit() or !self.~lit()
";

#[test]
fn an_explanation_succeeds_whatever_the_verdict() {
    let p = Project::new(&[("m.pudding", LAMP)]);
    let exits = |id: &str| {
        let run = |args: &[&str]| p.pd(args).0;
        [
            run(&["check", "m.pudding", id]),
            run(&["explain", "m.pudding", id]),
            run(&["why-not", "m.pudding", id]),
            run(&["ways", "m.pudding", id, "--supports"]),
        ]
    };
    assert_eq!(exits("Lamp.shining"), [1, 0, 0, 1]);
    // Nothing beyond the declarations is needed, and that is a proof.
    assert_eq!(exits("Lamp.either"), [0, 0, 0, 0]);
    assert_eq!(exits("Lamp.nothing"), [3, 3, 3, 3]);
}

#[test]
fn a_refuted_claim_is_told_from_an_undecided_one() {
    let p = Project::new(&[("m.pudding", LAMP)]);
    let status = |args: &[&str]| {
        let (exit, out, err) = p.pd(&[&["ways", "m.pudding", "--supports", "--json"], args].concat());
        let json = Json::parse(&out).unwrap_or_else(|e| panic!("{e}: {err}"));
        (exit, json.get("result").unwrap().get("status").unwrap().as_str().unwrap().to_string())
    };
    assert_eq!(status(&["Lamp.shining"]), (1, "refuted".into()));
    assert_eq!(status(&["Lamp.either"]), (0, "proved".into()));
    // `a` never holds, but only because `b` never does, which the claim does not say.
    p.write(
        "m.pudding",
        "\
entity Pair:
    attribute ~a(self) := opaque \"a\"
    attribute ~b(self) := opaque \"b\"

    ensures ~start := (!self.~a() and !self.~b()) if (first or new(self))
    requires ~calm := !self.~a()

    action shift():
        rejects if !self.~b()
        changes only self.~a()

    closes action *
",
    );
    assert_eq!(status(&["Pair.calm"]), (1, "incomplete".into()));
}

#[test]
fn a_preview_says_so_whatever_it_finds() {
    let p = Project::new(&[("m.pudding", LAMP)]);
    for (target, exit) in [("Lamp.shining", 1), ("Lamp.either", 0)] {
        let (got, r) = p.report(&["check", "m.pudding", target, "--offline"]);
        assert_eq!((got, r.acceptance.mode.offline, r.acceptance.accepted), (exit, true, Some(false)), "{target}");
        let (_, text, _) = p.pd(&["check", "m.pudding", target, "--offline"]);
        assert!(text.contains(pudding_cli::render::PREVIEW_BANNER), "{text}");
    }
    let cited = LAMP.replace(
        "    requires ~shining := self.~lit()\n",
        "    ensures ~on := self.~lit()\n        :: evidence citation(\"absent.py\", 1, \"lit\")\n",
    );
    p.write("cited.pudding", &cited);
    assert_eq!(p.pd(&["check", "cited.pudding", "--offline"]).0, 0);
    let (exit, r) = p.report(&["check", "cited.pudding"]);
    assert_eq!((exit, r.evidence.items[0].status), (1, EvidenceStatus::Unavailable));
}

// ---- What is no acceptance (PD-04) ----

#[test]
fn an_empty_design_is_not_accepted() {
    let rejected = |p: &Project, args: &[&str]| {
        let (exit, r) = p.report(args);
        assert_eq!((exit, r.acceptance.accepted), (1, Some(false)), "{args:?}");
        assert_eq!(r.acceptance.reasons, ["the design is empty"], "{args:?}");
        let (_, text, _) = p.pd(args);
        assert!(text.contains("\nNOT ACCEPTED\n"), "{text}");
    };
    for source in ["", "\n# nothing yet\n", "model Later:\n    pass\n"] {
        rejected(&Project::new(&[("m.pudding", source)]), &["check", "m.pudding"]);
    }
    // What the file declares outside the selected model does not count.
    let p = Project::new(&[("m.pudding", &format!("{BESIDE}\nmodel Later:\n    pass\n"))]);
    assert_eq!(p.pd(&["check", "m.pudding"]).0, 0);
    rejected(&p, &["check", "m.pudding", "--model", "Later"]);
}

#[test]
fn a_report_tells_a_snapshot_from_a_start() {
    let dir = repo().join("tests/decisions/Q9-observations");
    let mode = |more: &[&str]| {
        let args = [&["check", "start-guards.pudding"], more].concat();
        let json = Json::parse(&pd_in(&dir, &[&args[..], &["--json"]].concat()).1).unwrap();
        let source = json.get("source").unwrap();
        (source.get("observation_mode").cloned(), pd_in(&dir, &args).1)
    };
    for (flag, name) in [("--world", "world"), ("--start", "start")] {
        let (saved, text) = mode(&[flag, "one-job.json"]);
        assert_eq!(saved, Some(name.into()));
        assert!(text.contains(&format!("observations ({flag}): one-job.json")), "{text}");
    }
    assert_eq!(mode(&[]).0, Some(Json::Null));
}

// ---- Saved reports (PD-08) ----

fn saved(p: &Project) -> Json {
    Json::parse(&fs::read_to_string(p.0.path().join("run.json")).unwrap()).unwrap()
}

#[test]
fn a_saved_report_has_the_settings_of_its_run() {
    let p = Project::new(&[("m.pudding", BESIDE)]);
    let settings = |args: &[&str], trust: Option<&str>| {
        let mut c = Command::new(env!("CARGO_BIN_EXE_pudding"));
        c.args(args).args(["--output", "run.json"]).current_dir(p.0.path()).env_remove("PUDDING_TRUST");
        c.env("XDG_STATE_HOME", p.1.path());
        trust.map(|t| c.env("PUDDING_TRUST", t));
        c.output().unwrap();
        let shown = Json::parse(&p.pd(&["report", "run.json", "--json"]).1).unwrap();
        assert_eq!(shown, saved(&p), "showing a report changes nothing in it");
        (saved(&p).get("settings").cloned().expect("no settings"), p.pd(&["report", "run.json"]).1)
    };
    let has = |settings: &Json, expected: &[(&str, Json)]| {
        for (key, value) in expected {
            assert_eq!(settings.get(key), Some(value), "{key}");
        }
    };

    let (plain, text) = settings(&["check", "m.pudding"], None);
    let (no, yes) = (Json::from(false), Json::from(true));
    has(&plain, &[("trust_evidence", no.clone()), ("reuse_receipts", no.clone()), ("review", "graph".into())]);
    has(&plain, &[("depth", "all".into()), ("evidence_timeout_ms", 60_000.into()), ("jobs", Json::Null)]);
    assert!(plain.get("z3").and_then(Json::as_str).is_some_and(|z| !z.is_empty()), "{plain}");
    assert!(text.contains("evidence commands not trusted, receipts not reused, review graph, depth all"), "{text}");
    // The working directory stays out of the document.
    let document = saved(&p).to_pretty();
    assert!(!document.contains(p.0.path().to_str().unwrap()), "{document}");

    let flags = ["--trust-evidence", "--reuse-receipts", "--review", "source", "--depth", "2", "--timeout", "9000"];
    let (other, text) = settings(&[&["check", "m.pudding", "--jobs", "2"], &flags[..]].concat(), None);
    has(&other, &[("trust_evidence", yes.clone()), ("reuse_receipts", yes), ("review", "source".into())]);
    has(&other, &[("depth", 2.into()), ("evidence_timeout_ms", 9000.into()), ("jobs", 2.into())]);
    assert!(text.contains("evidence commands trusted, receipts reused, review source, depth 2"), "{text}");

    // The variable grants no trust (PD-09), and `pudding evidence` runs no solver.
    let (evidence, text) = settings(&["evidence", "m.pudding"], Some("1"));
    has(&evidence, &[("trust_evidence", no), ("z3", Json::Null)]);
    assert!(text.contains("evidence commands not trusted"), "{text}");
}

#[test]
fn a_saved_report_says_which_files_changed() {
    let main = "imports services as svc\n\nmodel Production:\n    includes svc.Operations\n";
    let p = Project::new(&[("services.pudding", SERVICES), ("m.pudding", main)]);
    let run = p.0.path().join("run.json");
    let read = || {
        let (exit, text, err) = p.pd(&["report", "run.json"]);
        assert_eq!(exit, 0, "{err}");
        (text, Json::parse(&p.pd(&["report", "run.json", "--json"]).1).unwrap())
    };
    let fresh = || {
        let (text, json) = read();
        assert!(text.contains("\nACCEPTED\n") && !text.contains("STALE"), "{text}");
        assert_eq!(json.get("stale_files"), Some(&Json::Null));
    };
    let stale = |file: &str| {
        let (text, json) = read();
        assert!(text.contains("\nSTALE: ") && text.contains(&format!("- {file} changed")), "{text}");
        assert!(!text.contains("ACCEPTED"), "{text}");
        assert_eq!(json.get("stale_files"), Some(&Json::arr([file])));
        // What the run found stays in the document.
        assert_eq!(json.get("acceptance"), saved(&p).get("acceptance"));
    };

    assert_eq!(p.pd(&["check", "m.pudding", "--model", "Production", "--output", "run.json"]).0, 0);
    fresh();
    p.write("services.pudding", &format!("{SERVICES}\n# changed\n"));
    stale("services.pudding");
    p.write("services.pudding", SERVICES);
    fresh();
    // The report does not say where it ran. Elsewhere its files are not found, which is no acceptance.
    let elsewhere = TempDir::new("reader").unwrap();
    let (exit, text, _) = pd_in(elsewhere.path(), &["report", run.to_str().unwrap()]);
    assert!(exit == 0 && text.contains("\nSTALE: ") && !text.contains("ACCEPTED"), "{text}");
    fs::remove_file(p.0.path().join("m.pudding")).unwrap();
    stale("m.pudding");

    // Observations count like sources.
    let inputs = repo().join("tests/decisions/Q9-observations");
    for name in ["start-guards.pudding", "one-job.json"] {
        p.write(name, &fs::read_to_string(inputs.join(name)).unwrap());
    }
    assert_eq!(p.pd(&["check", "start-guards.pudding", "--world", "one-job.json", "--output", "run.json"]).0, 0);
    fresh();
    p.write("one-job.json", "{}");
    stale("one-job.json");

    // A document can name anything. Only regular files are read, so that this ends.
    #[cfg(unix)]
    {
        let text = fs::read_to_string(&run).unwrap().replace("\"one-job.json\"", "\"/dev/zero\"");
        fs::write(&run, text).unwrap();
        stale("/dev/zero");
    }
}

// ---- Evidence that proofs hand on (D91) and receipts (D88) ----

#[cfg(unix)]
mod evidence {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    impl Project {
        /// A checker beside the source.
        fn checker(&self, name: &str, body: &str) {
            self.write(name, &format!("#!/bin/sh\n{body}\n"));
            fs::set_permissions(self.0.path().join(name), fs::Permissions::from_mode(0o755)).unwrap();
        }
    }

    const STRICT: &[&str] = &["check", "m.pudding", "--trust-evidence", "--require-evidence"];

    #[test]
    fn a_proof_from_nothing_needs_no_evidence() {
        let source = LAMP.replace("    requires ~shining := self.~lit()\n", "");
        let p = Project::new(&[("m.pudding", &source)]);
        let (exit, text, _) = p.pd(STRICT);
        assert!(exit == 0 && text.contains("Lamp.either: proved without external premises"), "{text}");
        assert!(!text.contains("receipt"), "nothing should look missing: {text}");
        // Without a proof there is no telling.
        let (exit, r) = p.report(&["evidence", "m.pudding", "--trust-evidence", "--require-evidence"]);
        assert_eq!((exit, r.evidence.gaps.len()), (1, 1));
    }

    /// Two guarantees either of which proves the goal; only the second has evidence.
    #[test]
    fn a_covered_alternative_is_found() {
        let source = "\
entity Package:
    attribute ~inspected(self) := opaque \"Inspected\"
    attribute ~sealed(self) := opaque \"Sealed\"

    ensures ~thorough := self.~inspected() and self.~sealed()
    ensures ~basic := self.~inspected()
        :: evidence shell(\"./probe\")
    requires ~compliant := self.~inspected()
";
        let p = Project::new(&[("m.pudding", source)]);
        p.checker("probe", "exit 0");
        let (exit, text, _) = p.pd(&[STRICT, &["Package.compliant"]].concat());
        assert!(exit == 0 && text.contains("Package.compliant via Package.basic"), "{text}");
        // Another proof does not excuse the guarantee when it is asked about itself.
        let (exit, r) = p.report(STRICT);
        let gaps: Vec<&str> = r.evidence.gaps.iter().map(|g| g.id.as_str()).collect();
        assert_eq!((exit, gaps), (1, vec!["Package.thorough"]));
        // The formal result does not depend on where the evidence is.
        let (_, plain) = p.report(&["check", "m.pudding"]);
        assert_eq!(r.claims, plain.claims);
    }

    #[test]
    fn reuse_is_asked_for_and_reported() {
        let source = "\
entity Lamp:
    attribute ~lit(self) := opaque \"Lit\"
    ensures ~on := self.~lit()
        :: evidence shell(\"./probe\")
";
        let p = Project::new(&[("m.pudding", source)]);
        let runs = || fs::read_to_string(p.0.path().join("runs")).unwrap().lines().count();
        p.checker(
            "probe",
            "echo run >> runs\necho '{\"version\":2,\"status\":\"pass\",\"inputs\":[],\"inputs_complete\":true}' > \"$PUDDING_RESULT\"",
        );
        let trusted = ["check", "m.pudding", "--trust-evidence"];
        let reuse = [&trusted[..], &["--reuse-receipts"]].concat();
        for _ in 0..2 {
            assert_eq!(p.pd(&trusted).0, 0);
        }
        assert_eq!(runs(), 2, "fresh by default");
        let (exit, r) = p.report(&reuse);
        let item = &r.evidence.items[0];
        assert_eq!((exit, runs(), item.status), (0, 2, EvidenceStatus::Passed));
        assert!(item.reused.as_ref().is_some_and(|t| t.ends_with('Z')), "{item:?}");
        assert_eq!(item.coverage.as_deref(), Some("sampled"));
        let (_, text, _) = p.pd(&reuse);
        assert!(text.contains("not run again: receipt of "), "{text}");
        // Trust is asked for as for a run.
        let (exit, r) = p.report(&["check", "m.pudding", "--reuse-receipts"]);
        assert_eq!((exit, r.evidence.items[0].status), (1, EvidenceStatus::Blocked));
        assert!(p.refused(&["check", "m.pudding", "--reuse-receipts", "--offline"]).contains("--offline"));
    }
}
