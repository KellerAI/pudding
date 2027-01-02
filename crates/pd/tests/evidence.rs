//! Evidence through the built `pudding`: acceptance, exit codes, receipts and the golden harness.
#![cfg(unix)]

use pudding_cli::golden::{load, Harness, Level, Outcome, TempDir};
use pudding_cli::report::{EvidenceStatus, Phase, ReceiptStatus, Report};
use pudding_util::{sha256, Json};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;

const PROGRAMS: &[&str] =
    &["verify-index", "check-result", "check-method", "list-api", "check-entity", "verify-writers"];

/// The body of a program that passes and says that it looked at everything.
const EXHAUSTIVE: &str = r#"echo '{"version":2,"status":"pass","coverage":"exhaustive"}' > "$PUDDING_RESULT""#;

/// Accepted by the verifier. `Q.derived` follows from `Q.base`.
const PLAIN: &str = r#"entity Q:
    attribute ~a(self) := opaque "A"
    ensures ~base := self.~a()
        :: evidence shell("probe", "a b", "$HOME")
    requires ~derived := self.~a()
"#;

struct Project(TempDir);

impl Project {
    fn new(files: &[(&str, &str)]) -> Project {
        let p = Project(TempDir::new("evidence").unwrap());
        for d in ["src", "bin"] {
            fs::create_dir(p.0.path().join(d)).unwrap();
        }
        files.iter().for_each(|(name, text)| p.write(name, text));
        p
    }
    fn example(name: &str) -> Project {
        let read = |n: &str| fs::read_to_string(repo().join("examples").join(n)).unwrap();
        Project::new(&[("m.pudding", &read(name)), ("catalog.py", &read("catalog.py"))])
    }
    fn src(&self) -> PathBuf {
        self.0.path().join("src")
    }
    /// What the user's own runs leave outside the project.
    fn state(&self) -> PathBuf {
        self.0.path().join("state")
    }
    fn write(&self, name: &str, text: &str) {
        fs::write(self.src().join(name), text).unwrap();
    }
    fn double(&self, name: &str, body: &str) {
        let path = self.0.path().join("bin").join(name);
        fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    }
    fn doubles(self, body: &str) -> Project {
        PROGRAMS.iter().for_each(|n| self.double(n, body));
        self
    }
    fn pd(&self, args: &[&str]) -> (i32, String, String) {
        self.run(args, None)
    }
    fn run(&self, args: &[&str], trust: Option<&str>) -> (i32, String, String) {
        let mut c = Command::new(env!("CARGO_BIN_EXE_pudding"));
        let path = format!("{}:{}", self.0.path().join("bin").display(), std::env::var("PATH").unwrap());
        c.args(args).current_dir(self.src()).env("PATH", path).env_remove("PUDDING_TRUST");
        c.env("XDG_STATE_HOME", self.state());
        trust.map(|t| c.env("PUDDING_TRUST", t));
        let out = c.output().unwrap();
        let text = |b| String::from_utf8(b).unwrap();
        (out.status.code().unwrap(), text(out.stdout), text(out.stderr))
    }
    fn report(&self, args: &[&str]) -> (i32, Report) {
        let (exit, out, err) = self.pd(&[args, &["--json"]].concat());
        let json = Json::parse(&out).unwrap_or_else(|e| panic!("{e}: {out}{err}"));
        (exit, Report::from_json(&json).unwrap_or_else(|e| panic!("{e}: {out}")))
    }
}

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn statuses(r: &Report) -> Vec<EvidenceStatus> {
    r.evidence.items.iter().map(|i| i.status).collect()
}

/// Reasons that evidence gives. Those of the formal result name a check or a verdict.
fn evidence_reasons(r: &Report) -> Vec<&String> {
    r.acceptance.reasons.iter().filter(|x| x.contains("evidence")).collect()
}

/// Accepted, with nothing left to say.
fn accepted(exit: i32, r: &Report) {
    assert_eq!((exit, r.acceptance.accepted), (0, Some(true)), "{:?}", r.acceptance.reasons);
}

fn formal(r: &Report) -> impl PartialEq + std::fmt::Debug {
    (r.checks.clone(), r.claims.clone(), r.assumptions.clone(), r.inventories.clone())
}

#[test]
fn examples_with_and_without_doubles() {
    for (name, count) in [("evidence.pudding", 6), ("queue-inventory.pudding", 1)] {
        let p = Project::example(name).doubles(EXHAUSTIVE);
        let (exit, with) = p.report(&["check", "m.pudding", "--trust-evidence"]);
        assert_eq!(statuses(&with), vec![EvidenceStatus::Passed; count], "{name}");
        accepted(exit, &with);
        let (exit, alone) = p.report(&["evidence", "m.pudding", "--trust-evidence"]);
        assert_eq!((exit, alone.acceptance.accepted), (0, None), "{name}: {:?}", alone.acceptance.reasons);

        let (exit, without) = Project::example(name).report(&["check", "m.pudding", "--trust-evidence"]);
        let missing = statuses(&without).iter().filter(|s| **s == EvidenceStatus::Unavailable).count();
        // The citation needs no program.
        assert_eq!((exit, missing), (1, if count == 6 { 5 } else { 1 }), "{name}");
        assert_eq!(evidence_reasons(&without).len(), missing);
        assert_eq!(formal(&without), formal(&with), "{name}: evidence changed the formal result");
    }
}

#[test]
fn a_bad_check_alone_prevents_acceptance() {
    let p = Project::new(&[("m.pudding", PLAIN)]);
    let trusted = ["check", "m.pudding", "--trust-evidence"];
    p.double("probe", "printf '%s\\n' \"$@\" > args");
    let (exit, good) = p.report(&trusted);
    assert_eq!((exit, good.acceptance.accepted), (0, Some(true)), "{:?}", good.acceptance.reasons);
    assert_eq!(fs::read_to_string(p.src().join("args")).unwrap(), "a b\n$HOME\n");

    let cases = [
        ("exit 3", &trusted[..], EvidenceStatus::Failed),
        ("echo x > \"$PUDDING_RESULT\"", &trusted, EvidenceStatus::Inconclusive),
        ("sleep 60", &["check", "m.pudding", "--trust-evidence", "--timeout", "1500"], EvidenceStatus::Inconclusive),
        ("exit 0", &trusted[..2], EvidenceStatus::Blocked),
    ];
    for (body, args, wanted) in cases {
        p.double("probe", body);
        let (exit, r) = p.report(args);
        assert_eq!((exit, statuses(&r)), (1, vec![wanted]), "{body}");
        assert_eq!(r.acceptance.reasons, [format!("evidence for Q.base is {}", wanted.name())]);
        assert_eq!(formal(&r), formal(&good));
    }
    // Both blocks appear, each with its own result.
    let (_, text, _) = p.pd(&["check", "m.pudding"]);
    let at = |s: &str| text.find(s).unwrap_or_else(|| panic!("no {s} in\n{text}"));
    assert!(at("FORMAL RESULT") < at("Satisfied    Q.derived") && at("Q.derived") < at("EVIDENCE RESULT"));
    assert!(at("EVIDENCE RESULT") < at("blocked") && at("--trust-evidence") < at("NOT ACCEPTED"));
}

/// Neither the project nor the environment speaks for the user (PD-09).
#[test]
fn trust_takes_the_flag() {
    let p = Project::new(&[("m.pudding", PLAIN)]);
    p.double("probe", "touch ran");
    p.write("pd.toml", "trust-evidence = true\n");
    for value in [None, Some("0"), Some(""), Some("1")] {
        for command in ["check", "evidence"] {
            assert_eq!(p.run(&[command, "m.pudding"], value).0, 1, "{command} {value:?}");
            assert!(!p.src().join("ran").exists(), "{command} {value:?}");
        }
    }
    assert_eq!(p.pd(&["evidence", "m.pudding", "--trust-evidence"]).0, 0);
    assert!(p.src().join("ran").exists());
}

/// Counts its runs, passes, and says that nothing else matters.
const COMPLETE: &str = r#"echo run >> runs
echo '{"version":2,"status":"pass","inputs":[],"inputs_complete":true}' > "$PUDDING_RESULT""#;

const REUSE: [&str; 4] = ["check", "m.pudding", "--trust-evidence", "--reuse-receipts"];

fn runs(p: &Project) -> usize {
    fs::read_to_string(p.src().join("runs")).unwrap().lines().count()
}

/// Whoever can edit the project can edit a receipt and give it a digest that fits (PD-18).
#[test]
fn a_forged_receipt_does_not_replace_a_run() {
    let p = Project::new(&[("m.pudding", PLAIN)]);
    p.double("probe", COMPLETE);
    assert_eq!((p.pd(&REUSE).0, runs(&p)), (0, 1));
    assert_eq!((p.pd(&REUSE).0, runs(&p)), (0, 1), "the user's own run is good enough");

    // The checker is now one that objects, and the receipt names it.
    p.double("probe", "echo run >> runs\nexit 1");
    let program = sha256::hex(sha256::sha256(fs::read(p.0.path().join("bin/probe")).unwrap()));
    let file = fs::read_dir(p.src().join(".pudding-receipts")).unwrap().next().unwrap().unwrap().path();
    let json = Json::parse(&fs::read_to_string(&file).unwrap()).unwrap();
    let members = json.as_object().unwrap().iter().filter(|(k, _)| k != "digest").cloned().collect();
    let mut json = Json::Object(members);
    json.set("program_sha256", program);
    json.set("digest", sha256::hex(sha256::sha256(json.to_compact())));
    fs::write(&file, json.to_pretty()).unwrap();

    let (exit, r) = p.report(&REUSE);
    assert_eq!((exit, statuses(&r), runs(&p)), (1, vec![EvidenceStatus::Failed], 2));
    assert!(r.acceptance.accepted == Some(false) && r.evidence.items[0].reused.is_none());
}

/// A receipt that comes with a project tells of a run that somebody else made, or did not make.
#[test]
fn a_receipt_from_elsewhere_does_not_replace_a_run() {
    let p = Project::new(&[("m.pudding", PLAIN)]);
    p.double("probe", COMPLETE);
    assert_eq!((p.pd(&REUSE).0, runs(&p)), (0, 1));
    let _ = fs::remove_dir_all(p.state());
    let (exit, r) = p.report(&REUSE);
    assert_eq!((exit, statuses(&r), runs(&p)), (0, vec![EvidenceStatus::Passed], 2));
    assert!(r.evidence.items[0].detail.as_ref().is_some_and(|d| d.contains("no receipt could be reused")));
    assert_eq!((p.pd(&REUSE).0, runs(&p)), (0, 2), "now there is a run of one's own");
}

#[test]
fn offline_is_a_preview() {
    let p = Project::new(&[("m.pudding", PLAIN)]);
    p.double("probe", "touch ran");
    for command in ["check", "evidence"] {
        // Trust in the environment does not matter.
        let (exit, out, _) = p.run(&[command, "m.pudding", "--offline", "--json"], Some("1"));
        let r = Report::from_json(&Json::parse(&out).unwrap()).unwrap();
        assert_eq!((exit, r.acceptance.accepted), (0, (command == "check").then_some(false)), "{command}");
        assert_eq!(statuses(&r), [EvidenceStatus::SkippedOffline]);
        assert_eq!(r.acceptance.reasons, ["evidence was not run (--offline)"]);
        let (_, text, _) = p.pd(&[command, "m.pudding", "--offline"]);
        assert!(!text.contains("ACCEPTED") && text.contains("skipped-offline"), "{text}");
    }
    assert!(!p.src().join("ran").exists() && !p.src().join(".pudding-receipts").exists());
    // A preview does not hide a formal failure.
    p.write("bad.pudding", &PLAIN.replace("requires ~derived := self.~a()", "requires ~derived := !self.~a()"));
    assert_eq!(p.pd(&["check", "bad.pudding", "--offline"]).0, 1);
    for other in ["--require-evidence", "--trust-evidence"] {
        assert_eq!(p.pd(&["check", "m.pudding", "--offline", other]).0, 3);
    }
}

/// `pudding evidence` verifies nothing, so it says nothing about the design, whatever became of the evidence.
#[test]
fn evidence_alone_accepts_no_design() {
    // `pudding check` refuses this one: its goal is violated.
    let broken = PLAIN.replace("requires ~derived := self.~a()", "requires ~derived := !self.~a()");
    let p = Project::new(&[("m.pudding", &broken), ("empty.pudding", "")]);
    p.double("probe", "exit 0");
    let (exit, full) = p.report(&["check", "m.pudding", "--trust-evidence"]);
    assert_eq!((exit, full.acceptance.accepted), (1, Some(false)));
    assert_eq!(full.phases.unwrap(), [Phase::Link, Phase::Verification, Phase::Evidence]);

    let command = ["evidence", "m.pudding", "--trust-evidence"];
    let note = "The design was not verified; `pudding check` does that.";
    let ends = |args: &[&str], wanted: i32, result: &str| {
        let (exit, text, _) = p.pd(args);
        assert!(exit == wanted && text.ends_with(&format!("\n{note}\n{result}\n")), "{args:?}: {exit}\n{text}");
        assert!(!text.contains("ACCEPTED"), "{text}");
        let (exit, out, _) = p.pd(&[args, &["--json", "--output", "saved.json"]].concat());
        let json = Json::parse(&out).unwrap();
        // The key stays, without a value.
        assert!(json.get("acceptance").and_then(|a| a.get("accepted")).is_some_and(Json::is_null), "{out}");
        let r = Report::from_json(&json).unwrap();
        assert_eq!((exit, r.phases.unwrap()), (wanted, vec![Phase::Link, Phase::Evidence]));
        // Nor does the saved report read as an acceptance.
        let (_, saved, _) = p.pd(&["report", "saved.json"]);
        assert!(saved.ends_with(&format!("\n{note}\n{result}\n")) && !saved.contains("ACCEPTED"), "{saved}");
    };
    ends(&command, 0, "EVIDENCE PASSED");
    ends(
        &["evidence", "m.pudding", "Q.base", "--trust-evidence"],
        0,
        "EVIDENCE PASSED: Q.base alone, not the whole design",
    );
    ends(&command[..2], 1, "EVIDENCE NOT PASSED");
    ends(&["evidence", "empty.pudding"], 1, "EVIDENCE NOT PASSED");
    p.double("probe", "exit 3");
    ends(&command, 1, "EVIDENCE NOT PASSED");
}

#[test]
fn required_coverage_passes_through_proofs() {
    let p = Project::new(&[("m.pudding", PLAIN)]);
    p.double("probe", "exit 0");
    let strict = ["check", "m.pudding", "--trust-evidence", "--require-evidence"];
    let (exit, r) = p.report(&strict);
    assert_eq!((exit, r.evidence.gaps.len()), (0, 0), "{:?}", r.acceptance.reasons);
    // Nothing is proved by `pudding evidence`, so nothing is inherited.
    let (exit, r) = p.report(&["evidence", "m.pudding", "--trust-evidence", "--require-evidence"]);
    assert_eq!((exit, r.evidence.gaps[0].id.as_str()), (1, "Q.derived"));

    let check = "evidence shell(\"probe\", \"a b\", \"$HOME\")";
    p.write("m.pudding", &PLAIN.replace(check, "assumption \"A holds\""));
    let (exit, r) = p.report(&strict);
    let gaps: Vec<&str> = r.evidence.gaps.iter().map(|g| g.id.as_str()).collect();
    assert_eq!((exit, gaps), (1, vec!["Q.base", "Q.derived"]));
    assert_eq!(p.pd(&strict[..2]).0, 0, "absent evidence is fine unless required");

    p.write("m.pudding", &PLAIN.replace("evidence shell", "requires evidence shell"));
    let (exit, r) = p.report(&strict[..2]);
    assert_eq!(exit, 1);
    assert_eq!(r.acceptance.reasons, ["Q.base requires evidence and has none"]);
}

#[test]
fn a_selected_claim_runs_what_it_rests_on() {
    let more = "    ensures ~other := !self.~a() or self.~a()\n        :: evidence shell(\"unrelated\")\n";
    let p = Project::new(&[("m.pudding", &format!("{PLAIN}{more}"))]);
    p.double("probe", "exit 0");
    let (exit, r) = p.report(&["check", "m.pudding", "Q.derived", "--trust-evidence"]);
    let ids: Vec<&str> = r.evidence.items.iter().map(|i| i.id.as_str()).collect();
    assert_eq!((exit, ids), (0, vec!["Q.base"]), "{:?}", r.acceptance.reasons);
    let (exit, _, err) = p.pd(&["evidence", "m.pudding", "Q.nothing"]);
    assert!(exit == 3 && err.contains("Q.nothing"), "{err}");
}

#[test]
fn receipts_follow_the_clause() {
    let case = |n: &str| fs::read_to_string(repo().join("tests/decisions/Q11-clause-ids").join(n)).unwrap();
    let p = Project::new(&[("m.pudding", &case("before.pudding"))]);
    p.double("check-ticket", "echo run >> runs");
    let state = |r: &Report, id: &str| r.evidence.receipts.iter().find(|x| x.id == id).unwrap().status;
    let (first, second) = ("Queue.submit#requires[1]", "Queue.submit#requires[2]");
    let (exit, r) = p.report(&["check", "m.pudding", "--trust-evidence"]);
    accepted(exit, &r);
    assert_eq!(state(&r, first), ReceiptStatus::Matched);

    p.write("m.pudding", &case("after.pudding"));
    // `pudding receipts` tells without running anything.
    let ask = |id: &str| {
        let (exit, out, err) = p.pd(&["receipts", "m.pudding", id, "--json"]);
        assert_eq!(exit, 0, "{err}");
        let result = Json::parse(&out).unwrap().get("result").unwrap().clone();
        let list = result.get("receipts").unwrap().as_array().unwrap().to_vec();
        list.into_iter().find(|r| r.get("id").unwrap().as_str() == Some(id)).unwrap()
    };
    let text = |j: &Json, k: &str| j.get(k).unwrap().as_str().unwrap().to_string();
    assert_eq!(text(&ask(first), "status"), "missing");
    let moved = ask(second);
    assert_eq!((text(&moved, "status"), text(&moved, "detail")), ("stale".into(), "the declaring file changed".into()));
    assert_eq!(text(moved.get("receipt").unwrap(), "normalized_claim"), "requires result = t");
    assert_eq!(fs::read_to_string(p.src().join("runs")).unwrap(), "run\n");

    let (exit, r) = p.report(&["check", "m.pudding", "--trust-evidence"]);
    accepted(exit, &r);
    assert_eq!((state(&r, first), state(&r, second)), (ReceiptStatus::Missing, ReceiptStatus::Matched));
    assert_eq!(text(&ask(second), "status"), "matched");
    let (exit, out, _) = p.pd(&["receipts", "m.pudding", second]);
    assert!(
        exit == 0 && out.contains("matched") && out.contains("check-ticket") && out.contains("review graph"),
        "{out}"
    );
    let (_, out, _) = p.pd(&["receipts", "m.pudding", second, "--review", "source"]);
    assert!(out.contains("the review settings changed"), "{out}");
    assert_eq!(p.pd(&["receipts", "m.pudding", "Queue.nope"]).0, 3);
}

#[test]
fn reports_hold_digests_of_the_sources() {
    let p = Project::new(&[("m.pudding", PLAIN)]);
    let (_, r) = p.report(&["evidence", "m.pudding"]);
    assert_eq!(r.source.files[0].sha256, sha256::hex(sha256::sha256(PLAIN)));
    assert_eq!(r.source.files[0].sha256.len(), 64);
}

/// The harness puts the doubles on `PATH`, grants trust, and keeps receipts between two cases.
#[test]
fn golden_cases_with_doubles() {
    let harness = Harness::new(env!("CARGO_BIN_EXE_pudding"), Level::Full);
    let run = |dir: &Path, file: &Path| {
        let mut case = load(dir, file).unwrap();
        let with = harness.run(&case);
        case.expect.evidence_doubles = None;
        assert!(matches!(harness.run(&case), Outcome::Fail(_)), "{} passes without doubles", file.display());
        with
    };
    for (dir, name) in [
        ("examples", "evidence"),
        ("examples", "queue-inventory"),
        ("tests/decisions/Q11-clause-ids", "before"),
        ("tests/decisions/Q11-clause-ids", "after"),
    ] {
        let dir = repo().join(dir);
        let file =
            if dir.ends_with("examples") { dir.join("expect") } else { dir.clone() }.join(format!("{name}.toml"));
        assert_eq!(run(&dir, &file), Outcome::Pass, "{name}");
    }
}
