//! The built `pudding` as a user sees it.

use pudding_cli::golden::TempDir;
use pudding_cli::report::{Claim, ClaimKind, Report, Status, Verdict};
use pudding_util::Json;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

include!("../../pudding-syntax/tests/common/frozen.rs");

const BAD: &str = "entity Job:\n    assumes true\n";
const GOOD: &str = "entity Job:\n    pass\n";
const LOOSE: &str = "entity Job:  \n  pass\n";

fn pd(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_pudding")).args(args).current_dir(dir).output().unwrap();
    let text = |b| String::from_utf8(b).unwrap();
    (out.status.code().unwrap(), text(out.stdout), text(out.stderr))
}

fn examples() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

fn dir(files: &[(&str, &str)]) -> TempDir {
    let dir = TempDir::new("cli").unwrap();
    for (name, text) in files {
        let path = dir.path().join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    dir
}

#[test]
fn version_help_and_usage() {
    let d = dir(&[]);
    let (code, out, err) = pd(d.path(), &["--version"]);
    assert!(code == 0 && out.starts_with("pudding 0.1.0 (Pudding language v0.1)\nZ3 ") && err.is_empty(), "{out}{err}");
    let (code, out, _) = pd(d.path(), &["check", "--help"]);
    assert!(code == 0 && out.contains("--no-assumptions"));
    let (code, out, err) = pd(d.path(), &["check", "--require-evidence", "--offline"]);
    assert!(code == 3 && out.is_empty() && err.contains("cannot be combined"), "{err}");
    assert_eq!(pd(d.path(), &[]).0, 3);
}

#[test]
fn published_sources_fail_for_their_old_spelling_only() {
    let (code, out, _) = pd(&examples(), &["check", "--syntax-only", "--json", "spec"]);
    assert_eq!(code, 2);
    let json = Json::parse(&out).unwrap();
    assert_eq!(json.get("files").unwrap().as_array().unwrap().len(), 29);
    let all = json.get("diagnostics").unwrap().as_array().unwrap();
    let mut counted = 0;
    for (name, reasons) in FROZEN {
        let file = format!("spec/{name}.pudding");
        let of = |d: &&Json| d.get("file").unwrap().as_str() == Some(&file);
        let codes: Vec<&str> = all.iter().filter(of).map(|d| d.get("code").unwrap().as_str().unwrap()).collect();
        for (code, times) in reasons {
            assert_eq!(codes.iter().filter(|c| *c == code).count(), *times, "{name}: {code}");
        }
        assert_eq!(codes.len(), reasons.iter().map(|r| r.1).sum::<usize>(), "{name}: {codes:?}");
        counted += codes.len();
        let alone = pd(&examples(), &["check", "--syntax-only", &file]).0;
        // `production` has nothing old itself, but imports `deployment`, which has.
        assert_eq!(alone, if reasons.is_empty() && name != "production" { 0 } else { 2 }, "{name}");
    }
    assert_eq!(counted, all.len());
}

#[test]
fn syntax_only_output() {
    let d = dir(&[("a.pudding", BAD), ("sub/b.pudding", GOOD), ("sub/c.txt", "x"), (".hidden/d.pudding", BAD)]);
    let (code, out, err) = pd(d.path(), &["check", "--syntax-only", "."]);
    assert!(code == 2 && out.is_empty() && err.contains("a.pudding:2:5: error[E0104]"), "{out}{err}");

    let (code, out, _) = pd(d.path(), &["check", "--syntax-only", "--json", "--output", "o.json", "."]);
    assert_eq!(code, 2);
    assert_eq!(fs::read_to_string(d.path().join("o.json")).unwrap(), out);
    let json = Json::parse(&out).unwrap();
    let get = |k: &str| json.get(k).unwrap().clone();
    assert_eq!((get("version"), get("command"), get("mode")), (2.into(), "check".into(), "syntax-only".into()));
    assert_eq!((get("files"), get("exit")), (Json::arr(["a.pudding", "sub/b.pudding"]), 2.into()));
    let first = get("diagnostics").at(0).unwrap().clone();
    let keys: Vec<&str> = first.as_object().unwrap().iter().map(|(k, _)| k.as_str()).collect();
    assert_eq!(
        keys,
        ["code", "severity", "message", "file", "line", "column", "end_line", "end_column", "help", "related"]
    );

    let (code, out, _) = pd(d.path(), &["check", "--syntax-only", "sub"]);
    assert_eq!((code, out.as_str()), (0, "1 file: valid\n"));
    assert_eq!(pd(d.path(), &["check", "--syntax-only", "nope"]).0, 3);
    assert_eq!(pd(d.path(), &["check", "--syntax-only", "sub", "--output", "no/such/o.json"]).0, 3);
}

#[test]
fn invalid_source_comes_before_analysis() {
    let d = dir(&[("bad.pudding", BAD), ("w.json", "{}")]);
    for args in [
        &["check", "bad.pudding", "--json"][..],
        &["check", "bad.pudding", "--world", "w.json", "--json"],
        &["explain", "bad.pudding", "Job.x", "--json"],
        &["witness", "reach", "bad.pudding", "Job.x", "--json"],
    ] {
        let (code, out, _) = pd(d.path(), args);
        assert_eq!(code, 2, "{args:?}");
        assert_eq!(Json::parse(&out).unwrap().get("exit"), Some(&2.into()));
    }
    let (code, _, err) = pd(d.path(), &["check", "bad.pudding", "--world", "missing.json"]);
    assert!(code == 3 && err.contains("missing.json"));
}

#[test]
fn fmt_rewrites_checks_and_refuses() {
    let d = dir(&[("bad.pudding", BAD), ("good.pudding", GOOD), ("loose.pudding", LOOSE)]);
    let read = |n: &str| fs::read_to_string(d.path().join(n)).unwrap();
    let (code, out, _) = pd(d.path(), &["fmt", "--check", "good.pudding", "loose.pudding"]);
    assert_eq!((code, out.as_str(), read("loose.pudding").as_str()), (1, "loose.pudding\n", LOOSE));

    // Invalid source outranks the difference, and does not keep other files from being formatted.
    assert_eq!(pd(d.path(), &["fmt", "--check", "."]).0, 2);
    let (code, out, err) = pd(d.path(), &["fmt", "."]);
    assert!(code == 2 && out == "loose.pudding\n" && err.contains("E0104"), "{out}{err}");
    assert_eq!((read("loose.pudding").as_str(), read("bad.pudding").as_str()), (GOOD, BAD));
    assert_eq!(pd(d.path(), &["fmt", "--check", "good.pudding", "loose.pudding"]).0, 0);
    assert_eq!(fs::read_dir(d.path()).unwrap().count(), 3, "temporary file left behind");
}

/// A link in a project may lead out of it.
#[cfg(unix)]
#[test]
fn fmt_does_not_go_through_links() {
    use std::os::unix::fs::symlink;
    let d = dir(&[("outside/notes.txt", LOOSE), ("outside/a.pudding", LOOSE), ("repo/b.pudding", LOOSE)]);
    let root = d.path();
    let text = |name: &str| fs::read_to_string(root.join(name)).unwrap();
    symlink("../outside/notes.txt", root.join("repo/x.pudding")).unwrap();
    symlink("../outside", root.join("repo/linked")).unwrap();
    symlink("b.pudding", root.join("repo/a.pudding")).unwrap();
    for path in ["repo/x.pudding", "repo/linked", "repo/linked/", "repo/linked/a.pudding", "repo"] {
        for args in [&["fmt", "--check", path][..], &["fmt", path]] {
            let (code, _, err) = pd(root, args);
            assert!(code == 3 && err.contains("symbolic link"), "{args:?}: {code} {err}");
            assert_eq!(
                (text("outside/notes.txt"), text("outside/a.pudding")),
                (LOOSE.into(), LOOSE.into()),
                "{args:?}"
            );
        }
    }
    // The file beside them was formatted, although a link to it comes first.
    assert_ne!(text("repo/b.pudding"), LOOSE);
    // The system may have links of its own on the way to a file, as macOS does for `/tmp`.
    let whole = std::env::temp_dir().join(root).join("outside/a.pudding");
    assert_eq!(pd(root, &["fmt", whole.to_str().unwrap()]).0, 0);
    assert_ne!(text("outside/a.pudding"), LOOSE);
}

#[test]
fn saved_reports() {
    let mut r = Report::new("check", "a.pudding", &Default::default());
    for c in [&mut r.checks.link, &mut r.checks.consistency, &mut r.checks.feasibility] {
        c.status = Status::Passed;
    }
    r.claims.push(Claim::new("Job.oneOwner", ClaimKind::Goal, Some(Verdict::Violated)));
    r.conclude();
    let text = r.to_json().to_pretty() + "\n";
    let d = dir(&[("run.json", &text), ("other.json", "{\"version\":2}"), ("broken.json", "{")]);

    // Showing a failed run is a success.
    let (code, out, _) = pd(d.path(), &["report", "run.json"]);
    assert!(code == 0 && out.contains("Violated     Job.oneOwner") && out.contains("NOT ACCEPTED"), "{out}");
    assert_eq!(pd(d.path(), &["report", "run.json", "--json"]), (0, text, String::new()));
    for (file, part) in
        [("other.json", "not a report"), ("broken.json", "broken.json:1:2"), ("none.json", "no such file")]
    {
        let (code, out, err) = pd(d.path(), &["report", file]);
        assert!(code == 3 && out.is_empty() && err.contains(part), "{err}");
    }
}

/// Runs in a child process, because the hook ends the process.
#[test]
fn panics_exit_4() {
    const CHILD: &str = "PD_TEST_PANIC";
    if std::env::var_os(CHILD).is_some() {
        pudding_cli::exit::install_panic_hook();
        panic!("broken invariant");
    }
    let me = std::env::current_exe().unwrap();
    let out = Command::new(me).args(["panics_exit_4", "--exact", "--nocapture"]).env(CHILD, "1").output().unwrap();
    assert_eq!(out.status.code(), Some(4));
    assert!(String::from_utf8_lossy(&out.stderr).contains("pudding: internal error: broken invariant"));
}

const OWNED: &str = "entity Principal:\n    pass\n\nentity Job:\n    attribute ~ownedBy(self, p: Principal) := opaque \"Owner\"\n\n    requires ~oneOwner :=\n        for some unique Principal(p): self.~ownedBy(p)\n";

#[test]
fn observation_files() {
    let seen = r#"{"entities": {"Job": {"instances": ["j"], "coverage": "complete"},
        "Principal": {"instances": ["p"], "coverage": "complete"}},
        "relations": {"Job.ownedBy": {"true": [["j", "p"]], "false": [], "coverage": "complete"}},
        "observed_at": "2026-01-01T00:00:00Z", "provenance": "test"}"#;
    let d = dir(&[("m.pudding", OWNED), ("good.json", seen), ("bad.json", "{\"entities\": 3}")]);
    let (code, out, _) = pd(d.path(), &["check", "m.pudding", "--world", "good.json", "--json"]);
    let report = Report::from_json(&Json::parse(&out).unwrap()).unwrap();
    assert_eq!((code, report.claims[0].verdict), (0, Some(Verdict::Satisfied)));
    assert_eq!(report.source.observations.unwrap().path, "good.json");
    for file in ["bad.json", "missing.json"] {
        let (code, _, err) = pd(d.path(), &["check", "m.pudding", "--world", file]);
        assert!(code == 3 && err.contains(file), "{err}");
    }
}

#[test]
fn zero_goals_and_claim_ids() {
    let d = dir(&[("m.pudding", OWNED), ("empty.pudding", GOOD)]);
    let (code, out, _) = pd(d.path(), &["check", "empty.pudding"]);
    assert!(code == 0 && out.contains("0 goals"), "{out}");
    let (code, out, _) = pd(d.path(), &["check", "m.pudding", "Job.oneOwner"]);
    assert!(code == 1 && out.contains("Violated"), "{out}");
    assert_eq!(pd(d.path(), &["check", "m.pudding", "Job.nope"]).0, 3);
    assert_eq!(pd(d.path(), &["check", "m.pudding", "--without", "Job.oneOwner"]).0, 3);
}

#[test]
fn snapshot_witnesses() {
    let d = dir(&[("m.pudding", OWNED), ("none.pudding", "entity A:\n    attribute red(self) := false\n")]);
    let (code, out, _) = pd(d.path(), &["witness", "snapshot", "Job.oneOwner", "m.pudding"]);
    assert!(code == 0 && out.contains("self = job1"), "{out}");
    let (code, out, _) = pd(d.path(), &["witness", "snapshot", "A.red", "none.pudding"]);
    assert!(code == 1 && out.contains("not found within scope 3"), "{out}");
}

/// A shell script that runs Z3 and claims to be another version, or does something else.
fn solver(dir: &TempDir, version: &str, otherwise: &str) -> String {
    use std::os::unix::fs::PermissionsExt;
    let path = dir.path().join("solver.sh");
    fs::write(
        &path,
        format!(
            "#!/bin/sh\ncase \"$*\" in *version*) echo 'Z3 version {version} - 64 bit'; exit;; esac\n{otherwise}\n"
        ),
    )
    .unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    path.to_str().unwrap().to_string()
}

const GOAL: &str = "entity Job:\n    attribute ~done(self) := opaque \"Done\"\n    requires ~settled := self.~done() or !self.~done()\n    action finish():\n        ensures self.~done()\n";

#[test]
fn another_solver_can_be_named_and_is_remarked_on() {
    let d = dir(&[("a.pudding", GOAL)]);
    let other = solver(&d, "9.9.9", "exec z3 \"$@\"");
    let (code, out, err) = pd(d.path(), &["check", "a.pudding", "--z3", &other]);
    assert!(code == 0 && err.contains("Z3 9.9.9 was not tested"), "{out}{err}");
    let run = Command::new(env!("CARGO_BIN_EXE_pudding")).arg("--version").env("PUDDING_Z3", &other).output().unwrap();
    assert!(String::from_utf8(run.stdout).unwrap().contains("Z3 9.9.9, not tested"));
}

/// Whatever becomes of the solver, `pudding` ends in order and decides nothing.
#[test]
fn a_solver_that_fails_decides_nothing() {
    // Reads and confirms everything, and then answers a check in some way.
    let checks = |how: &str| {
        format!("while read -r x; do case \"$x\" in '(echo'*) x=${{x#*\\\"}}; echo \"${{x%\\\"*}}\";; '(check'*) {how};; esac; done")
    };
    let out_of_memory = checks("echo '(error \"out of memory\")'");
    for failure in [
        "exit 1",
        "kill -SEGV $$",
        "read x; exit 7",
        "echo sat; exit 0",
        &checks("kill -SEGV $$"),
        &checks("echo unknown"),
        &checks("echo '(sat'"),
        &out_of_memory,
    ] {
        let d = dir(&[("a.pudding", GOAL)]);
        let broken = solver(&d, "4.13.3", failure);
        let (code, out, err) = pd(d.path(), &["check", "a.pudding", "--z3", &broken]);
        assert!(
            !out.contains("Satisfied ") && !out.contains("Violated ") && !out.contains("Conflicted "),
            "{failure}: {code}\n{out}{err}"
        );
        // A solver that never works, or that talks nonsense, is an error of the environment.
        assert_eq!(
            code,
            if failure.starts_with("while") && !failure.contains("(sat") { 1 } else { 3 },
            "{failure}: {out}{err}"
        );
    }
}

#[test]
fn sessions_are_written_down_and_run_again() {
    let d = dir(&[("a.pudding", GOAL)]);
    assert_eq!(pd(d.path(), &["check", "a.pudding", "--dump-smt", "smt"]).0, 0);
    let mut answers = 0;
    for f in fs::read_dir(d.path().join("smt")).unwrap() {
        let path = f.unwrap().path();
        let text = fs::read_to_string(&path).unwrap();
        let noted: Vec<&str> = text
            .lines()
            .filter_map(|l| l.strip_prefix("; ")?.split_once(','))
            .map(|x| x.0)
            .filter(|r| ["sat", "unsat"].contains(r))
            .collect();
        let again = Command::new("z3").arg(&path).output().unwrap();
        let again = String::from_utf8(again.stdout).unwrap();
        let again: Vec<&str> = again.lines().filter(|l| ["sat", "unsat"].contains(l)).collect();
        assert_eq!(noted, again, "{}", path.display());
        answers += noted.len();
    }
    assert!(answers > 0);
}

/// The number of jobs changes the time and nothing else.
#[test]
fn jobs_do_not_change_the_report() {
    for name in ["rollout", "queue", "support", "startup"] {
        let of = |jobs: &str| pd(&examples(), &["check", &format!("{name}.pudding"), "--json", "--jobs", jobs]);
        let (one, four) = (of("1"), of("4"));
        let plain = |out: &str| {
            out.lines().filter(|l| !l.contains("jobs") && !l.contains("_ms\"")).collect::<Vec<_>>().join("\n")
        };
        assert!(one.0 < 2, "{name}: {}", one.2);
        assert_eq!((one.0, plain(&one.1)), (four.0, plain(&four.1)), "{name}");
    }
}

/// A history found in a part of the model, or with contracts in the place of calls, counts only after
/// the same replay as any other. So the prototypes change no verdict, and find the same successes.
#[test]
fn prototypes_change_no_verdict() {
    let d = dir(&[]);
    for name in ["rollout.pudding", "support.pudding", "retry.pudding", "queue.pudding"] {
        let run = |which: &str| {
            let out = Command::new(env!("CARGO_BIN_EXE_pudding"))
                .args(["check", "--format", "json"])
                .arg(examples().join(name))
                .current_dir(d.path())
                .env("PD_PROTOTYPE", which)
                .output()
                .unwrap();
            let report = Json::parse(&String::from_utf8(out.stdout).unwrap()).unwrap();
            let claims = report.get("claims").and_then(Json::as_array).unwrap().to_vec();
            let of = |c: &Json, key: &str| c.get(key).and_then(Json::as_str).map(str::to_string);
            let verdicts: Vec<_> = claims.iter().map(|c| (of(c, "id"), of(c, "verdict"))).collect();
            let feasibility = report.get("checks").and_then(|c| c.get("feasibility")).cloned();
            (verdicts, feasibility.map(|f| f.to_string()))
        };
        let plain = run("");
        assert!(!plain.0.is_empty());
        assert_eq!(plain, run("slice"), "{name}");
        assert_eq!(plain, run("summary"), "{name}");
    }
}

/// `pudding` in `examples/` with these variables of its environment, and none other about color.
fn pd_env(args: &[&str], env: &[(&str, &str)]) -> (i32, String, String) {
    let mut c = Command::new(env!("CARGO_BIN_EXE_pudding"));
    for name in ["NO_COLOR", "PUDDING_COLOR", "PUDDING_TRUST"] {
        c.env_remove(name);
    }
    let out = c.args(args).envs(env.iter().copied()).env("TERM", "xterm").current_dir(examples()).output().unwrap();
    let text = |b| String::from_utf8(b).unwrap();
    (out.status.code().unwrap(), text(out.stdout), text(out.stderr))
}

/// Without the escape sequences that set colors.
fn stripped(text: &str) -> String {
    let mut parts = text.split("\x1b[");
    let first = parts.next().unwrap().to_string();
    parts.fold(first, |all, part| all + part.split_once('m').expect("a complete sequence").1)
}

#[test]
fn color_only_adds_escape_sequences() {
    let requests: &[&[&str]] = &[
        &["check", "queue.pudding"],
        &["check", "retry.pudding"],
        &["check", "services.pudding"],
        &["check", "queue-inventory.pudding", "--offline"],
        &["scope", "switches.pudding"],
        &["explain", "support.pudding", "Package.compliant"],
        &["why-not", "intent.pudding", "Job.oneOwner"],
        &["ways", "support.pudding", "Package.compliant", "--supports"],
        &["check", "spec/queue.pudding"],
    ];
    for args in requests {
        let plain = pd_env(args, &[]);
        assert!(!plain.1.contains('\x1b') && !plain.2.contains('\x1b'), "{args:?}");
        assert_eq!(pd_env(&[args, &["--color", "never"][..]].concat(), &[]), plain);
        assert_eq!(pd_env(args, &[("NO_COLOR", "1"), ("PUDDING_COLOR", "always")]), plain);

        let colored = pd_env(&[args, &["--color", "always"][..]].concat(), &[]);
        assert!(colored.1.contains('\x1b') || colored.2.contains('\x1b'), "{args:?}");
        assert_eq!((colored.0, stripped(&colored.1), stripped(&colored.2)), plain);
        assert_eq!(pd_env(args, &[("PUDDING_COLOR", "always")]), colored);
    }
}

#[test]
fn json_has_no_color() {
    let plain = pd_env(&["check", "intent.pudding", "--json"], &[]);
    assert_eq!(pd_env(&["check", "intent.pudding", "--json", "--color", "always"], &[]), plain);
    assert_eq!(pd_env(&["check", "intent.pudding", "--color", "blue"], &[]).0, 3);
}
