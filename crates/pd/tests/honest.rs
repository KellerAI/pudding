//! Over the whole golden corpus: a verdict is either the expected one or `Unsupported`, and a case
//! that should pass never fails for a stated reason.
//!
//! `PD_GOLDEN=full` asks for more. This holds already while parts of the analysis are missing.

use pudding_cli::golden::{discover, load};
use pudding_cli::report::{Report, Status, Verdict};
use pudding_util::Json;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

#[test]
fn no_wrong_verdict() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
    let files = discover(&repo).unwrap();
    let next = AtomicUsize::new(0);
    // Few threads, because solvers that wait for each other run out of time.
    let parts: Vec<_> = std::thread::scope(|s| {
        let all: Vec<_> = (0..4).map(|_| s.spawn(|| examine(&repo, &files, &next))).collect();
        all.into_iter().map(|t| t.join().unwrap()).collect()
    });
    let mut wrong: Vec<String> = parts.iter().flat_map(|p| p.0.clone()).collect();
    wrong.sort();
    let (exact, undecided) = parts.iter().fold((0, 0), |n, p| (n.0 + p.1, n.1 + p.2));
    println!("{exact} verdicts as expected, {undecided} undecided");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(exact > 50, "only {exact} verdicts compared");
}

/// Takes cases until none is left: what is wrong, and how many verdicts are exact and undecided.
fn examine(repo: &Path, files: &[PathBuf], next: &AtomicUsize) -> (Vec<String>, usize, usize) {
    let (mut wrong, mut exact, mut undecided) = (vec![], 0, 0);
    while let Some(file) = files.get(next.fetch_add(1, Ordering::Relaxed)) {
        let case = load(repo, file).unwrap();
        let e = &case.expect;
        // Other commands and prepared evidence are covered by the golden tests.
        let source_only = e.flags.iter().any(|f| f == "--syntax-only");
        if e.exit > 1 || source_only || e.command.is_some() || e.evidence_doubles.is_some() || e.receipts_from.is_some()
        {
            continue;
        }
        let args = [
            vec!["check".to_string(), case.entry.clone()],
            e.root.iter().flat_map(|r| ["--model".to_string(), r.clone()]).collect(),
            e.flags.clone(),
            vec!["--json".into()],
        ]
        .concat();
        let mut pd = Command::new(env!("CARGO_BIN_EXE_pudding"));
        let out = pd.args(&args).current_dir(&case.dir).output().unwrap();
        let json = Json::parse(&String::from_utf8_lossy(&out.stdout)).ok();
        let Some(report) = json.and_then(|j| Report::from_json(&j).ok()) else {
            let text = String::from_utf8_lossy(&out.stdout);
            if !text.contains("not implemented yet") {
                wrong.push(format!("{}: no report: {}", file.display(), String::from_utf8_lossy(&out.stderr)));
            }
            continue;
        };
        for (id, expected) in &e.claims {
            match report.claims.iter().find(|c| c.id == *id).and_then(|c| c.verdict) {
                None | Some(Verdict::Unsupported) if expected != "Unsupported" => undecided += 1,
                Some(v) if v.name() == expected => exact += 1,
                other => wrong.push(format!("{}: {id} is {other:?}, not {expected}", file.display())),
            }
        }
        if e.exit == 0 {
            let refuted =
                report.claims.iter().filter(|c| matches!(c.verdict, Some(Verdict::Violated | Verdict::Conflicted)));
            wrong.extend(refuted.map(|c| format!("{}: {} is {:?}", file.display(), c.id, c.verdict)));
            let c = &report.checks;
            if [&c.link, &c.consistency, &c.feasibility]
                .into_iter()
                .chain(&c.dependencies)
                .any(|c| c.status == Status::Failed)
            {
                wrong.push(format!("{}: a check failed", file.display()));
            }
        } else if out.status.code() == Some(0) {
            wrong.push(format!("{}: accepted", file.display()));
        }
    }
    (wrong, exact, undecided)
}
