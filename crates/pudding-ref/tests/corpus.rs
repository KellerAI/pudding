//! The hand-derived expectations of the test corpus, confronted with enumeration.
//!
//! Enumeration only settles what it finds: a counterexample against `Satisfied` or a missing one
//! against `Violated` is a disagreement, whichever side is wrong. Known ones are listed with the
//! reason. A case that is no longer needed there fails too.

use pudding_ref::*;
use pudding_util::{toml_lite, Json};
use std::path::{Path, PathBuf};

const ROOM: &str = "a stuck input needs room for a newcomer; with scope 3 and starts of 2 it is found";

const NO_OWNER: &str = "somebody may introduce a job without an owner, call `current` on it and refuse. Its promise \
                        has no value then: for the verifier it is not kept, so nothing succeeds; here the goal is undefined";

/// `(case, reason)`.
const KNOWN: &[(&str, &str)] = &[
    ("tests/access-migration/states/door-4.toml", ROOM),
    ("tests/access-migration/states/door-blocked-4.toml", ROOM),
    ("tests/decisions/Q16-given-scope/inherited-clause.toml", NO_OWNER),
];

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn cases(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            cases(&p, out);
        } else if p.extension().is_some_and(|e| e == "toml") {
            out.push(p);
        }
    }
}

fn strings(j: &Json, key: &str) -> Vec<String> {
    let list = j.get(key).and_then(Json::as_array).unwrap_or(&[]);
    list.iter().map(|x| x.as_str().unwrap().to_string()).collect()
}

fn read_json(p: &Path) -> Json {
    Json::parse(&std::fs::read_to_string(p).unwrap()).unwrap()
}

/// Disagreements of one case, or `None` if it is about something else than models.
fn examine(path: &Path) -> Option<Vec<String>> {
    let t = toml_lite::parse(&std::fs::read_to_string(path).unwrap()).unwrap();
    let exit = t.get("exit").and_then(Json::as_i64).unwrap();
    if exit == 2 {
        return None;
    }
    let dir = match path.parent().unwrap() {
        d if d.ends_with("expect") => d.parent().unwrap(),
        d => d,
    };
    let entry = match t.get("entry").and_then(Json::as_str) {
        Some(e) => dir.join(e),
        None => dir.join(path.file_name().unwrap()).with_extension("pudding"),
    };
    let root = t.get("root").and_then(Json::as_str);
    let analysis = pudding_sema::analyze(&entry, root);
    let model = analysis.model.unwrap_or_else(|| panic!("{}: {:?}", entry.display(), analysis.diagnostics));
    let mut c = Config { scope: 2, steps: 2, work: 5_000_000, ..Config::default() };
    let mut world = None;
    let flags = strings(&t, "flags");
    let mut at = flags.iter();
    while let Some(f) = at.next() {
        match f.as_str() {
            "--world" => world = Some(read_json(&dir.join(at.next().unwrap()))),
            "--start" => c.start = Some(read_json(&dir.join(at.next().unwrap()))),
            "--open-inventories" => c.open_inventories = true,
            "--without" => c.without.push(at.next().unwrap().clone()),
            // Only the exit code is pinned for these, and it depends on evidence or trust.
            "--no-assumptions" | "--require-evidence" | "--offline" => return None,
            other => panic!("unknown flag {other}"),
        }
    }
    let claims: Vec<(String, String)> = t
        .get("claim")
        .and_then(Json::as_array)
        .unwrap_or(&[])
        .iter()
        .map(|c| {
            (
                c.get("id").and_then(Json::as_str).unwrap().to_string(),
                c.get("verdict").and_then(Json::as_str).unwrap().to_string(),
            )
        })
        .collect();
    let mut bad = vec![];

    if let [_, kind, what] = &strings(&t, "command")[..] {
        let found = if kind == "reach" {
            // The rollout reaches its target in three steps.
            let o = check(&model, &Config { reach: vec![what.clone()], steps: 3, feasibility: false, ..c }).unwrap();
            o.reach[0].1.is_some()
        } else {
            let o = witness_snapshot(&model, what, &c).unwrap();
            o.is_some()
        };
        if found != (exit == 0) {
            bad.push(format!("witness {kind} {what}: found = {found}"));
        }
        return Some(bad);
    }

    if exit == 3 {
        // Observations that do not fit the design: neither implementation may take them for an answer.
        let refused = match &world {
            Some(w) => audit(&model, w, &c).is_err(),
            None => check(&model, &c).is_err(),
        };
        if !refused {
            bad.push("the observations should be refused".into());
        }
        return Some(bad);
    }

    if let Some(w) = world {
        // Observations against a guarantee: nothing completes them, and the goals are judged without it.
        let (broken, claims): (Vec<_>, Vec<_>) = claims.into_iter().partition(|(_, v)| v == "Conflicted");
        if !broken.is_empty() {
            if audit(&model, &w, &c).unwrap().completions != 0 {
                bad.push("the observations fit the guarantees".into());
            }
            c.without.extend(broken.into_iter().map(|(id, _)| id));
        }
        let o = audit(&model, &w, &c).unwrap();
        if o.completions == 0 {
            bad.push("the observations contradict more than is listed".into());
        }
        for (id, verdict) in &claims {
            let r = &o.claims.iter().find(|c| c.0 == *id).unwrap_or_else(|| panic!("no claim {id}")).1;
            let agrees = match verdict.as_str() {
                "Satisfied" => matches!(r, AuditResult::True),
                "Violated" => matches!(r, AuditResult::False(_)),
                "Unsupported" => matches!(r, AuditResult::Mixed(..) | AuditResult::Undefined(_)),
                _ => false,
            };
            if !agrees {
                bad.push(format!("{id}: expected {verdict}, got {}", r.word()));
            }
        }
        for id in strings(&t, "not_applicable") {
            if !o.claims.iter().any(|c| c.0 == id && c.1 == AuditResult::NotApplicable) {
                bad.push(format!("{id}: should not apply"));
            }
        }
        return Some(bad);
    }

    // Small scopes and short histories find most things.
    let stuck = strings(&t, "stuck");
    // Something missing in one scope may turn up in the other. Something found stays found.
    let mut missing: Option<Vec<String>> = None;
    let mut definite = vec![];
    let bounds: &[(usize, usize)] = if stuck.is_empty() { &[(1, 2), (2, 2), (1, 3)] } else { &[(2, 2), (3, 0)] };
    for (scope, steps) in bounds.iter().copied() {
        // A longer history is tried only while something is missing.
        if steps == 3 && missing.as_ref().is_some_and(Vec::is_empty) {
            break;
        }
        let mut bad = vec![];
        // To be stuck means that a newcomer of any type would not help, so there must be room.
        let start_scope = (scope == 3).then_some(2);
        let c = Config { scope, start_scope, steps, ..c.clone() };
        let o = check(&model, &c).unwrap();
        for (id, verdict) in &claims {
            // The corpus leaves out the module of an imported file.
            let method = o.feasibility.iter().find(|m| m.method == *id || m.method.ends_with(&format!(".{id}")));
            let goal = o.claim(id);
            let agrees = match (verdict.as_str(), goal, method) {
                ("Satisfied", Some(r), _) => matches!(r, RefResult::Holds | RefResult::Witness(_)),
                ("Violated", Some(r), _) => matches!(r, RefResult::Counterexample(_) | RefResult::NoWitness),
                // Says that nothing was proved, which enumeration cannot contradict.
                ("Unsupported", Some(_), _) | ("Unsupported", _, Some(_)) => true,
                ("Conflicted", _, Some(m)) => m.stuck.is_some(),
                _ => {
                    bad.push(format!("{id}: nothing to compare with {verdict}"));
                    continue;
                }
            };
            if !agrees {
                let got = goal.map(|g| g.word().to_string()).unwrap_or_else(|| format!("{method:?}"));
                bad.push(format!("{id}: expected {verdict}, got {got}"));
            }
        }
        for m in &stuck {
            if o.method(m).unwrap().stuck.is_none() {
                bad.push(format!("{m}: expected a stuck input"));
            }
        }
        for m in strings(&t, "no_success") {
            if o.method(&m).unwrap().succeeds {
                bad.push(format!("{m}: expected no success"));
            }
        }
        if exit == 0 {
            for c in &o.claims {
                if matches!(c.result, RefResult::Counterexample(_) | RefResult::NoStart) {
                    bad.push(format!("{}: accepted model, got {}", c.id, c.result.word()));
                }
            }
            for m in &o.feasibility {
                if m.stuck.is_some() {
                    bad.push(format!("{}: accepted model, got a stuck input", m.method));
                }
            }
            if o.starts == 0 {
                bad.push("accepted model without a start".into());
            }
        }
        if !o.bounds.complete {
            println!("cut short at scope {scope}, {steps} steps: {}", path.strip_prefix(repo()).unwrap().display());
        }
        let is_missing =
            |b: &String| ["expected Violated", "expected Conflicted", "expected a stuck"].iter().any(|m| b.contains(m));
        let (absent, found): (Vec<_>, Vec<_>) = bad.into_iter().partition(is_missing);
        definite.extend(found);
        let subject = |b: &String| b.split(':').next().unwrap().to_string();
        missing = Some(match missing {
            None => absent,
            Some(before) => before.into_iter().filter(|b| absent.iter().any(|a| subject(a) == subject(b))).collect(),
        });
    }
    let mut bad = definite;
    bad.extend(missing.unwrap_or_default());
    bad.sort();
    bad.dedup();
    Some(bad)
}

#[test]
fn corpus() {
    compare(&[
        "examples/expect",
        "tests/decisions",
        "tests/conformance",
        "tests/oracles",
        "tests/facts",
        "tests/atomicity",
    ]);
}

#[test]
fn access_migration() {
    compare(&["tests/access-migration", "tests/inheritance", "tests/authority"]);
}

fn compare(dirs: &[&str]) {
    // The tests of this file together would have twice the threads that the bound below allows.
    static ONE: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _one = ONE.lock().unwrap_or_else(|e| e.into_inner());
    let mut all = vec![];
    for d in dirs {
        cases(&repo().join(d), &mut all);
    }
    // The permission matrix is about static authority, which this crate takes from `pudding-sema`.
    all.retain(|p| !p.components().any(|c| c.as_os_str() == "permissions"));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let results = std::sync::Mutex::new(vec![]);
    // One case can hold more than 600 MB of worlds, so a thread per core may exhaust the memory.
    let threads = std::thread::available_parallelism().map_or(3, |n| n.get().min(3));
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(p) = all.get(i) else { break };
                let begun = std::time::Instant::now();
                if let Some(bad) = examine(p) {
                    let name = p.strip_prefix(repo()).unwrap().display().to_string();
                    if begun.elapsed().as_secs() > 20 {
                        println!("slow: {name} {:?}", begun.elapsed());
                    }
                    results.lock().unwrap().push((name, bad));
                }
            });
        }
    });
    let mut results = results.into_inner().unwrap();
    results.sort();
    println!("{} cases compared", results.len());
    let mut wrong = vec![];
    for (name, bad) in &results {
        let known = KNOWN.iter().find(|k| k.0 == name);
        match (bad.is_empty(), known) {
            (false, None) => wrong.push(format!("{name}: {}", bad.join("; "))),
            (true, Some(k)) => wrong.push(format!("{name}: agrees now, listed because {}", k.1)),
            _ => {}
        }
    }
    assert!(wrong.is_empty(), "{} disagreements:\n{}", wrong.len(), wrong.join("\n"));
}
