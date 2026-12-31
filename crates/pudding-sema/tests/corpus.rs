//! Cases of the shared corpus in `tests/`, as far as the static semantics decides them.

use pudding_sema::{analyze, Analysis};
use pudding_util::{toml_lite, Json};
use std::path::{Path, PathBuf};

fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect(&path, out);
        } else if path.extension().is_some_and(|e| e == "toml") {
            out.push(path);
        }
    }
}

fn run(case: &Path, spec: &Json) -> Analysis {
    let text = |key: &str| spec.get(key).and_then(Json::as_str);
    let entry = text("entry").map_or(case.with_extension("pudding"), |e| case.with_file_name(e));
    analyze(entry, text("root"))
}

/// The complaint about one case, if any. Cases that expect another exit than 2 must be
/// well-formed; whether they then hold is for the verifier.
fn complaint(case: &Path) -> Option<String> {
    let spec = toml_lite::parse(&std::fs::read_to_string(case).unwrap()).unwrap();
    let exit = spec.get("exit").and_then(Json::as_i64)?;
    let a = run(case, &spec);
    let messages: Vec<_> = a.errors().map(|d| format!("{}: {}", d.code, d.message)).collect();
    let all = messages.join("\n    ");
    if exit != 2 {
        return a.has_errors().then(|| format!("expected no error, found\n    {all}"));
    }
    if !a.has_errors() {
        return Some("expected an error".into());
    }
    let wanted = match spec.get("error_contains") {
        Some(Json::Str(s)) => vec![s.as_str()],
        Some(Json::Array(items)) => items.iter().filter_map(Json::as_str).collect(),
        _ => vec![],
    };
    let missing: Vec<_> = wanted.into_iter().filter(|w| !messages.iter().any(|m| m.contains(w))).collect();
    (!missing.is_empty()).then(|| format!("no error mentions {missing:?}, found\n    {all}"))
}

fn check(dir: &str, at_least: usize) {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests").join(dir);
    let mut cases = vec![];
    collect(&dir, &mut cases);
    let failed: Vec<_> = cases.iter().filter_map(|c| Some(format!("{}\n  {}", c.display(), complaint(c)?))).collect();
    assert!(failed.is_empty(), "{} of {} cases:\n{}", failed.len(), cases.len(), failed.join("\n"));
    assert!(cases.len() >= at_least, "only {} cases found", cases.len());
}

#[test]
fn static_cases() {
    check("static", 100);
}

#[test]
fn decision_cases() {
    check("decisions", 1);
}

#[test]
fn conformance_cases() {
    check("conformance", 1);
}
