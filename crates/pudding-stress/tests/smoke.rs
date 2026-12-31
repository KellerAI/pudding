//! A small campaign in every mode, so that the tool itself keeps working. It asserts what the tool
//! does, not that nobody disagrees: known findings are in `docs/stress/report.md`.

use pudding_util::Json;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

/// The directory of `pudding` and `pudding-ref`, built from the current sources.
fn tools() -> &'static Path {
    static BUILT: OnceLock<PathBuf> = OnceLock::new();
    BUILT.get_or_init(|| {
        let built = Command::new(env!("CARGO"))
            .args(["build", "-q", "-p", "pd", "-p", "pudding-ref", "--bins"])
            .current_dir(env!("CARGO_MANIFEST_DIR"))
            .status();
        assert!(built.expect("cargo runs").success());
        Path::new(env!("CARGO_BIN_EXE_pudding-stress")).parent().unwrap().to_path_buf()
    })
}

fn stress(args: &[&str]) -> Json {
    let work = std::env::temp_dir().join(format!("pudding-stress-test-{}-{}", std::process::id(), args.join("-")));
    let out = Command::new(env!("CARGO_BIN_EXE_pudding-stress"))
        .args(args)
        .arg("--bin")
        .arg(tools())
        .arg("--work")
        .arg(&work)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&work);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    Json::parse(&String::from_utf8(out.stdout).unwrap()).unwrap()
}

fn number(j: &Json, key: &str) -> i64 {
    j.get(key).and_then(Json::as_i64).unwrap_or_else(|| panic!("no `{key}`"))
}

#[test]
fn most_models_are_valid_and_compared() {
    let r = stress(&["diff", "--seed", "1", "--count", "12", "--timeout", "10", "--work-limit", "200000"]);
    assert_eq!(number(&r, "models"), 12);
    assert!(number(&r, "valid") * 100 > 12 * 60);
    assert!(number(&r, "oracle_complete") > 0);
    assert!(!r.get("agreement").unwrap().as_object().unwrap().is_empty());
}

#[test]
fn transformations_apply() {
    let r = stress(&["meta", "--seed", "1", "--count", "4", "--timeout", "10"]);
    let applied = r.get("applied").unwrap();
    for t in ["rename", "reorder", "fmt", "split", "seed", "scope", "steps"] {
        assert!(number(applied, t) > 0, "{t}");
    }
}

#[test]
fn hostile_input_never_breaks_the_tool() {
    let r = stress(&["fuzz", "--seed", "1", "--count", "60", "--timeout", "20"]);
    assert_eq!(number(&r, "runs"), 60);
    assert_eq!(r.get("bad").unwrap().as_array().unwrap().len(), 0, "{}", r.to_pretty());
}
