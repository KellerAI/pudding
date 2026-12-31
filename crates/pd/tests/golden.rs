//! Runs the golden cases with the built `pudding`. `PD_GOLDEN=syntax|static|full` selects how much of
//! each expectation is asserted; see `pudding_cli::golden`.

use pudding_cli::golden::{run_all, Harness, Level};
use std::io::Write;
use std::path::Path;

#[test]
fn golden() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
    let level = Level::from_env().unwrap();
    let summary = run_all(&repo, &Harness::new(env!("CARGO_BIN_EXE_pudding"), level)).unwrap();
    // Unlike `eprintln!`, this is shown even when the test passes.
    write!(std::io::stderr(), "\n{}", summary.render(level)).unwrap();
    assert!(!summary.results.is_empty(), "no golden cases found");
    assert!(!summary.failed(), "golden cases failed");
}
