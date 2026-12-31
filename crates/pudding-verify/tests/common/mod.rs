#![allow(dead_code)]

use pudding_sema::core::Model;
use pudding_verify::{verify, ClaimResult, Observations, Options, Outcome, Verdict};
use std::path::PathBuf;

pub fn model(text: &str) -> Model {
    let a = pudding_sema::analyze_sources(&[("m.pudding", text)], "m.pudding", None);
    a.model.unwrap_or_else(|| panic!("{:#?}\n{text}", a.diagnostics))
}

pub fn repo(path: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..").join(path)
}

pub fn file(path: &str) -> Model {
    let a = pudding_sema::analyze(repo(path), None);
    a.model.unwrap_or_else(|| panic!("{path}: {:#?}", a.diagnostics))
}

pub fn run(m: &Model, options: Options) -> Outcome {
    verify(m, &options).unwrap()
}

pub fn observed(m: &Model, json: &str) -> Observations {
    Observations::parse(m, json).unwrap()
}

pub fn claim<'a>(o: &'a Outcome, id: &str) -> &'a ClaimResult {
    o.claim(id)
        .unwrap_or_else(|| panic!("no result for {id}: {:?}", o.claims.iter().map(|c| &c.id).collect::<Vec<_>>()))
}

/// Whether a method is called Conflicted. One that is undecided may be named as well, as Unsupported.
#[allow(dead_code)]
pub fn conflicted(o: &Outcome, method: &str) -> bool {
    o.claims.iter().any(|c| c.id == method) && verdict(o, method) == "Conflicted"
}

/// `Satisfied`, `Violated`, `Conflicted`, or the limitation code.
pub fn verdict(o: &Outcome, id: &str) -> &'static str {
    let c = claim(o, id);
    match c.verdict.as_ref().expect("a verdict") {
        Verdict::Satisfied(_) => "Satisfied",
        Verdict::Violated(_) => "Violated",
        Verdict::Conflicted => "Conflicted",
        Verdict::Unsupported => c.limitation.as_ref().expect("a limitation").code.code(),
    }
}
