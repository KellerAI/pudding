//! A project in a temporary directory, with programs that stand in for checkers.
#![allow(dead_code)]

use pudding_evidence::*;
use pudding_sema::{analyze, Analysis};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};

pub struct Project {
    base: PathBuf,
}

impl Project {
    /// With `main.pudding` holding `source`.
    pub fn new(source: &str) -> Project {
        static COUNT: AtomicU32 = AtomicU32::new(0);
        let n = COUNT.fetch_add(1, Ordering::Relaxed);
        let base = std::env::temp_dir().join(format!("pd-evidence-test-{}-{n}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("src")).unwrap();
        fs::create_dir_all(base.join("bin")).unwrap();
        let p = Project { base: fs::canonicalize(base).unwrap() };
        p.write("main.pudding", source);
        p
    }
    pub fn dir(&self) -> PathBuf {
        self.base.join("src")
    }
    pub fn write(&self, name: &str, text: impl AsRef<[u8]>) {
        let path = self.dir().join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    pub fn read(&self, name: &str) -> String {
        fs::read_to_string(self.dir().join(name)).unwrap()
    }
    pub fn exists(&self, name: &str) -> bool {
        self.dir().join(name).exists()
    }
    /// A shell script on the search path.
    pub fn double(&self, name: &str, body: &str) {
        script(&self.base.join("bin").join(name), body);
    }
    pub fn runner(&self) -> ProcessRunner {
        ProcessRunner { search_path: Some(self.base.join("bin").into()) }
    }
    pub fn analysis(&self) -> Analysis {
        let a = analyze(self.dir().join("main.pudding"), None);
        assert!(a.model.is_some(), "{:#?}", a.diagnostics);
        a
    }
    pub fn check(&self, options: &EvidenceOptions) -> EvidenceReport {
        self.check_with(options, &SupportMap::new())
    }
    pub fn check_with(&self, options: &EvidenceOptions, supports: &SupportMap) -> EvidenceReport {
        let a = self.analysis();
        let records = options.records.clone().or_else(|| Some(self.records()));
        let options = EvidenceOptions { records, ..options.clone() };
        evaluate_with(a.model.as_ref().unwrap(), &a.sources, &options, supports, &self.runner())
    }
    /// Where runs are on record unless the options say otherwise.
    pub fn records(&self) -> PathBuf {
        self.base.join("state/runs")
    }
    /// Receipt files, by name.
    pub fn stored(&self) -> Vec<String> {
        let Ok(dir) = fs::read_dir(self.dir().join(receipt::DIRECTORY)) else { return vec![] };
        let mut names: Vec<_> = dir.map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
        names.sort();
        names
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.base);
    }
}

pub fn script(path: &Path, body: &str) {
    fs::write(path, format!("#!/bin/sh\n{body}\n")).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

pub fn trusted() -> EvidenceOptions {
    EvidenceOptions { trusted: true, ..Default::default() }
}

/// The body of a double that reports a pass with exhaustive coverage.
pub const EXHAUSTIVE: &str = r#"echo '{"version":2,"status":"pass","coverage":"exhaustive"}' > "$PUDDING_RESULT""#;

pub fn example(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples").join(name);
    fs::read_to_string(path).unwrap()
}

pub fn statuses(r: &EvidenceReport) -> Vec<Status> {
    r.items.iter().map(|i| i.status).collect()
}

pub fn receipt_of<'a>(r: &'a EvidenceReport, id: &str) -> &'a ReceiptResult {
    r.receipts.iter().find(|x| x.id == id).unwrap_or_else(|| panic!("no receipt entry {id}: {:#?}", r.receipts))
}
