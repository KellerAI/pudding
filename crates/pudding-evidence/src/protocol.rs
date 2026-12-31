//! PROVISIONAL runner protocol (Q10, marked "Proposed").
//!
//! Everything a checker program can see or say is defined here: the names of the environment
//! variables, the context document, the result document and how a run is judged. Nothing else in
//! the crate depends on their form, so a decision on Q10 changes this module only.

use crate::runner::{End, Outcome};
use crate::subject::Subject;
use crate::{Depth, Review, Status};
use pudding_util::Json;

pub const VERSION: i64 = 2;
/// Names the context file.
pub const CONTEXT_VARIABLE: &str = "PUDDING_CONTEXT";
/// Names the file the checker may write.
pub const RESULT_VARIABLE: &str = "PUDDING_RESULT";
pub const TRUST_HELP: &str = "evidence commands are not trusted; allow them with --trust-evidence";

/// Bound into receipts.
pub fn runner_version() -> String {
    format!("pudding {} protocol {VERSION}", env!("CARGO_PKG_VERSION"))
}

/// Digest of the running program. A version number does not tell two builds of one version apart.
pub(crate) fn build() -> Option<String> {
    static BUILD: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    BUILD.get_or_init(|| std::fs::read(std::env::current_exe().ok()?).ok().map(crate::digest)).clone()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coverage {
    Sampled,
    Exhaustive,
}

impl Coverage {
    pub fn name(self) -> &'static str {
        match self {
            Coverage::Sampled => "sampled",
            Coverage::Exhaustive => "exhaustive",
        }
    }
    pub fn parse(s: &str) -> Option<Coverage> {
        [Coverage::Sampled, Coverage::Exhaustive].into_iter().find(|c| c.name() == s)
    }
}

/// What a passing check covered. The checker says so or nobody does: the annotation only asks.
pub fn coverage_text(reported: Option<Coverage>) -> String {
    match reported {
        Some(c) => c.name().into(),
        None => "sampled (the checker reports no coverage)".into(),
    }
}

/// Files that a checker found by looking: those in a directory whose names match. A new one changes
/// what the checker would see, though no input it read has changed.
#[derive(Clone, Debug, PartialEq)]
pub struct InputSet {
    /// Relative to the working directory, like every path here.
    pub directory: String,
    /// For the file name alone. `*` stands for any number of characters.
    pub pattern: String,
    /// Whether directories below it count.
    pub recursive: bool,
    /// Paths of the files found, sorted.
    pub members: Vec<String>,
}

pub(crate) struct Request<'a> {
    pub subject: &'a Subject,
    pub entry: &'a str,
    pub root: &'a str,
    /// `{scope, role, implementation}`
    pub roles: Json,
    pub exhaustive: bool,
    pub argv: &'a [String],
    pub depth: Depth,
    pub review: Review,
    pub working_dir: String,
}

pub(crate) fn context(r: &Request) -> Json {
    let s = r.subject;
    let inventory = s.kind == "seal" || s.kind.starts_with("closed");
    Json::obj([
        ("version", Json::Int(VERSION)),
        ("claim_id", s.id.as_str().into()),
        ("normalized_claim", s.text.as_str().into()),
        ("resolved", s.resolved.as_str().into()),
        ("subject", s.owner.as_str().into()),
        ("subject_kind", s.kind.as_str().into()),
        ("entry", r.entry.into()),
        ("root", r.root.into()),
        ("roles", r.roles.clone()),
        (
            "annotation",
            Json::obj([
                ("kind", "shell".into()),
                ("exhaustive", r.exhaustive.into()),
                ("argv", Json::arr(r.argv.iter().map(String::as_str))),
            ]),
        ),
        ("review", Json::obj([("depth", r.depth.to_json()), ("mode", r.review.name().into())])),
        ("inventory_rows", if inventory { Json::Array(s.rows.clone()) } else { Json::Null }),
        ("working_dir", r.working_dir.as_str().into()),
    ])
}

/// What a finished run amounts to, before its inputs are compared with the files on disk.
pub(crate) struct Judged {
    pub status: Status,
    /// As the checker reports it. What the annotation asks for is not repeated here.
    pub coverage: Option<Coverage>,
    /// Path and digest.
    pub inputs: Vec<(String, String)>,
    pub input_sets: Vec<InputSet>,
    /// The checker says that `inputs` and `input_sets` name everything its result depends on.
    pub inputs_complete: bool,
    pub mapping: Json,
    pub notes: Option<String>,
    pub detail: Option<String>,
}

#[derive(Default)]
struct Reported {
    status: Option<Status>,
    coverage: Option<Coverage>,
    inputs: Vec<(String, String)>,
    input_sets: Vec<InputSet>,
    inputs_complete: bool,
    mapping: Option<Json>,
    notes: Option<String>,
}

fn read_result(bytes: &[u8]) -> Result<Reported, String> {
    let text = std::str::from_utf8(bytes).map_err(|_| "not UTF-8")?;
    let json = Json::parse(text).map_err(|e| e.to_string())?;
    if json.get("version").and_then(Json::as_i64) != Some(VERSION) {
        return Err(format!("`version` is not {VERSION}"));
    }
    let status = match json.get("status").and_then(Json::as_str) {
        Some("pass") => Status::Passed,
        Some("fail") => Status::Failed,
        Some("inconclusive") => Status::Inconclusive,
        _ => return Err("`status` is not pass, fail or inconclusive".into()),
    };
    let present = |k: &str| json.get(k).filter(|v| !v.is_null());
    let coverage = match present("coverage") {
        None => None,
        Some(v) => Some(v.as_str().and_then(Coverage::parse).ok_or("`coverage` is not sampled or exhaustive")?),
    };
    let input = |v: &Json| {
        let (path, digest) = (v.get("path")?.as_str()?, v.get("sha256")?.as_str()?);
        let hex = digest.len() == 64 && digest.bytes().all(|b| b.is_ascii_hexdigit());
        (hex && !path.is_empty()).then(|| (path.to_string(), digest.to_ascii_lowercase()))
    };
    let inputs = match present("inputs") {
        None => vec![],
        Some(v) => {
            let list = v.as_array().and_then(|l| l.iter().map(input).collect());
            list.ok_or("`inputs` is not a list of {path, sha256}")?
        }
    };
    let input_sets = match present("input_sets") {
        None => vec![],
        Some(v) => {
            let list = v.as_array().and_then(|l| l.iter().map(InputSet::from_json).collect());
            list.ok_or("`input_sets` is not a list of {directory, pattern, recursive, members}")?
        }
    };
    let inputs_complete = match present("inputs_complete") {
        None => false,
        Some(v) => v.as_bool().ok_or("`inputs_complete` is not a boolean")?,
    };
    let notes = match present("notes") {
        None => None,
        Some(v) => Some(v.as_str().ok_or("`notes` is not a string")?.to_string()),
    };
    let mapping = present("mapping").cloned();
    Ok(Reported { status: Some(status), coverage, inputs, input_sets, inputs_complete, mapping, notes })
}

impl InputSet {
    /// `pattern` is `*` and `recursive` false unless given.
    pub(crate) fn from_json(json: &Json) -> Option<InputSet> {
        let present = |k: &str| json.get(k).filter(|v| !v.is_null());
        let mut members: Vec<String> =
            json.get("members")?.as_array()?.iter().map(|m| m.as_str().map(plain_path)).collect::<Option<_>>()?;
        members.sort();
        members.dedup();
        let directory = json.get("directory")?.as_str().filter(|d| !d.is_empty())?;
        let pattern =
            present("pattern").map_or(Some("*"), Json::as_str).filter(|p| !p.is_empty() && !p.contains('/'))?;
        let recursive = present("recursive").map_or(Some(false), Json::as_bool)?;
        Some(InputSet { directory: plain_path(directory), pattern: pattern.into(), recursive, members })
    }

    pub(crate) fn to_json(&self) -> Json {
        Json::obj([
            ("directory", self.directory.as_str().into()),
            ("pattern", self.pattern.as_str().into()),
            ("recursive", self.recursive.into()),
            ("members", Json::arr(self.members.iter().map(String::as_str))),
        ])
    }
}

/// `src//./a` as `src/a`, so that two spellings of a path compare equal. Links and `..` stay.
pub(crate) fn plain_path(path: &str) -> String {
    let parts: Vec<&str> = path.split('/').filter(|p| !p.is_empty() && *p != ".").collect();
    match (path.starts_with('/'), parts.is_empty()) {
        (true, _) => format!("/{}", parts.join("/")),
        (false, true) => ".".into(),
        (false, false) => parts.join("/"),
    }
}

/// Judge a run. A checker can only support its claim or fail to: no outcome refutes the claim.
pub(crate) fn judge(exhaustive: bool, outcome: &Outcome) -> Judged {
    let mut out = Judged {
        status: Status::Inconclusive,
        coverage: None,
        inputs: vec![],
        input_sets: vec![],
        inputs_complete: false,
        mapping: Json::Null,
        notes: None,
        detail: None,
    };
    let code = match &outcome.end {
        End::Exited(code) => *code,
        End::Unavailable(why) => {
            out.status = Status::Unavailable;
            out.detail = Some(why.clone());
            return out;
        }
        End::TimedOut(limit) => {
            out.detail = Some(with_output(format!("no result after {limit:?}"), outcome));
            return out;
        }
        End::Killed => {
            out.detail = Some(with_output("the checker was killed by a signal".into(), outcome));
            return out;
        }
    };
    let (reported, malformed) = match &outcome.result {
        None => (Reported::default(), None),
        Some(r) => match r.as_ref().map_err(String::clone).and_then(|b| read_result(b)) {
            Ok(r) => (r, None),
            Err(why) => (Reported::default(), Some(why)),
        },
    };
    out.coverage = reported.coverage;
    (out.inputs, out.input_sets) = (reported.inputs, reported.input_sets);
    out.inputs_complete = reported.inputs_complete;
    out.mapping = reported.mapping.unwrap_or(Json::Null);
    out.notes = reported.notes;
    let said = out.notes.as_ref().map(|n| format!(": {n}")).unwrap_or_default();
    let (status, detail) = match (code, reported.status) {
        (0, _) if malformed.is_some() => {
            (Status::Inconclusive, Some(format!("malformed result: {}", malformed.unwrap_or_default())))
        }
        // The author asks for exhaustive coverage. Only the checker knows what it examined.
        (0, None | Some(Status::Passed)) if exhaustive && reported.coverage != Some(Coverage::Exhaustive) => {
            let reports = match reported.coverage {
                Some(c) => format!("reports {} coverage", c.name()),
                None => "does not report its coverage".into(),
            };
            (Status::Inconclusive, Some(format!("exhaustive coverage is asked for, but the checker {reports}")))
        }
        (0, None | Some(Status::Passed)) => (Status::Passed, None),
        (0, Some(Status::Failed)) => (Status::Failed, Some(format!("the checker reports a failure{said}"))),
        (0, _) => (Status::Inconclusive, Some(format!("the checker reports no conclusion{said}"))),
        (_, Some(Status::Inconclusive)) => {
            (Status::Inconclusive, Some(format!("the checker reports no conclusion{said}")))
        }
        (_, Some(Status::Passed)) => (Status::Failed, Some(format!("reports a pass but exits with {code}"))),
        (_, _) => (Status::Failed, Some(with_output(format!("exit status {code}{said}"), outcome))),
    };
    (out.status, out.detail) = (status, detail);
    out
}

/// Append the end of what the program printed.
fn with_output(message: String, outcome: &Outcome) -> String {
    const LIMIT: usize = 400;
    let text = |bytes: &[u8]| {
        let text = String::from_utf8_lossy(bytes);
        let clean: String = text.chars().map(|c| if c.is_control() { ' ' } else { c }).collect();
        let clean = clean.split_whitespace().collect::<Vec<_>>().join(" ");
        let skip = clean.chars().count().saturating_sub(LIMIT);
        clean.chars().skip(skip).collect::<String>()
    };
    match [text(&outcome.stderr), text(&outcome.stdout)].into_iter().find(|t| !t.is_empty()) {
        Some(tail) => format!("{message}: {tail}"),
        None => message,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(end: End, result: Option<&str>) -> Outcome {
        Outcome { end, result: result.map(|r| Ok(r.as_bytes().to_vec())), stdout: vec![], stderr: b"why\nnot".to_vec() }
    }

    #[test]
    fn verdicts() {
        use Status::*;
        let pass = r#"{"version":2,"status":"pass"}"#;
        let sampled = r#"{"version":2,"status":"pass","coverage":"sampled"}"#;
        let full = r#"{"version":2,"status":"pass","coverage":"exhaustive"}"#;
        let fail = r#"{"version":2,"status":"fail","notes":"n"}"#;
        let full_fail = r#"{"version":2,"status":"fail","coverage":"exhaustive"}"#;
        let unsure = r#"{"version":2,"status":"inconclusive"}"#;
        let table: &[(i32, bool, Option<&str>, Status)] = &[
            (0, false, None, Passed),
            // An exhaustive request needs the checker's word for it (D89).
            (0, true, None, Inconclusive),
            (0, true, Some(pass), Inconclusive),
            (0, true, Some(sampled), Inconclusive),
            (0, true, Some(full), Passed),
            (0, true, Some(full_fail), Failed),
            (1, true, Some(full), Failed),
            (1, true, None, Failed),
            (1, false, None, Failed),
            (0, false, Some(pass), Passed),
            (3, false, Some(pass), Failed),
            (0, false, Some(sampled), Passed),
            (0, false, Some(fail), Failed),
            (0, false, Some(unsure), Inconclusive),
            (2, false, Some(unsure), Inconclusive),
            (0, false, Some("{"), Inconclusive),
            (1, false, Some("{"), Failed),
            (0, false, Some(r#"{"status":"pass"}"#), Inconclusive),
            (0, false, Some(r#"{"version":1,"status":"pass"}"#), Inconclusive),
            (0, false, Some(r#"{"version":2,"status":"ok"}"#), Inconclusive),
            (0, false, Some(r#"{"version":2,"status":"pass","coverage":"most"}"#), Inconclusive),
            (0, false, Some(r#"{"version":2,"status":"pass","inputs":[{"path":"a","sha256":"12"}]}"#), Inconclusive),
            (0, false, Some(r#"{"version":2,"status":"pass","inputs_complete":"yes"}"#), Inconclusive),
            (0, false, Some(r#"{"version":2,"status":"pass","input_sets":[{"directory":"a"}]}"#), Inconclusive),
        ];
        for (code, exhaustive, result, wanted) in table {
            let j = judge(*exhaustive, &run(End::Exited(*code), *result));
            assert_eq!(j.status, *wanted, "{code} {exhaustive} {result:?}: {:?}", j.detail);
            assert_eq!(j.detail.is_none(), *wanted == Passed);
        }
        assert_eq!(judge(false, &run(End::Killed, None)).status, Inconclusive);
        let failed = judge(false, &run(End::Exited(1), None));
        assert_eq!(failed.detail.as_deref(), Some("exit status 1: why not"));
        // The request is no report.
        assert_eq!(judge(true, &run(End::Exited(0), None)).coverage, None);
        assert_eq!(judge(false, &run(End::Exited(0), Some(full))).coverage, Some(Coverage::Exhaustive));
    }

    #[test]
    fn reported_inputs() {
        let text = r#"{"version":2,"status":"pass","inputs_complete":true,
            "input_sets":[{"directory":"./src/","members":["src//b","./src/a","src/b"]}]}"#;
        let j = judge(false, &run(End::Exited(0), Some(text)));
        assert!(j.inputs_complete);
        let [set] = j.input_sets.as_slice() else { panic!("{:?}", j.detail) };
        assert_eq!((set.directory.as_str(), set.pattern.as_str(), set.recursive), ("src", "*", false));
        assert_eq!(set.members, ["src/a", "src/b"]);
        assert_eq!(InputSet::from_json(&set.to_json()).as_ref(), Some(set));
        assert!(!judge(false, &run(End::Exited(0), None)).inputs_complete);
    }
}
