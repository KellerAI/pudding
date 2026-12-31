//! Golden tests: run a built `pudding` on the cases below `examples/` and `tests/` and compare the
//! results with the expectation files next to them.
//!
//! `examples/expect/NAME.toml` describes `examples/NAME.pudding`; elsewhere `NAME.toml` describes
//! `NAME.pudding` in its own directory. The keys are the fields of [`Expectation`].

use crate::report::{Codec, Report};
use crate::source::walk;
use pudding_util::{toml_lite, Json};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::fs;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// How much of each expectation is asserted. Chosen with `PD_GOLDEN`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level {
    /// Every case must parse, unless it expects a syntax error. Cases that expect a later error
    /// are skipped.
    Syntax,
    /// `pudding check --syntax-only` must accept every case, except those that expect exit 2.
    Static,
    /// The command of the case must give exactly the expected result.
    Full,
}

pub const LEVEL_VARIABLE: &str = "PD_GOLDEN";

impl Level {
    pub fn from_env() -> Result<Level, String> {
        match std::env::var(LEVEL_VARIABLE).as_deref() {
            Err(_) | Ok("" | "syntax") => Ok(Level::Syntax),
            Ok("static") => Ok(Level::Static),
            Ok("full") => Ok(Level::Full),
            Ok(other) => Err(format!("{LEVEL_VARIABLE} must be syntax, static or full, not `{other}`")),
        }
    }
}

/// The contents of an expectation file. Unknown keys are errors, so that nothing a case states
/// goes unchecked.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Expectation {
    pub exit: i64,
    pub goals: Option<u32>,
    /// IDs of all listed assumptions, in any order.
    pub assumptions: Option<Vec<String>>,
    pub flags: Vec<String>,
    /// File to run, relative to the directory of the sources.
    pub entry: Option<String>,
    pub root: Option<String>,
    /// Command and operands in place of `check`; the entry file is added.
    pub command: Option<Vec<String>>,
    /// `[[claim]]`: ID and verdict.
    pub claims: Vec<(String, String)>,
    /// `[[receipt]]`: ID and status.
    pub receipts: Vec<(String, String)>,
    /// Part of a diagnostic.
    pub error_contains: Option<String>,
    /// Programs to replace with one that reports success and exhaustive coverage. Also trusts evidence.
    pub evidence_doubles: Option<Vec<String>>,
    /// Another expectation file whose case runs first, leaving its receipts.
    pub receipts_from: Option<String>,
    /// IDs that some claim must name as not established.
    pub cites: Vec<String>,
    pub no_success: Vec<String>,
    pub stuck: Vec<String>,
    pub not_applicable: Vec<String>,
    /// For people.
    pub note: Option<String>,
}

impl Expectation {
    pub fn parse(text: &str) -> Result<Expectation, String> {
        let toml = toml_lite::parse(text).map_err(|e| e.to_string())?;
        let mut e = Expectation::default();
        let mut has_exit = false;
        for (key, value) in toml.as_object().unwrap_or_default() {
            match key.as_str() {
                "exit" => {
                    e.exit = value.as_i64().filter(|n| (0..=4).contains(n)).ok_or("exit: expected 0 to 4")?;
                    has_exit = true;
                }
                "goals" => e.goals = Codec::from_json(value, key)?,
                "assumptions" => e.assumptions = Codec::from_json(value, key)?,
                "flags" => e.flags = Codec::from_json(value, key)?,
                "entry" => e.entry = Codec::from_json(value, key)?,
                "root" => e.root = Codec::from_json(value, key)?,
                "command" => e.command = Codec::from_json(value, key)?,
                "error_contains" => e.error_contains = Codec::from_json(value, key)?,
                "evidence_doubles" => e.evidence_doubles = Codec::from_json(value, key)?,
                "receipts_from" => e.receipts_from = Codec::from_json(value, key)?,
                "cites" => e.cites = Codec::from_json(value, key)?,
                "no_success" => e.no_success = Codec::from_json(value, key)?,
                "stuck" => e.stuck = Codec::from_json(value, key)?,
                "not_applicable" => e.not_applicable = Codec::from_json(value, key)?,
                "note" => e.note = Codec::from_json(value, key)?,
                "claim" => e.claims = pairs(value, key, "verdict")?,
                "receipt" => e.receipts = pairs(value, key, "status")?,
                _ => return Err(format!("unknown key `{key}`")),
            }
        }
        if !has_exit {
            return Err("no `exit`".into());
        }
        let program = |p: &String| !p.is_empty() && !p.contains(std::path::is_separator) && p != "..";
        if !e.evidence_doubles.iter().flatten().all(program) {
            return Err("evidence_doubles: expected program names".into());
        }
        let verdict = |v: &str| crate::report::Verdict::ALL.iter().any(|k| k.name() == v);
        if let Some((id, v)) = e.claims.iter().find(|(_, v)| !verdict(v)) {
            return Err(format!("claim {id}: unknown verdict `{v}`"));
        }
        Ok(e)
    }

    /// Whether the result has to be a report.
    fn needs_report(&self) -> bool {
        self.goals.is_some()
            || self.assumptions.is_some()
            || [&self.claims, &self.receipts].iter().any(|l| !l.is_empty())
            || [&self.cites, &self.no_success, &self.stuck, &self.not_applicable].iter().any(|l| !l.is_empty())
    }
}

/// The `id` and one more member of each table in an array of tables.
fn pairs(value: &Json, key: &str, other: &str) -> Result<Vec<(String, String)>, String> {
    let tables = value.as_array().ok_or_else(|| format!("write [[{key}]]"))?;
    tables
        .iter()
        .map(|t| {
            let members = t.as_object().unwrap_or_default();
            if let Some((k, _)) = members.iter().find(|(k, _)| k != "id" && k != other) {
                return Err(format!("{key}: unknown key `{k}`"));
            }
            let text = |k: &str| t.get(k).and_then(Json::as_str).map(String::from);
            match (text("id"), text(other)) {
                (Some(id), Some(o)) => Ok((id, o)),
                _ => Err(format!("{key}: needs text for `id` and `{other}`")),
            }
        })
        .collect()
}

#[derive(Clone, Debug)]
pub struct Case {
    /// The expectation file.
    pub file: PathBuf,
    /// Row of the summary table.
    pub group: String,
    /// Directory of the sources; the command runs there.
    pub dir: PathBuf,
    /// Relative to `dir`.
    pub entry: String,
    pub expect: Expectation,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Pass,
    Fail(String),
    Skipped(String),
    /// The expectation file itself is wrong. Counts as a failure.
    Malformed(String),
}

/// Cases about rules that the language no longer has. They are kept as they were and never run.
pub const ARCHIVE: &str = "tests/archive";

/// Expectation files below `repo` except the archived ones, in a stable order. Missing directories contribute none.
pub fn discover(repo: &Path) -> io::Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    for dir in ["examples/expect", "tests"] {
        let dir = repo.join(dir);
        if dir.is_dir() {
            walk(&dir, "toml", &mut files)?;
        }
    }
    let archive = repo.join(ARCHIVE);
    files.retain(|f| !f.starts_with(&archive));
    Ok(files)
}

fn is_example(file: &Path) -> bool {
    file.parent().is_some_and(|p| p.ends_with("examples/expect"))
}

/// `examples`, or the first two directories, such as `tests/decisions`.
fn group(repo: &Path, file: &Path) -> String {
    let relative = file.strip_prefix(repo).unwrap_or(file);
    let depth = if is_example(file) { 1 } else { 2 };
    let dirs = relative.parent().into_iter().flat_map(Path::components).take(depth);
    dirs.map(|c| c.as_os_str().to_string_lossy()).collect::<Vec<_>>().join("/")
}

pub fn load(repo: &Path, file: &Path) -> Result<Case, String> {
    let text = fs::read_to_string(file).map_err(|e| e.to_string())?;
    let expect = Expectation::parse(&text)?;
    let parent = file.parent().unwrap_or(Path::new("."));
    let dir = if is_example(file) { parent.parent().unwrap_or(parent) } else { parent };
    let stem = file.file_stem().unwrap_or_default().to_string_lossy();
    let entry = expect.entry.clone().unwrap_or_else(|| format!("{stem}.pudding"));
    if !dir.join(&entry).exists() {
        return Err(format!("no source `{entry}`"));
    }
    Ok(Case { file: file.into(), group: group(repo, file), dir: dir.into(), entry, expect })
}

/// Runs cases with one executable.
pub struct Harness {
    pub pd: PathBuf,
    pub level: Level,
    /// For one run of `pudding`.
    pub timeout: Duration,
}

struct Ran {
    /// `None` when a signal ended the process.
    exit: Option<i32>,
    json: Option<Json>,
    stderr: String,
}

impl Harness {
    pub fn new(pd: impl Into<PathBuf>, level: Level) -> Harness {
        let seconds = if level == Level::Full { 300 } else { 30 };
        Harness { pd: pd.into(), level, timeout: Duration::from_secs(seconds) }
    }

    pub fn run(&self, case: &Case) -> Outcome {
        let result = match self.level {
            Level::Syntax => self.syntax(case),
            Level::Static => self.static_checks(case),
            Level::Full => self.full(case),
        };
        result.unwrap_or_else(Outcome::Fail)
    }

    fn syntax(&self, case: &Case) -> Result<Outcome, String> {
        let (ran, json) = self.validate(case)?;
        // Static analysis may run as well; its errors do not count at this level.
        let errors: Vec<&Json> = errors(&json).filter(|e| member(e, "code").starts_with("E0")).collect();
        if case.expect.exit == 2 {
            if errors.is_empty() {
                return Ok(Outcome::Skipped("parses; the expected error is not a syntax error".into()));
            }
            mentions(&errors, &case.expect)?;
        } else if !errors.is_empty() {
            return Err(format!("does not parse: {}", describe(&errors)));
        } else if !matches!(ran.exit, Some(0 | 2)) {
            return Err(unexpected_exit(&ran, 0));
        }
        Ok(Outcome::Pass)
    }

    fn static_checks(&self, case: &Case) -> Result<Outcome, String> {
        let (ran, json) = self.validate(case)?;
        let errors: Vec<&Json> = errors(&json).collect();
        let expected = if case.expect.exit == 2 { 2 } else { 0 };
        if ran.exit != Some(expected) {
            return Err(match errors.is_empty() {
                true => unexpected_exit(&ran, expected.into()),
                false => format!("exit {:?} instead of {expected}: {}", ran.exit, describe(&errors)),
            });
        }
        if expected == 2 {
            mentions(&errors, &case.expect)?;
        } else if !statically_checked(&json) {
            return Err(NO_STATIC.into());
        }
        Ok(Outcome::Pass)
    }

    fn validate(&self, case: &Case) -> Result<(Ran, Json), String> {
        let args = ["check", "--syntax-only", "--json", &case.entry].map(String::from);
        let ran = self.spawn(&args, case, None)?;
        let json = ran.json.clone().ok_or_else(|| format!("no JSON on standard output; {}", ran.stderr.trim()))?;
        Ok((ran, json))
    }

    fn full(&self, case: &Case) -> Result<Outcome, String> {
        let e = &case.expect;
        // Receipts are written beside the sources, so such cases run in a copy.
        let copy = if e.evidence_doubles.is_some() || e.receipts_from.is_some() {
            let temp = TempDir::new("golden").map_err(|e| format!("temporary directory: {e}"))?;
            copy_tree(&case.dir, &temp.path().join("work")).map_err(|e| format!("copying sources: {e}"))?;
            Some(temp)
        } else {
            None
        };
        let dir = copy.as_ref().map_or(case.dir.clone(), |t| t.path().join("work"));
        if let Some(first) = &e.receipts_from {
            let mut first = match load(&case.dir, &case.dir.join(first)) {
                Ok(c) => c,
                Err(m) => return Ok(Outcome::Malformed(format!("receipts_from `{first}`: {m}"))),
            };
            first.dir = dir.clone();
            let ran = self.command(&first, copy.as_ref())?;
            if ran.exit != Some(first.expect.exit as i32) {
                return Err(format!("preparing receipts: {}", unexpected_exit(&ran, first.expect.exit)));
            }
        }
        let ran = self.command(&Case { dir, ..case.clone() }, copy.as_ref())?;
        let problems = compare(e, &ran);
        if problems.is_empty() {
            Ok(Outcome::Pass)
        } else {
            Err(problems.join("\n"))
        }
    }

    /// Run the command of a case as written.
    fn command(&self, case: &Case, temp: Option<&TempDir>) -> Result<Ran, String> {
        let e = &case.expect;
        let mut args = e.command.clone().unwrap_or_else(|| vec!["check".into()]);
        args.push(case.entry.clone());
        if !e.flags.iter().any(|f| f == "--syntax-only") {
            args.extend(e.root.iter().flat_map(|r| ["--model".to_string(), r.clone()]));
        }
        args.extend(e.flags.iter().cloned());
        args.push("--json".into());
        let bin = match (temp, &e.evidence_doubles) {
            (Some(temp), Some(names)) => {
                let bin = temp.path().join("bin");
                make_doubles(&bin, names).map_err(|e| format!("evidence doubles: {e}"))?;
                Some(bin)
            }
            _ => None,
        };
        self.spawn(&args, case, bin.as_deref())
    }

    /// With `doubles`, its programs come first in `PATH` and evidence is trusted.
    fn spawn(&self, args: &[String], case: &Case, doubles: Option<&Path>) -> Result<Ran, String> {
        let mut command = Command::new(&self.pd);
        command.args(args).current_dir(&case.dir);
        if let Some(bin) = doubles {
            let old = std::env::var_os("PATH").unwrap_or_default();
            let paths = std::iter::once(bin.to_path_buf()).chain(std::env::split_paths(&old));
            command.env("PATH", std::env::join_paths(paths).map_err(|e| e.to_string())?).arg("--trust-evidence");
        }
        command.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
        let mut child = command.spawn().map_err(|e| format!("cannot run {}: {e}", self.pd.display()))?;
        // Read both pipes while waiting, so a full one cannot block the process.
        let stdout = drain(child.stdout.take());
        let stderr = drain(child.stderr.take());
        let status = wait(&mut child, self.timeout)?;
        let text =
            |t: std::thread::JoinHandle<Vec<u8>>| String::from_utf8_lossy(&t.join().unwrap_or_default()).into_owned();
        let stdout = text(stdout);
        Ok(Ran { exit: status.code(), json: Json::parse(&stdout).ok(), stderr: text(stderr) })
    }
}

fn drain(pipe: Option<impl Read + Send + 'static>) -> std::thread::JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut bytes = Vec::new();
        if let Some(mut pipe) = pipe {
            // What arrived before an error is still worth showing.
            let _ = pipe.read_to_end(&mut bytes);
        }
        bytes
    })
}

fn wait(child: &mut Child, timeout: Duration) -> Result<std::process::ExitStatus, String> {
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait().map_err(|e| e.to_string())? {
            return Ok(status);
        }
        if start.elapsed() > timeout {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("no result within {} s", timeout.as_secs()));
        }
        std::thread::sleep(Duration::from_millis(2));
    }
}

fn unexpected_exit(ran: &Ran, expected: i64) -> String {
    let actual = ran.exit.map_or("a signal".to_string(), |c| c.to_string());
    let message = ran.json.as_ref().and_then(|j| j.get("error")).map(|e| member(e, "message"));
    let detail = message.unwrap_or(ran.stderr.trim());
    format!("exit {actual} instead of {expected}{}{detail}", if detail.is_empty() { "" } else { ": " })
}

const NO_STATIC: &str = "parses, but this pudding has no static analysis to accept it";

/// Whether a source check went beyond syntax. Accepting a file without that proves little.
fn statically_checked(json: &Json) -> bool {
    json.get("checks").and_then(Json::as_array).unwrap_or_default().iter().any(|c| c.as_str() == Some("static"))
}

/// The errors in the JSON of a source check.
fn errors(json: &Json) -> impl Iterator<Item = &Json> {
    let all = json.get("diagnostics").and_then(Json::as_array).unwrap_or_default();
    all.iter().filter(|d| member(d, "severity") == "error")
}

fn member<'a>(json: &'a Json, key: &str) -> &'a str {
    json.get(key).and_then(Json::as_str).unwrap_or_default()
}

fn describe(errors: &[&Json]) -> String {
    let one = |e: &&Json| {
        let line = e.get("line").and_then(Json::as_i64).unwrap_or_default();
        format!("{}:{line}: {}: {}", member(e, "file"), member(e, "code"), member(e, "message"))
    };
    errors.iter().map(one).collect::<Vec<_>>().join("; ")
}

/// `error_contains` must occur in the code, message or help of one error.
fn mentions(errors: &[&Json], expect: &Expectation) -> Result<(), String> {
    let Some(part) = &expect.error_contains else { return Ok(()) };
    let hit = |e: &&Json| ["code", "message", "help"].iter().any(|k| member(e, k).contains(part.as_str()));
    if errors.iter().any(hit) {
        return Ok(());
    }
    Err(format!("no error mentions `{part}`: {}", describe(errors)))
}

/// Every difference between an expectation and a result.
fn compare(expect: &Expectation, ran: &Ran) -> Vec<String> {
    let mut problems = Vec::new();
    if ran.exit != Some(expect.exit as i32) {
        problems.push(unexpected_exit(ran, expect.exit));
    }
    let Some(json) = &ran.json else {
        problems.push("no JSON on standard output".into());
        return problems;
    };
    if expect.error_contains.is_some() {
        let errors: Vec<&Json> = errors(json).chain(json.get("error")).collect();
        problems.extend(mentions(&errors, expect).err());
    }
    if member(json, "mode") == "syntax-only" && ran.exit == Some(0) && !statically_checked(json) {
        problems.push(NO_STATIC.into());
    }
    if !expect.needs_report() {
        return problems;
    }
    let report = match Report::from_json(json) {
        Ok(r) => r,
        Err(e) => {
            // Without a report, the exit code or the errors already say why.
            if problems.is_empty() {
                problems.push(e);
            }
            return problems;
        }
    };
    if let Some(goals) = expect.goals.filter(|g| *g != report.checks.goals) {
        problems.push(format!("{} goals instead of {goals}", report.checks.goals));
    }
    if let Some(expected) = &expect.assumptions {
        let expected: BTreeSet<&str> = expected.iter().map(String::as_str).collect();
        let actual: BTreeSet<&str> = report.assumptions.iter().map(|a| a.id.as_str()).collect();
        if expected != actual {
            problems.push(format!("assumptions {actual:?} instead of {expected:?}"));
        }
    }
    for (id, verdict) in &expect.claims {
        let actual = match report.claims.iter().find(|c| c.id == *id) {
            None => "not reported",
            Some(c) => c.verdict.map_or("without a verdict", |v| v.name()),
        };
        if actual != verdict {
            problems.push(format!("{id} is {actual} instead of {verdict}"));
        }
    }
    for (id, status) in &expect.receipts {
        let found = report.evidence.receipts.iter().find(|r| r.id == *id);
        let actual = found.map_or("not reported", |r| r.status.name());
        if actual != status {
            problems.push(format!("receipt {id} is {actual} instead of {status}"));
        }
    }
    let cited: Vec<String> = report.claims.iter().flat_map(|c| c.unestablished.clone()).collect();
    for (what, expected, actual) in [
        ("cites", &expect.cites, &cited),
        ("no_success", &expect.no_success, &report.checks.no_success),
        ("stuck", &expect.stuck, &report.checks.stuck),
        ("not_applicable", &expect.not_applicable, &report.checks.not_applicable),
    ] {
        for id in expected.iter().filter(|id| !actual.contains(id)) {
            problems.push(format!("{what} does not list {id}"));
        }
    }
    problems
}

/// Results of all cases, in discovery order.
pub struct Summary {
    /// Group, expectation file relative to the repository, outcome.
    pub results: Vec<(String, String, Outcome)>,
}

/// Run every case below `repo`, several at a time.
pub fn run_all(repo: &Path, harness: &Harness) -> io::Result<Summary> {
    let files = discover(repo)?;
    let next = AtomicUsize::new(0);
    let one = |file: &Path| {
        let outcome = match load(repo, file) {
            Ok(case) => harness.run(&case),
            Err(message) => Outcome::Malformed(message),
        };
        let shown = file.strip_prefix(repo).unwrap_or(file).display().to_string();
        (group(repo, file), shown, outcome)
    };
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get());
    let mut results: Vec<(usize, _)> = std::thread::scope(|scope| {
        let worker = || {
            let mut done = Vec::new();
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(file) = files.get(i) else { return done };
                done.push((i, one(file)));
            }
        };
        let handles: Vec<_> = (0..workers).map(|_| scope.spawn(worker)).collect();
        handles.into_iter().flat_map(|h| h.join().expect("golden worker panicked")).collect()
    });
    results.sort_by_key(|(i, _)| *i);
    Ok(Summary { results: results.into_iter().map(|(_, r)| r).collect() })
}

impl Summary {
    pub fn failed(&self) -> bool {
        self.results.iter().any(|(_, _, o)| matches!(o, Outcome::Fail(_) | Outcome::Malformed(_)))
    }

    /// Failures in full, then one row per directory.
    pub fn render(&self, level: Level) -> String {
        let mut out = String::new();
        let mut rows: BTreeMap<&str, [usize; 4]> = BTreeMap::new();
        for (group, file, outcome) in &self.results {
            let (column, problem) = match outcome {
                Outcome::Pass => (0, None),
                Outcome::Fail(m) => (1, Some(("FAIL", m))),
                Outcome::Skipped(_) => (2, None),
                Outcome::Malformed(m) => (3, Some(("MALFORMED", m))),
            };
            rows.entry(group).or_default()[column] += 1;
            if let Some((word, message)) = problem {
                let _ = writeln!(out, "{word} {file}\n    {}", message.replace('\n', "\n    "));
            }
        }
        let name = format!("{level:?}").to_lowercase();
        let _ = writeln!(out, "golden tests, {LEVEL_VARIABLE}={name}");
        let mut row = |name: &str, cells: [String; 4]| {
            let [a, b, c, d] = cells;
            let _ = writeln!(out, "  {name:<20} {a:>6} {b:>6} {c:>8} {d:>10}");
        };
        row("directory", ["pass", "fail", "skipped", "malformed"].map(String::from));
        let mut total = [0; 4];
        for (group, counts) in rows {
            row(group, counts.map(|n| n.to_string()));
            for (t, n) in total.iter_mut().zip(counts) {
                *t += n;
            }
        }
        row("total", total.map(|n| n.to_string()));
        out
    }
}

/// Put programs into `dir` that do nothing and report success with exhaustive coverage.
fn make_doubles(dir: &Path, names: &[String]) -> io::Result<()> {
    fs::create_dir_all(dir)?;
    for name in names {
        let path = dir.join(name);
        let result = r#"{"version":2,"status":"pass","coverage":"exhaustive"}"#;
        fs::write(&path, format!("#!/bin/sh\necho '{result}' > \"${{PUDDING_RESULT:-/dev/null}}\"\n"))?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(&path, fs::Permissions::from_mode(0o755))?;
        }
    }
    Ok(())
}

/// Copy files and directories, leaving out hidden ones such as an old receipt store.
fn copy_tree(from: &Path, to: &Path) -> io::Result<()> {
    fs::create_dir_all(to)?;
    for entry in fs::read_dir(from)? {
        let entry = entry?;
        let name = entry.file_name();
        if name.to_string_lossy().starts_with('.') {
            continue;
        }
        if entry.file_type()?.is_dir() {
            copy_tree(&entry.path(), &to.join(name))?;
        } else {
            fs::copy(entry.path(), to.join(name))?;
        }
    }
    Ok(())
}

/// A new directory, removed when dropped.
pub struct TempDir(PathBuf);

impl TempDir {
    pub fn new(label: &str) -> io::Result<TempDir> {
        static COUNT: AtomicU32 = AtomicU32::new(0);
        loop {
            let n = COUNT.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("pd-{label}-{}-{n}", std::process::id()));
            match fs::create_dir(&path) {
                // Left over from a killed process with the same number.
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
                Ok(()) => return Ok(TempDir(path)),
            }
        }
    }
    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::report::tests::full;

    #[test]
    fn expectations() {
        let text = "exit = 1\ngoals = 2\nflags = [\"--offline\"]\n[[claim]]\nid = \"A\"\nverdict = \"Violated\"\n[[receipt]]\nid = \"B\"\nstatus = \"stale\"\n";
        let e = Expectation::parse(text).unwrap();
        assert_eq!((e.exit, e.goals, e.flags.len()), (1, Some(2), 1));
        assert_eq!(e.claims, [("A".to_string(), "Violated".to_string())]);
        assert_eq!(e.receipts, [("B".to_string(), "stale".to_string())]);
        for (text, part) in [
            ("", "no `exit`"),
            ("exit = 7", "0 to 4"),
            ("exit = 0\nexits = 1", "unknown key `exits`"),
            ("exit = 0\ngoals = \"x\"", "goals"),
            ("exit = 0\n[claim]\nid = \"A\"", "[[claim]]"),
            ("exit = 0\n[[claim]]\nid = \"A\"", "needs text"),
            ("exit = 0\n[[claim]]\nid = \"A\"\nverdict = \"Fine\"", "unknown verdict"),
            ("exit = 0\nevidence_doubles = [\"../x\"]", "program names"),
            ("exit = ", ""),
        ] {
            let e = Expectation::parse(text).unwrap_err();
            assert!(e.contains(part), "{text:?}: {e}");
        }
    }

    fn ran(exit: i32, json: Json) -> Ran {
        Ran { exit: Some(exit), json: Some(json), stderr: String::new() }
    }

    #[test]
    fn comparison_reports_every_difference() {
        let good = "exit = 1\ngoals = 3\nassumptions = [\"Queue.start\"]\ncites = [\"Job.owner#given\"]\nstuck = [\"Dispatch.submit\"]\nno_success = [\"Gate.check\"]\nnot_applicable = [\"seeded\"]\n[[claim]]\nid = \"Queue.reset\"\nverdict = \"Conflicted\"\n[[receipt]]\nid = \"Queue.pop\"\nstatus = \"stale\"\n";
        let result = ran(1, full().to_json());
        assert_eq!(compare(&Expectation::parse(good).unwrap(), &result), Vec::<String>::new());

        let bad = "exit = 0\ngoals = 1\nassumptions = []\ncites = [\"X\"]\nstuck = [\"X\"]\nno_success = [\"X\"]\nnot_applicable = [\"X\"]\n[[claim]]\nid = \"X\"\nverdict = \"Satisfied\"\n[[claim]]\nid = \"Queue.start\"\nverdict = \"Satisfied\"\n[[receipt]]\nid = \"Queue.pop\"\nstatus = \"matched\"\n";
        let problems = compare(&Expectation::parse(bad).unwrap(), &result);
        assert_eq!(problems.len(), 10, "{problems:#?}");
    }

    /// Doubles, trust, the private copy, receipts of an earlier case and argument order, seen by a
    /// stand-in for `pudding` that logs its arguments beside the sources.
    #[cfg(unix)]
    #[test]
    fn full_level_prepares_the_run() {
        use std::os::unix::fs::PermissionsExt;
        let temp = TempDir::new("harness").unwrap();
        let repo = temp.path();
        let dir = repo.join("tests/decisions/one");
        fs::create_dir_all(&dir).unwrap();
        let write = |name: &str, text: &str| fs::write(dir.join(name), text).unwrap();
        write("a.pudding", "");
        write("b.pudding", "");
        write("a.toml", "exit = 0\nevidence_doubles = [\"pd-test-double\"]\n");
        write(
            "b.toml",
            "exit = 1\nroot = \"M\"\nflags = [\"--depth\", \"2\"]\nreceipts_from = \"a.toml\"\nevidence_doubles = [\"pd-test-double\"]\n",
        );
        // This one runs beside its sources, so the others must not copy its log.
        let two = repo.join("tests/decisions/two");
        fs::create_dir_all(&two).unwrap();
        fs::write(two.join("a.pudding"), "").unwrap();
        fs::write(two.join("c.toml"), "exit = 0\nentry = \"a.pudding\"\ncommand = [\"witness\", \"reach\", \"A.b\"]\n")
            .unwrap();
        write("d.toml", "exit = 0\n");
        let pd = repo.join("fake-pd");
        let script = r#"#!/bin/sh
echo "$*" >> log
echo '{"version":1}'
case "$(cat log)" in
"check a.pudding --json --trust-evidence") pd-test-double ;;
"check a.pudding --json --trust-evidence
check b.pudding --model M --depth 2 --json --trust-evidence") pd-test-double && exit 1 ;;
"witness reach A.b a.pudding --json") rm log ;;
*) exit 9 ;;
esac
"#;
        fs::write(&pd, script).unwrap();
        fs::set_permissions(&pd, fs::Permissions::from_mode(0o755)).unwrap();

        let summary = run_all(repo, &Harness::new(&pd, Level::Full)).unwrap();
        let outcomes: Vec<&Outcome> = summary.results.iter().map(|(_, _, o)| o).collect();
        let malformed = Outcome::Malformed("no source `d.pudding`".into());
        assert_eq!(outcomes, [&Outcome::Pass, &Outcome::Pass, &malformed, &Outcome::Pass]);
        assert!(!dir.join("log").exists(), "a case with doubles ran beside its sources");
        assert!(summary.failed());
        let table = summary.render(Level::Full);
        assert!(table.contains("MALFORMED tests/decisions/one/d.toml"), "{table}");
        assert!(table.contains("  tests/decisions           3      0        0          1"), "{table}");
    }

    #[test]
    fn an_unimplemented_command_fails() {
        let e = Expectation::parse("exit = 3\ngoals = 0").unwrap();
        let error = Json::obj([("message", "not implemented".into())]);
        assert!(!compare(&e, &ran(3, Json::obj([("version", 1.into()), ("error", error)]))).is_empty());
    }
}
