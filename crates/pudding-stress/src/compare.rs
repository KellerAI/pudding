//! One model through `pudding` and the reference interpreter, claim by claim.

use crate::run::{Output, Tools};
use crate::tree;
use pudding_util::Json;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Severity {
    Critical,
    High,
    Medium,
    Low,
}

impl Severity {
    pub fn name(self) -> &'static str {
        match self {
            Severity::Critical => "critical",
            Severity::High => "high",
            Severity::Medium => "medium",
            Severity::Low => "low",
        }
    }
}

/// A disagreement between two answers that should agree.
#[derive(Clone, Debug)]
pub struct Finding {
    pub severity: Severity,
    /// Stable name of the kind of disagreement; minimization keeps it.
    pub kind: String,
    pub claim: String,
    pub detail: String,
}

#[derive(Clone, Debug)]
pub struct Limits {
    pub scope: usize,
    pub steps: usize,
    /// Passed to `pudding` when set; otherwise it uses its defaults.
    pub pd_scope: Option<usize>,
    pub pd_steps: Option<usize>,
    pub work: usize,
    pub flags: Vec<String>,
    /// A named model to select.
    pub root: Option<String>,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits { scope: 2, steps: 2, pd_scope: None, pd_steps: None, work: 4_000_000, flags: vec![], root: None }
    }
}

#[derive(Default)]
pub struct Comparison {
    pub valid: bool,
    pub pd_ms: u64,
    pub oracle_ms: u64,
    /// Whether the interpreter answered and exhausted its bounds.
    pub oracle: Option<bool>,
    pub findings: Vec<Finding>,
    /// (verdict of pudding, answer of the interpreter) → claims.
    pub matrix: BTreeMap<(String, String), usize>,
    /// (limitation, answer of the interpreter) → unsupported claims.
    pub limits: BTreeMap<(String, String), usize>,
    /// (what pudding says about a method, answer of the interpreter) → methods.
    pub methods: BTreeMap<(String, String), usize>,
    pub verdicts: BTreeMap<String, String>,
    pub pd: Option<Output>,
    pub reference: Option<Output>,
}

pub fn text<'a>(j: &'a Json, key: &str) -> &'a str {
    j.get(key).and_then(Json::as_str).unwrap_or("")
}

pub fn list<'a>(j: &'a Json, key: &str) -> &'a [Json] {
    j.get(key).and_then(Json::as_array).unwrap_or(&[])
}

fn strings(j: &Json, key: &str) -> Vec<String> {
    list(j, key).iter().filter_map(Json::as_str).map(String::from).collect()
}

fn flag(j: &Json, key: &str) -> bool {
    j.get(key).and_then(Json::as_bool).unwrap_or(false)
}

/// The verdict of a method, claim or constraint, with the empty string for none.
pub fn verdicts(report: &Json) -> BTreeMap<String, String> {
    list(report, "claims").iter().map(|c| (text(c, "id").to_string(), text(c, "verdict").to_string())).collect()
}

/// Populations and length of a counterexample of `pudding`.
fn size(c: &Json) -> Option<(BTreeMap<String, usize>, usize)> {
    let x = c.get("counterexample").filter(|x| !x.is_null())?;
    let worlds = list(x, "worlds");
    let mut most: BTreeMap<String, usize> = BTreeMap::new();
    for w in worlds {
        let mut here: BTreeMap<String, usize> = BTreeMap::new();
        for o in list(w, "objects") {
            // The interpreter lets direct instances stand for these.
            let entity = text(o, "entity").trim_start_matches("unknown descendant of ");
            *here.entry(entity.to_string()).or_default() += 1;
        }
        here.into_iter().for_each(|(t, n)| {
            let m = most.entry(t).or_default();
            *m = n.max(*m);
        });
    }
    Some((most, worlds.len().saturating_sub(1)))
}

struct Oracle(Json);

impl Oracle {
    fn complete(&self) -> bool {
        self.0.get("bounds").is_some_and(|b| flag(b, "complete"))
    }
    fn goal(&self, id: &str) -> Option<&str> {
        list(&self.0, "claims").iter().find(|c| text(c, "id") == id).map(|c| text(c, "result"))
    }
    fn method(&self, path: &str) -> Option<&Json> {
        list(&self.0, "feasibility").iter().find(|m| text(m, "action") == path)
    }
    fn starts(&self) -> i64 {
        self.0.get("starts").and_then(Json::as_i64).unwrap_or(0)
    }
    fn undefined(&self) -> bool {
        !list(&self.0, "undefined").is_empty()
    }
}

/// Ask the interpreter again within other bounds.
fn again(t: &Tools, file: &str, work: &Path, l: &Limits, args: &[String]) -> Option<Oracle> {
    let budget = (l.work * 5).to_string();
    let mut all = vec![file, "--json", "--work", &budget];
    all.extend(args.iter().map(String::as_str));
    all.extend(l.flags.iter().map(String::as_str));
    all.extend(l.root.iter().flat_map(|r| ["--root", r.as_str()]));
    t.oracle(&all, work).json().map(Oracle)
}

/// The statement asks for an object of a type, and some admitted start has none.
fn starts_without(t: &Tools, file: &str, work: &Path, l: &Limits, statement: &str) -> bool {
    let words: Vec<String> = tree::tokens(statement).into_iter().map(|t| t.text).collect();
    let words: Vec<&str> = words.iter().map(String::as_str).collect();
    let [_, "for", "some", ty, "(", ..] = words[..] else { return false };
    let mut bounds = ["--scope", "2", "--steps", "0", "--no-feasibility"].map(String::from).to_vec();
    for n in tree::parse(&fs::read_to_string(work.join(file)).unwrap_or_default()) {
        let w: Vec<String> =
            tree::tokens(&n.line).into_iter().filter(|t| t.word && t.text != "abstract").map(|t| t.text).collect();
        if w.first().is_some_and(|w| w == "entity") && w[1..].iter().any(|x| x == ty) {
            bounds.extend(["--scope".to_string(), format!("{}=0", w[1])]);
        }
    }
    again(t, file, work, l, &bounds).is_some_and(|m| m.starts() > 0)
}

pub fn compare(t: &Tools, source: &str, work: &Path, l: &Limits) -> Comparison {
    let path = work.join("m.pudding");
    fs::write(&path, source).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    compare_file(t, "m.pudding", work, l)
}

pub fn compare_file(t: &Tools, file: &str, work: &Path, l: &Limits) -> Comparison {
    let mut out = Comparison::default();
    let mut args = vec!["check".to_string(), file.into()];
    args.extend(l.root.iter().flat_map(|r| ["--model".to_string(), r.clone()]));
    args.push("--json".into());
    for (name, n) in [("--scope", l.pd_scope), ("--steps", l.pd_steps)] {
        args.extend(n.map(|n| [name.to_string(), n.to_string()]).into_iter().flatten());
    }
    args.extend(l.flags.iter().cloned());
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let pd = t.pd(&args, work);
    out.pd_ms = pd.ms;
    let mut add = |severity, kind: &str, claim: &str, detail: String| {
        out.findings.push(Finding { severity, kind: kind.into(), claim: claim.into(), detail });
    };
    if let Some(why) = pd.failure() {
        let first = pd.stderr.lines().next().unwrap_or("").to_string();
        add(Severity::Medium, &format!("pd-{}", why.replace(' ', "-")), "", first);
        out.valid = true;
        out.pd = Some(pd);
        return out;
    }
    let Some(report) = pd.json().filter(|j| j.get("acceptance").is_some()) else {
        if !matches!(pd.code, Some(2)) {
            add(Severity::Medium, "pd-no-report", "", format!("exit {:?}: {}", pd.code, pd.stderr));
            out.valid = true;
            out.pd = Some(pd);
        }
        return out;
    };
    out.valid = true;
    out.verdicts = verdicts(&report);
    let (scope, steps, budget) = (l.scope.to_string(), l.steps.to_string(), l.work.to_string());
    let mut args = vec![file, "--json", "--scope", &scope, "--steps", &steps, "--work", &budget];
    args.extend(l.flags.iter().map(String::as_str));
    args.extend(l.root.iter().flat_map(|r| ["--root", r.as_str()]));
    let reference = t.oracle(&args, work);
    out.oracle_ms = reference.ms;
    let found = reference.json().map(Oracle);
    let none = Oracle(Json::Null);
    let o = found.as_ref().unwrap_or(&none);
    out.oracle = found.as_ref().map(Oracle::complete);
    if found.is_none() && !reference.timed_out {
        let first = reference.stderr.lines().next().unwrap_or("").to_string();
        // Refusing a scope that needs too many cells is a stated limit.
        let panicked = reference.stderr.contains("panicked");
        let (severity, kind) = match reference.code {
            _ if panicked => (Severity::Medium, "oracle-panic"),
            Some(2) => (Severity::Low, "oracle-refuses"),
            // Mostly the limit on memory.
            _ => (Severity::Low, "oracle-dies"),
        };
        add(severity, kind, "", first);
    }

    for c in list(&report, "claims") {
        let (id, kind, verdict) = (text(c, "id"), text(c, "kind"), text(c, "verdict"));
        let code = c.get("limitation").map_or("", |l| text(l, "code"));
        if matches!(code, "L-internal" | "L-replay") {
            let why = c.get("limitation").map_or("", |l| text(l, "text"));
            add(Severity::Medium, &format!("pd-{code}"), id, why.to_string());
        }
        if matches!(kind, "goal" | "given") {
            let word = match o.goal(id) {
                None => "none".to_string(),
                Some(w @ ("holds" | "no_witness")) if !o.complete() => format!("{w} (incomplete)"),
                Some(w) => w.to_string(),
            };
            *out.matrix.entry((verdict.into(), word.clone())).or_default() += 1;
            match (verdict, word.as_str()) {
                ("Satisfied", "counterexample") => {
                    add(Severity::Critical, "satisfied-refuted", id, "the interpreter shows a counterexample".into())
                }
                ("Satisfied", "undefined") => {
                    add(Severity::Low, "satisfied-undefined", id, "the goal has no value somewhere".into())
                }
                // Without objects of the type `for some T(x): …` is false, whatever histories exist.
                ("Satisfied", "no_witness" | "no_witness (incomplete)")
                    if starts_without(t, file, work, l, text(c, "statement")) =>
                {
                    add(
                        Severity::Critical,
                        "satisfied-on-empty",
                        id,
                        "an admitted start has no object of the type, so nothing can exist as the goal demands".into(),
                    );
                }
                ("Satisfied", "no_witness") => {
                    let more = again(
                        t,
                        file,
                        work,
                        l,
                        &["--scope".into(), "2".into(), "--steps".into(), "3".into(), "--no-feasibility".into()],
                    );
                    if more.as_ref().is_some_and(|m| m.complete() && m.goal(id) == Some("no_witness")) {
                        add(
                            Severity::High,
                            "satisfied-unwitnessed",
                            id,
                            "no witness within scope 2 and 3 steps".into(),
                        );
                    }
                }
                // With one object per type the search ends, and it may show why there is no witness.
                ("Satisfied", "no_witness (incomplete)") => {
                    let more = again(
                        t,
                        file,
                        work,
                        l,
                        &["--scope".into(), "1".into(), "--steps".into(), "4".into(), "--no-feasibility".into()],
                    );
                    if more.as_ref().is_some_and(|m| m.complete() && m.goal(id) == Some("no_witness")) {
                        add(
                            Severity::High,
                            "satisfied-unwitnessed-small",
                            id,
                            "no witness within scope 1 and 4 steps, and larger bounds were not searched completely"
                                .into(),
                        );
                    }
                }
                ("Violated", "holds" | "holds (incomplete)" | "witness" | "no_start") => {
                    let Some((objects, length)) = size(c) else {
                        add(Severity::Medium, "violated-without-history", id, "no counterexample in the report".into());
                        continue;
                    };
                    let mut bounds: Vec<String> =
                        ["--no-feasibility", "--scope", "1", "--steps"].map(String::from).to_vec();
                    bounds.push(length.to_string());
                    for (ty, n) in &objects {
                        bounds.extend(["--scope".to_string(), format!("{ty}={n}")]);
                    }
                    let shape = format!("{objects:?}, {length} steps");
                    match again(t, file, work, l, &bounds) {
                        Some(m) if m.goal(id) == Some("counterexample") => {}
                        Some(m) if m.complete() && matches!(m.goal(id), Some("holds" | "witness" | "no_start")) => {
                            // Unknown methods may do more than the interpreter's bounds allow.
                            bounds.extend(["--children", "3", "--depth", "3"].map(String::from));
                            match again(t, file, work, l, &bounds) {
                                Some(m) if m.goal(id) == Some("counterexample") => {}
                                Some(m) if m.complete() => add(
                                    Severity::Critical,
                                    "violated-holds",
                                    id,
                                    format!("the interpreter finds nothing with {shape}"),
                                ),
                                _ => add(
                                    Severity::Low,
                                    "violated-unconfirmed",
                                    id,
                                    format!("nothing with 2 children; undecided with 3; {shape}"),
                                ),
                            }
                        }
                        _ => add(
                            Severity::Low,
                            "violated-unconfirmed",
                            id,
                            format!("the interpreter could not decide {shape}"),
                        ),
                    }
                }
                ("Unsupported", w) => {
                    let why = match code {
                        "" if !list(c, "unestablished").is_empty() => "(depends on an unestablished goal)",
                        "" => "(none stated)",
                        c => c,
                    };
                    if why == "(none stated)" {
                        add(
                            Severity::Medium,
                            "unsupported-unexplained",
                            id,
                            "neither a limitation nor a dependency".into(),
                        );
                    }
                    *out.limits.entry((why.into(), w.into())).or_default() += 1;
                }
                _ => {}
            }
        }
        // Whether an override keeps the contract of its parent is no question to the interpreter.
        let infeasible =
            list(c, "judgments").iter().any(|j| text(j, "name") == "feasible" && text(j, "status") == "failed");
        if kind == "action" && verdict == "Conflicted" && infeasible {
            if let Some(m) = o.method(id) {
                let doubtful = |m: &Json| flag(m, "undecided") || flag(m, "scope_too_small");
                if m.get("stuck").is_some_and(Json::is_null)
                    && !doubtful(m)
                    && o.complete()
                    && !o.undefined()
                    && o.starts() > 0
                {
                    // The stuck input may need more room, or a longer history.
                    let tries = [
                        ["3", "--start-scope", "3", "--steps", "0"],
                        ["3", "--start-scope", "2", "--steps", "0"],
                        ["3", "--start-scope", "2", "--steps", "1"],
                        ["2", "--start-scope", "2", "--steps", "3"],
                    ];
                    let mut decided = true;
                    let mut stuck = false;
                    for x in tries {
                        let mut args = vec!["--scope".to_string()];
                        args.extend(x.map(String::from));
                        match again(t, file, work, l, &args)
                            .as_ref()
                            .and_then(|o| o.method(id).map(|m| (o.complete(), m.clone())))
                        {
                            Some((complete, m)) => {
                                stuck |= m.get("stuck").is_some_and(|s| !s.is_null());
                                decided &= complete && !doubtful(&m);
                            }
                            None => decided = false,
                        }
                    }
                    if !stuck {
                        let (s, k) = if decided {
                            (Severity::High, "conflicted-feasible")
                        } else {
                            (Severity::Low, "conflicted-unconfirmed")
                        };
                        let detail =
                            report.get("checks").and_then(|c| c.get("feasibility")).map_or("", |f| text(f, "detail"));
                        add(s, k, id, detail.to_string());
                    }
                }
            }
        }
    }

    let empty = Json::Null;
    let checks = report.get("checks").unwrap_or(&empty);
    let status = |k: &str| checks.get(k).map_or("", |c| text(c, "status"));
    if let Some(o) = &found {
        let stuck = strings(checks, "stuck");
        for m in list(&o.0, "feasibility") {
            let id = text(m, "action");
            let is_stuck = m.get("stuck").is_some_and(|s| !s.is_null());
            let says = match status("feasibility") {
                _ if out.verdicts.get(id).is_some_and(|v| v == "Conflicted") => "conflicted",
                _ if stuck.iter().any(|s| s == id) => "can get stuck",
                "passed" => "passed",
                // The text is all there is about a method that is neither.
                _ if text(checks.get("feasibility").unwrap_or(&empty), "detail").contains(id) => "inconclusive",
                _ => "not said",
            };
            let finds = match is_stuck {
                true => "stuck",
                false if flag(m, "undecided") || flag(m, "scope_too_small") => "undecided",
                false => "finishes",
            };
            *out.methods.entry((says.into(), finds.into())).or_default() += 1;
            if is_stuck && status("feasibility") == "passed" && !stuck.iter().any(|s| s == id) {
                add(
                    Severity::High,
                    "feasible-stuck",
                    id,
                    "feasibility passed, but the interpreter shows a stuck input".into(),
                );
            }
            if is_stuck && strings(checks, "feasibility_proved").iter().any(|s| s == id) {
                add(
                    Severity::Critical,
                    "proved-stuck",
                    id,
                    "it is proved that the action can always finish, but the interpreter shows a stuck input".into(),
                );
            }
            if flag(m, "succeeds") && strings(checks, "no_success").iter().any(|s| s == id) {
                add(
                    Severity::High,
                    "no-success-succeeds",
                    id,
                    "reported without a successful invocation, but one exists".into(),
                );
            }
        }
        if status("consistency") == "failed" && o.starts() > 0 {
            add(Severity::High, "inconsistent-start", "", "consistency failed, but an admitted start exists".into());
        }
        if status("consistency") == "passed" && o.starts() == 0 && o.complete() {
            let more = again(t, file, work, l, &["--scope", "3", "--steps", "0", "--no-feasibility"].map(String::from));
            if more.is_some_and(|m| m.complete() && m.starts() == 0) {
                add(
                    Severity::High,
                    "consistent-no-start",
                    "",
                    "consistency passed, but no start exists in scope 3".into(),
                );
            }
        }
    }
    out.pd = Some(pd);
    out.reference = Some(reference);
    out
}

/// Shrink a model while `keeps` holds: drop declarations and clauses, then simplify formulas.
pub fn minimize(source: &str, keeps: &mut dyn FnMut(&str) -> bool, budget: usize) -> String {
    let mut nodes = tree::parse(source);
    let mut left = budget;
    let mut test = |nodes: &[tree::Node]| {
        if left == 0 {
            return false;
        }
        left -= 1;
        keeps(&tree::print(nodes))
    };
    loop {
        let before = nodes.clone();
        // Later nodes first: their removal does not move the paths of earlier ones.
        for p in tree::paths(&nodes).into_iter().rev() {
            let mut tries = vec![];
            let mut without = nodes.clone();
            let (list, i) = tree::siblings(&mut without, &p);
            let node = list.remove(i);
            tries.push(without.clone());
            if list_len(&without, &p) == 0 && p.len() > 1 {
                let mut passed = nodes.clone();
                let (list, i) = tree::siblings(&mut passed, &p);
                list[i] = tree::Node::leaf("pass");
                tries.push(passed);
            }
            if !node.children.is_empty() {
                let mut hollow = nodes.clone();
                let (list, i) = tree::siblings(&mut hollow, &p);
                list[i].children = vec![tree::Node::leaf("pass")];
                tries.push(hollow);
            }
            for line in smaller_lines(&node.line) {
                let mut changed = nodes.clone();
                let (list, i) = tree::siblings(&mut changed, &p);
                list[i].line = line;
                tries.push(changed);
            }
            if let Some(better) = tries.into_iter().find(|t| *t != nodes && test(t)) {
                nodes = better;
            }
        }
        if nodes == before {
            return tree::print(&nodes);
        }
    }
}

fn list_len(nodes: &[tree::Node], path: &[usize]) -> usize {
    let mut nodes = nodes.to_vec();
    tree::siblings(&mut nodes, path).0.len()
}

/// Shorter lines: a bracketed operation by one of its sides, a list without one item.
fn smaller_lines(line: &str) -> Vec<String> {
    let t = tree::tokens(line);
    let mut out: Vec<String> = vec![];
    let mut stack = vec![];
    let cut = |a: usize, b: usize, with: &str| format!("{}{with}{}", &line[..a], &line[b..]).trim_end().to_string();
    let operator = |s: &str| matches!(s, "and" | "or" | "if" | "=" | "!=");
    for (i, x) in t.iter().enumerate() {
        match x.text.as_str() {
            "(" => stack.push(i),
            ")" => {
                let Some(open) = stack.pop() else { continue };
                let mut depth = 0;
                for y in &t[open + 1..i] {
                    match y.text.as_str() {
                        "(" => depth += 1,
                        ")" => depth -= 1,
                        "," if depth == 0 => {
                            out.push(cut(t[open].end, y.end, ""));
                            out.push(cut(y.start, x.start, ""));
                        }
                        s if depth == 0 && operator(s) => {
                            out.push(cut(t[open].start, x.end, line[t[open].end..y.start].trim()));
                            out.push(cut(t[open].start, x.end, line[y.end..x.start].trim()));
                        }
                        _ => {}
                    }
                }
            }
            "!" => out.push(cut(x.start, x.end, "")),
            // The part of a clause after a top-level word.
            "if" | "while" | "otherwise" | "and" | "or" | "," if stack.is_empty() => {
                out.push(line[..x.start].trim_end().to_string());
                if let Some(d) = t.iter().find(|y| y.text == ":=") {
                    out.push(cut(d.end, x.end, ""));
                }
            }
            "private" | "guarded" | "fallible" => out.push(cut(x.start, (x.end + 1).min(line.len()), "")),
            _ => {}
        }
    }
    out.sort_by_key(String::len);
    out
}
