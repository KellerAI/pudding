//! Changes to a model with a known effect on its verdicts.

use crate::cases::Case;
use crate::compare::{list, minimize, text, Finding, Severity};
use crate::differential::PATIENCE;
use crate::rng::Rng;
use crate::run::{parallel, Output, Tools};
use crate::tree::{self, Node};
use crate::Settings;
use pudding_util::Json;
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::Path;
use std::time::Instant;

/// Verdicts by clause text, since ordinals of anonymous clauses move.
type Answers = BTreeMap<String, Vec<String>>;

/// What one run said.
struct Run {
    answers: Answers,
    /// Claims whose verdict is due to the solver giving up.
    gave_up: bool,
    json: Json,
}

pub const TRANSFORMS: &[&str] = &[
    "rename",
    "reorder",
    "fmt",
    "unrelated-entity",
    "unrelated-action",
    "unrelated-attribute",
    "split",
    "seed",
    "scope",
    "steps",
    "unlisted-source",
    "without",
];

#[derive(Default)]
pub struct Tally {
    pub applied: BTreeMap<&'static str, usize>,
    pub skipped: BTreeMap<&'static str, usize>,
    pub findings: Vec<(String, String, Finding)>,
    pub runs: usize,
}

fn run(t: &Tools, dir: &Path, file: &str, c: &Case, extra: &[&str]) -> Output {
    let mut args = vec!["check", file];
    args.extend(c.root.iter().flat_map(|r| ["--model", r.as_str()]));
    args.push("--json");
    args.extend(c.flags.iter().map(String::as_str));
    args.extend(extra);
    t.pd(&args, dir)
}

fn without_ordinal(id: &str) -> String {
    match (id.rfind('['), id.ends_with(']')) {
        (Some(i), true) => id[..i].to_string(),
        _ => id.to_string(),
    }
}

fn read(o: &Output, map: &dyn Fn(&str) -> String) -> Option<Run> {
    let json = o.json().filter(|j| j.get("acceptance").is_some())?;
    let mut answers = Answers::new();
    let mut gave_up = false;
    for c in list(&json, "claims") {
        let key = format!("{} | {}", map(&without_ordinal(text(c, "id"))), map(text(c, "statement")));
        answers.entry(key).or_default().push(text(c, "verdict").to_string());
        let code = c.get("limitation").map_or("", |l| text(l, "code"));
        gave_up |= code == "L-solver";
    }
    let empty = Json::Null;
    let checks = json.get("checks").unwrap_or(&empty);
    for k in ["consistency", "feasibility", "dependencies"] {
        let check = checks.get(k);
        gave_up |= check.is_some_and(|c| text(c, "detail").contains("L-solver"));
        answers.insert(format!("check {k}"), vec![check.map_or("", |c| text(c, "status")).to_string()]);
    }
    for k in ["stuck", "no_success"] {
        for m in list(checks, k).iter().filter_map(Json::as_str) {
            answers.insert(format!("{k} {}", map(m)), vec!["listed".into()]);
        }
    }
    answers.values_mut().for_each(|v| v.sort());
    Some(Run { answers, gave_up, json })
}

/// Decided answers that contradict each other are worse than one that got lost.
fn differ(base: &Run, other: &Run, what: &str, growth: bool) -> Vec<Finding> {
    let mut out = vec![];
    let none = vec![];
    let keys: std::collections::BTreeSet<&String> = base.answers.keys().chain(other.answers.keys()).collect();
    for k in keys {
        let (a, b) = (base.answers.get(k).unwrap_or(&none), other.answers.get(k).unwrap_or(&none));
        if a == b {
            continue;
        }
        let decided = |v: &Vec<String>| {
            v.iter()
                .any(|x| matches!(x.as_str(), "Satisfied" | "Violated" | "Conflicted" | "passed" | "failed" | "listed"))
        };
        let open = |v: &Vec<String>| v.iter().any(|x| matches!(x.as_str(), "Unsupported" | "inconclusive" | "not_run"));
        // A larger search may decide more.
        if growth && (open(a) || a.is_empty()) {
            continue;
        }
        // A method is listed only while it is in conflict. That it became feasible shows in the check.
        let faded = [a, b].iter().any(|v| v.is_empty()) && [a, b].iter().any(|v| v.iter().all(|x| x == "Conflicted"));
        let contradiction = !faded
            && (decided(a) && decided(b) && !open(a) && !open(b)
                || a.len() != b.len() && !k.starts_with("stuck") && !k.starts_with("no_success"));
        let severity = match () {
            _ if base.gave_up || other.gave_up => Severity::Low,
            _ if contradiction => Severity::Critical,
            _ if what == "seed" => Severity::High,
            _ => Severity::Medium,
        };
        let kind = format!(
            "{what}-{}",
            if severity == Severity::Low {
                "timeout"
            } else if contradiction {
                "flip"
            } else {
                "unstable"
            }
        );
        out.push(Finding {
            severity,
            kind,
            claim: k.clone(),
            detail: format!("{} became {}", a.join(","), b.join(",")),
        });
    }
    out
}

// ---- Transformations of single files ----

fn renaming(nodes: &[Node], r: &mut Rng) -> HashMap<String, String> {
    let mut map = HashMap::new();
    tree::walk(
        nodes,
        &mut |n, _| {
            for t in tree::tokens(&n.line).into_iter().filter(|t| t.word && !tree::KEYWORDS.contains(&t.text.as_str()))
            {
                let next = map.len();
                map.entry(t.text)
                    .or_insert_with(|| format!("{}{next}", *r.pick(&["zeta", "Alpha", "mu", "Kappa", "b", "Y"])));
            }
        },
        &mut vec![],
    );
    map
}

fn apply(nodes: &[Node], to: &HashMap<String, String>) -> Vec<Node> {
    nodes
        .iter()
        .map(|n| Node::new(tree::rename(&n.line, &mut |w| to.get(w).cloned()), apply(&n.children, to)))
        .collect()
}

fn reorder(nodes: &[Node], r: &mut Rng, is_body: bool) -> Vec<Node> {
    let mut out: Vec<Node> =
        nodes.iter().map(|n| Node::new(n.line.clone(), reorder(&n.children, r, n.is_body()))).collect();
    if is_body {
        let (mut notes, mut rest): (Vec<Node>, Vec<Node>) = out.into_iter().partition(|n| n.line.starts_with("::"));
        r.shuffle(&mut rest);
        rest.append(&mut notes);
        out = rest;
    }
    out
}

fn contains(source: &str, word: &str) -> bool {
    source.lines().any(|l| tree::tokens(l).iter().any(|t| t.text == word))
}

/// Ordinary entities at the top level or in models, by path, that are not sealed as a group.
fn entities(nodes: &[Node]) -> Vec<Vec<usize>> {
    let head = |l: &str| {
        let words: Vec<String> = tree::tokens(l).into_iter().map(|t| t.text).collect();
        words.iter().find(|w| !matches!(w.as_str(), "private" | "guarded" | "abstract")).is_some_and(|w| w == "entity")
    };
    let mut out = vec![];
    tree::walk(
        nodes,
        &mut |n, p| {
            if head(&n.line) && n.line.ends_with(':') {
                out.push(p.to_vec())
            }
        },
        &mut vec![],
    );
    out
}

fn add_member(nodes: &[Node], r: &mut Rng, member: Node) -> Option<Vec<Node>> {
    let mut out = nodes.to_vec();
    // The names of an entity and its parent, and whether it closes its method list.
    let read = |p: &Vec<usize>| {
        let e = tree::get(nodes, p);
        let names: Vec<String> = tree::tokens(&e.line)
            .into_iter()
            .map(|t| t.text)
            .filter(|t| t.starts_with(char::is_alphabetic))
            .skip_while(|t| t != "entity")
            .skip(1)
            .collect();
        let sealed =
            e.children.iter().any(|c| c.line.starts_with("closed action") || c.line.starts_with("closes action"));
        (names.first().cloned(), names.get(1).cloned(), sealed)
    };
    let known: Vec<_> = entities(nodes).iter().map(read).collect();
    let open = |p: &Vec<usize>| {
        let mut at = Some(read(p));
        for _ in 0..=known.len() {
            match at {
                Some((_, _, true)) => return false,
                Some((_, parent @ Some(_), _)) => at = known.iter().find(|k| k.0 == parent).cloned(),
                _ => break,
            }
        }
        true
    };
    let all: Vec<Vec<usize>> = entities(nodes).into_iter().filter(open).collect();
    if all.is_empty() {
        return None;
    }
    let p = r.pick(&all).clone();
    let (list, i) = tree::siblings(&mut out, &p);
    list[i].children.retain(|c| c.line != "pass");
    list[i].children.insert(0, member);
    Some(out)
}

/// Inventories of changes with their owner: (path of the entity, attribute with `~`, its arity).
fn inventories(nodes: &[Node]) -> Vec<(Vec<usize>, String, usize)> {
    let mut out = vec![];
    for p in entities(nodes) {
        let e = tree::get(nodes, &p);
        let name =
            tree::tokens(&e.line).into_iter().map(|t| t.text).skip_while(|t| t != "entity").nth(1).unwrap_or_default();
        for c in e.children.iter().filter(|c| c.line.starts_with(&format!("closed * changes {name}.~"))) {
            let t: Vec<String> = tree::tokens(&c.line).into_iter().map(|t| t.text).collect();
            if let Some(i) = t.iter().position(|x| x == "~") {
                let open = t.iter().filter(|x| *x == "*").count() - 1;
                out.push((p.clone(), t[i + 1].clone(), open));
            }
        }
    }
    out
}

/// A tree and how its names read in terms of the original.
type Variant = (Vec<Node>, HashMap<String, String>);

fn transform(name: &str, nodes: &[Node], source: &str, r: &mut Rng) -> Option<Variant> {
    let plain = |n: Vec<Node>| Some((n, HashMap::new()));
    match name {
        "rename" => {
            let to = renaming(nodes, r);
            let back = to.iter().map(|(a, b)| (b.clone(), a.clone())).collect();
            Some((apply(nodes, &to), back))
        }
        "reorder" => plain(reorder(nodes, r, true)),
        // `empty` is about all ordinary objects, so another type matters there.
        "unrelated-entity" if !contains(source, "empty") => {
            let mut out = nodes.to_vec();
            out.push(Node::new(
                "entity Unrelated:",
                vec![
                    Node::leaf("attribute ~unrelatedFlag(self) := opaque \"Unrelated\""),
                    Node::leaf("closes action *"),
                ],
            ));
            plain(out)
        }
        "unrelated-action" if !source.contains("for all action") => {
            plain(add_member(nodes, r, Node::new("action unrelatedStep():", vec![Node::leaf("changes nothing")]))?)
        }
        "unrelated-attribute" => {
            plain(add_member(nodes, r, Node::leaf("attribute ~unrelatedFlag(self) := opaque \"Unrelated\""))?)
        }
        _ => None,
    }
}

// ---- Campaign ----

fn write(dir: &Path, name: &str, source: &str) {
    fs::write(dir.join(name), source).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
}

/// Compare one transformed source with the original.
fn check_variant(t: &Tools, c: &Case, name: &str, source: &str, seed: u64, dir: &Path) -> Option<Vec<Finding>> {
    let same = |s: &str| s.to_string();
    let nodes = tree::parse(source);
    let mut r = Rng::new(seed);
    write(dir, "m.pudding", source);
    let base = read(&run(t, dir, "m.pudding", c, &[]), &same)?;
    if name == "fmt" {
        write(dir, "f.pudding", source);
        let f = t.pd(&["fmt", "f.pudding"], dir);
        if f.code != Some(0) {
            return Some(vec![finding(Severity::Medium, "fmt-fails", f.stderr)]);
        }
        return Some(against(t, c, &base, dir, "f.pudding", name, &same));
    }
    if name == "split" {
        return split(t, c, &nodes, dir);
    }
    let (variant, back) = transform(name, &nodes, source, &mut r)?;
    write(dir, "v.pudding", &tree::print(&variant));
    let map = move |s: &str| tree::rename(s, &mut |w| back.get(w).cloned());
    Some(against(t, c, &base, dir, "v.pudding", name, &map))
}

fn finding(severity: Severity, kind: &str, detail: String) -> Finding {
    Finding { severity, kind: kind.into(), claim: String::new(), detail }
}

fn against(
    t: &Tools,
    c: &Case,
    base: &Run,
    dir: &Path,
    file: &str,
    name: &str,
    map: &dyn Fn(&str) -> String,
) -> Vec<Finding> {
    let o = run(t, dir, file, c, &[]);
    match read(&o, map) {
        Some(v) => differ(base, &v, name, false),
        None => vec![finding(Severity::Medium, &format!("{name}-rejected"), first_error(&o))],
    }
}

fn first_error(o: &Output) -> String {
    let from_json = o
        .json()
        .and_then(|j| list(&j, "diagnostics").first().map(|d| format!("{} {}", text(d, "code"), text(d, "message"))));
    from_json
        .unwrap_or_else(|| o.failure().unwrap_or_else(|| o.stderr.lines().next().unwrap_or("no output").to_string()))
}

/// The declarations in a model of the same file, and in one imported under two aliases.
fn split(t: &Tools, c: &Case, nodes: &[Node], dir: &Path) -> Option<Vec<Finding>> {
    let wrapped = vec![Node::new("model Wrapper:", nodes.to_vec())];
    write(dir, "one.pudding", &tree::print(&wrapped));
    let map = |s: &str| {
        s.replace("library.Wrapper.", "")
            .replace("Wrapper.", "")
            .replace("one.", "")
            .replace("first_alias.", "")
            .replace("other.", "")
    };
    // Some declarations belong to a file root and cannot move into a model.
    let base = read(&run(t, dir, "one.pudding", c, &[]), &map)?;
    write(dir, "library.pudding", &tree::print(&wrapped));
    let mut out = vec![];
    for alias in ["first_alias", "other"] {
        write(dir, "two.pudding", &format!("imports library as {alias}\nincludes {alias}.Wrapper\n"));
        out.extend(against(t, c, &base, dir, "two.pudding", "split", &map));
    }
    Some(out)
}

/// Other seeds and larger bounds, on the sources where they are.
fn options(t: &Tools, c: &Case, dir: &Path, base: &Run, tally: &mut Tally, only: Option<&str>) {
    let same = |s: &str| s.to_string();
    let runs: &[(&'static str, &[&str])] = &[
        ("seed", &["--seed", "1"]),
        ("seed", &["--seed", "77"]),
        ("seed", &["--seed", "123456"]),
        ("scope", &["--scope", "4"]),
        ("steps", &["--steps", "4"]),
    ];
    for (name, flags) in runs.iter().filter(|r| only.is_none_or(|o| o == r.0)) {
        let o = run(t, dir, &c.entry, c, flags);
        tally.runs += 1;
        *tally.applied.entry(name).or_default() += 1;
        let found = match read(&o, &same) {
            Some(v) => differ(base, &v, name, *name != "seed"),
            None => vec![finding(Severity::Medium, &format!("{name}-no-report"), first_error(&o))],
        };
        tally.findings.extend(found.into_iter().map(|f| (c.name.clone(), flags.join(" "), f)));
    }
}

/// Withdraw every support of every proof; a claim that stays proved must not cite it.
fn withdraw(t: &Tools, c: &Case, dir: &Path, base: &Run, tally: &mut Tally, limit: usize) {
    let mut ids: Vec<String> = list(&base.json, "claims")
        .iter()
        .filter(|c| text(c, "verdict") == "Satisfied")
        .flat_map(|c| list(c, "supports"))
        .filter_map(Json::as_str)
        .map(String::from)
        .collect();
    ids.sort();
    ids.dedup();
    ids.truncate(limit);
    for id in ids {
        let o = run(t, dir, &c.entry, c, &["--without", &id]);
        tally.runs += 1;
        *tally.applied.entry("without").or_default() += 1;
        let mut found = vec![];
        let Some(v) = read(&o, &|s: &str| s.to_string()) else {
            found.push(finding(Severity::Medium, "without-no-report", first_error(&o)));
            tally.findings.extend(found.into_iter().map(|f| (c.name.clone(), format!("--without {id}"), f)));
            continue;
        };
        for k in list(&v.json, "claims").iter().filter(|k| text(k, "verdict") == "Satisfied") {
            if list(k, "supports").iter().any(|s| s.as_str() == Some(&id)) {
                let f = Finding {
                    severity: Severity::Critical,
                    kind: "without-still-cited".into(),
                    claim: text(k, "id").into(),
                    detail: format!("still rests on {id}"),
                };
                found.push(f);
            }
        }
        // Removing a premise cannot refute less, except by admitting an execution of a method.
        for k in list(&base.json, "claims").iter().filter(|k| text(k, "verdict") == "Violated") {
            let now = list(&v.json, "claims")
                .iter()
                .find(|n| text(n, "id") == text(k, "id"))
                .map_or("", |n| text(n, "verdict"));
            if now == "Satisfied" {
                let f = Finding {
                    severity: Severity::High,
                    kind: "without-proves-more".into(),
                    claim: text(k, "id").into(),
                    detail: format!("Violated became Satisfied without {id}"),
                };
                found.push(f);
            }
        }
        tally.findings.extend(found.into_iter().map(|f| (c.name.clone(), format!("--without {id}"), f)));
    }
}

/// Add a source of change that an inventory does not list. A proof that used the inventory must
/// still say so, and must be gone when the inventory is opened.
fn unlisted_source(t: &Tools, c: &Case, source: &str, base: &Run, dir: &Path, tally: &mut Tally) {
    let nodes = tree::parse(source);
    for (p, attribute, arity) in inventories(&nodes) {
        let mut changed = nodes.clone();
        let (list_, i) = tree::siblings(&mut changed, &p);
        let e = &mut list_[i];
        if e.children.iter().any(|c| c.line.starts_with("closed action")) {
            *tally.skipped.entry("unlisted-source").or_default() += 1;
            continue;
        }
        let location = format!("self.~{attribute}({})", vec!["*"; arity].join(", "));
        e.children.push(Node::new("action unlistedSource():", vec![Node::leaf(format!("changes only {location}"))]));
        write(dir, "v.pudding", &tree::print(&changed));
        let marker = format!("~{attribute}");
        let bare = attribute.clone();
        let cites = |k: &Json| {
            list(k, "supports")
                .iter()
                .filter_map(Json::as_str)
                .any(|s| s.contains("changes") && (s.contains(&marker) || s.contains(&bare)) || s.contains("closed"))
        };
        let same = |s: &str| s.to_string();
        let (closed, open) = (run(t, dir, "v.pudding", c, &[]), run(t, dir, "v.pudding", c, &["--open-inventories"]));
        tally.runs += 2;
        let (Some(closed), Some(open)) = (read(&closed, &same), read(&open, &same)) else {
            *tally.skipped.entry("unlisted-source").or_default() += 1;
            continue;
        };
        *tally.applied.entry("unlisted-source").or_default() += 1;
        let proved = |r: &Run, id: &str| {
            list(&r.json, "claims").iter().find(|k| text(k, "id") == id && text(k, "verdict") == "Satisfied").cloned()
        };
        for k in list(&base.json, "claims").iter().filter(|k| text(k, "verdict") == "Satisfied" && cites(k)) {
            let id = text(k, "id");
            let survivor = proved(&closed, id);
            let still_open = proved(&open, id);
            if survivor.as_ref().is_some_and(|k| !cites(k)) && still_open.is_none() {
                let f = Finding {
                    severity: Severity::Critical,
                    kind: "unlisted-source-silent".into(),
                    claim: id.into(),
                    detail: format!("proved without citing the inventory of {attribute}, but not without it"),
                };
                tally.findings.push((c.name.clone(), format!("writer of {attribute}"), f));
            }
            if still_open.as_ref().is_some_and(cites) {
                let f = Finding {
                    severity: Severity::Critical,
                    kind: "open-inventory-cited".into(),
                    claim: id.into(),
                    detail: "an opened inventory supports a proof".into(),
                };
                tally.findings.push((c.name.clone(), format!("writer of {attribute}"), f));
            }
        }
    }
}

fn examine(t: &Tools, c: &Case, seed: u64, dir: &Path, only: Option<&str>) -> Tally {
    let mut tally = Tally::default();
    let wanted = |n: &str| only.is_none_or(|o| o == n);
    let home = c.dir.clone().unwrap_or_else(|| dir.to_path_buf());
    if c.dir.is_none() {
        write(dir, &c.entry, &c.source);
    }
    let same = |s: &str| s.to_string();
    // Running among the sources would leave the output files of the runner there.
    let at_home = Case { entry: home.join(&c.entry).display().to_string(), ..c.clone() };
    let first = run(t, dir, &at_home.entry, &at_home, &[]);
    tally.runs += 1;
    let Some(base) = read(&first, &same) else {
        if let Some(why) = first.failure() {
            tally.findings.push((c.name.clone(), String::new(), finding(Severity::Medium, "no-report", why)));
        }
        return tally;
    };
    options(t, &at_home, dir, &base, &mut tally, only);
    let observed = c.has_flag("--world") || c.has_flag("--start");
    if wanted("without") {
        withdraw(t, &at_home, dir, &base, &mut tally, 12);
    }
    let source_only = c.single() && c.root.is_none() && !observed && !c.has_flag("--without");
    for name in TRANSFORMS.iter().filter(|n| wanted(n)) {
        if matches!(*name, "seed" | "scope" | "steps" | "without") {
            continue;
        }
        if !source_only {
            *tally.skipped.entry(name).or_default() += 1;
            continue;
        }
        if *name == "unlisted-source" {
            unlisted_source(t, c, &c.source, &base, dir, &mut tally);
            continue;
        }
        tally.runs += 2;
        match check_variant(t, c, name, &c.source, seed, dir) {
            Some(f) => {
                *tally.applied.entry(name).or_default() += 1;
                tally.findings.extend(f.into_iter().map(|f| (c.name.clone(), name.to_string(), f)));
            }
            None => *tally.skipped.entry(name).or_default() += 1,
        }
    }
    tally
}

pub fn campaign(t: &Tools, s: &Settings, cases: &[Case], seed: u64, only: Option<&str>) -> Tally {
    let mut total = Tally::default();
    for x in parallel(cases, s.jobs, &s.work, |c, dir| examine(t, c, seed, dir, only)) {
        x.applied.into_iter().for_each(|(k, n)| *total.applied.entry(k).or_default() += n);
        x.skipped.into_iter().for_each(|(k, n)| *total.skipped.entry(k).or_default() += n);
        total.findings.extend(x.findings);
        total.runs += x.runs;
    }
    total
}

/// Whether a transformation still changes a verdict in the same way.
fn persists(t: &Tools, c: &Case, source: &str, change: &str, kind: &str, seed: u64, dir: &Path) -> bool {
    let c = Case { source: source.to_string(), dir: None, entry: "m.pudding".into(), ..c.clone() };
    write(dir, "m.pudding", source);
    if t.pd(&["check", "--syntax-only", "m.pudding"], dir).code != Some(0) {
        return false;
    }
    let what = kind.split("-flip").next().and_then(|k| k.split("-unstable").next()).unwrap_or(kind);
    let name = TRANSFORMS.iter().find(|n| **n == what || **n == change).copied();
    let only = match name {
        Some(n) => n,
        None if kind.starts_with("without") => "without",
        None => "unlisted-source",
    };
    examine(t, &c, seed, dir, Some(only)).findings.iter().any(|f| f.2.kind == kind)
}

/// Shrink and save up to `each` models per kind.
pub fn save(t: &Tools, s: &Settings, cases: &[Case], tally: &Tally, seed: u64, dir: &Path, each: usize) -> usize {
    let mut taken: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut work = vec![];
    for (name, change, f) in &tally.findings {
        let Some(c) = cases.iter().find(|c| c.name == *name) else { continue };
        let seen = taken.entry(&f.kind).or_default();
        if f.severity < Severity::Low && seen.len() < each && !seen.contains(&name.as_str()) {
            seen.push(name);
            work.push((c, change, f));
        }
    }
    parallel(&work, s.jobs, &s.work, |(c, change, f), tmp| {
        let started = Instant::now();
        let movable = c.single() && c.root.is_none() && !c.has_flag("--world") && !c.has_flag("--start");
        let small = if movable {
            minimize(
                &c.source,
                &mut |x| started.elapsed() < PATIENCE && persists(t, c, x, change, &f.kind, seed, tmp),
                s.budget,
            )
        } else {
            c.source.clone()
        };
        let label: String = c.name.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '-' }).collect();
        let place = dir.join(format!("{}-{label}", f.kind));
        fs::create_dir_all(&place).unwrap_or_else(|e| panic!("{}: {e}", place.display()));
        write(&place, "model.pudding", &small);
        write(tmp, "m.pudding", &small);
        let now = Case { entry: "m.pudding".into(), dir: None, source: small.clone(), ..(*c).clone() };
        write(&place, "pd.json", &run(t, tmp, "m.pudding", &now, &[]).stdout);
        let nodes = tree::parse(&small);
        if let Some((v, _)) = transform(change, &nodes, &small, &mut Rng::new(seed)) {
            write(&place, "variant.pudding", &tree::print(&v));
            write(tmp, "v.pudding", &tree::print(&v));
            write(&place, "variant.pd.json", &run(t, tmp, "v.pudding", &now, &[]).stdout);
        } else if change.starts_with("--") {
            let extra: Vec<&str> = change.split(' ').collect();
            write(&place, "variant.pd.json", &run(t, tmp, "m.pudding", &now, &extra).stdout);
        }
        let about = Json::obj([
            ("kind", Json::from(f.kind.as_str())),
            ("severity", f.severity.name().into()),
            ("claim", f.claim.as_str().into()),
            ("detail", f.detail.as_str().into()),
            ("change", change.as_str().into()),
            ("origin", c.name.as_str().into()),
        ]);
        write(&place, "finding.json", &(about.to_pretty() + "\n"));
    })
    .len()
}

pub fn summary(tally: &Tally, cases: usize, seconds: f64) -> Json {
    let counts = |m: &BTreeMap<&'static str, usize>| Json::obj(m.iter().map(|(k, n)| (*k, Json::from(*n as i64))));
    let mut kinds: BTreeMap<String, i64> = BTreeMap::new();
    tally
        .findings
        .iter()
        .for_each(|(_, _, f)| *kinds.entry(format!("{}: {}", f.severity.name(), f.kind)).or_default() += 1);
    let row = |(name, change, f): &(String, String, Finding)| {
        Json::obj([
            ("case", Json::from(name.as_str())),
            ("change", change.as_str().into()),
            ("severity", f.severity.name().into()),
            ("kind", f.kind.as_str().into()),
            ("claim", f.claim.as_str().into()),
            ("detail", f.detail.as_str().into()),
        ])
    };
    Json::obj([
        ("cases", Json::from(cases as i64)),
        ("runs", Json::from(tally.runs as i64)),
        ("seconds", Json::from(seconds as i64)),
        ("applied", counts(&tally.applied)),
        ("skipped", counts(&tally.skipped)),
        ("kinds", Json::obj(kinds.into_iter().map(|(k, n)| (k, Json::from(n))))),
        ("findings", Json::arr(tally.findings.iter().map(row))),
    ])
}
