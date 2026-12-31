//! One change at a time to a known model, through both tools.

use crate::cases::Case;
use crate::compare::{compare_file, Comparison, Limits};
use crate::run::{parallel, Tools};
use crate::tree::{self, Node};
use crate::Settings;
use pudding_util::Json;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

pub struct Mutant {
    /// Index of the case.
    pub case: usize,
    pub kind: &'static str,
    /// The clause concerned, and what became of it if it was not dropped.
    pub what: String,
    pub source: String,
}

fn drop_kind(n: &Node, inside: Option<&Node>) -> Option<&'static str> {
    let words: Vec<String> = tree::tokens(&n.line).into_iter().filter(|t| t.word).map(|t| t.text).collect();
    if n.line.starts_with("::") {
        return None;
    }
    let first = words.first()?.as_str();
    let in_inventory = inside.is_some_and(|p| p.line.starts_with("closed *"));
    let in_group = inside.is_some_and(|p| matches!(p.line.as_str(), "permits:" | "blocks:"));
    Some(match first {
        "rejects" => "drop guard",
        "accepts" => "drop acceptance",
        "ensures" => "drop guarantee",
        "requires" if words.get(1).is_some_and(|w| w == "implementation") => return None,
        "requires" => "drop goal",
        "changes" => "drop frame",
        "returns" => "drop result clause",
        "permits" => "drop grant",
        "blocks" => "drop block",
        "closes" => "drop seal",
        "closed" if n.line.starts_with("closed *") => "drop inventory",
        "binds" | "invokes" if n.line.contains(" only ") => "drop bound",
        "generates" if n.line.contains(" only ") => "drop bound",
        "never" => "drop bound",
        "binds" => "drop call",
        "invokes" if !in_inventory => "drop call",
        "generates" if !in_inventory => "drop delivery",
        _ if in_inventory && first != "pass" => "drop inventory row",
        _ if in_group && inside.is_some_and(|p| p.line == "permits:") => "drop grant",
        _ if in_group => "drop block",
        _ => return None,
    })
}

/// Start of the formula of a clause.
fn formula(line: &str) -> Option<usize> {
    let t = tree::tokens(line);
    match t.first()?.text.as_str() {
        "rejects" | "accepts" => t.get(1).map(|t| t.end + 1),
        "requires" | "ensures" => t.iter().find(|t| t.text == ":=").map(|t| t.end + 1).or(t.first().map(|t| t.end + 1)),
        _ => None,
    }
    .filter(|i| *i < line.len())
}

/// The position of a top-level `if`.
fn condition(text: &str) -> Option<usize> {
    let mut depth = 0;
    tree::tokens(text)
        .iter()
        .find(|t| {
            depth += match t.text.as_str() {
                "(" => 1,
                ")" => -1,
                _ => 0,
            };
            depth == 0 && t.text == "if"
        })
        .map(|t| t.start)
}

fn line_changes(line: &str) -> Vec<(&'static str, String)> {
    let mut out = vec![];
    if let Some(at) = formula(line) {
        let (head, body) = line.split_at(at);
        let (goal, guard) = body.split_at(condition(body).unwrap_or(body.len()));
        let kind = match () {
            _ if line.starts_with("rejects") => "flip guard",
            _ if line.starts_with("accepts") => "flip acceptance",
            _ => "flip polarity",
        };
        if !goal.trim().ends_with(':') && !goal.trim().starts_with("implementation") {
            out.push((kind, format!("{head}!({}) {guard}", goal.trim()).trim_end().to_string()));
        }
    }
    let t = tree::tokens(line);
    // Two neighbouring arguments of a use, not of a signature.
    let signature = t.iter().any(|t| matches!(t.text.as_str(), "attribute" | "action" | "state" | "effect" | "::"));
    if !signature {
        for i in 1..t.len().saturating_sub(1) {
            if t[i].text != "," || depth_at(&t, i) == 0 {
                continue;
            }
            let (a, b) = (start_of(&t, i), end_of(&t, i));
            let (x, y) = (&line[t[a].start..t[i - 1].end], &line[t[i + 1].start..t[b].end]);
            if x != y && a < i && b > i {
                out.push(("swap arguments", format!("{}{y}, {x}{}", &line[..t[a].start], &line[t[b].end..])));
            }
        }
    }
    if let Some(rest) = line.strip_prefix("changes only ") {
        let items = split_list(rest);
        for i in 0..items.len() {
            let left: Vec<&str> = items.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, s)| s.as_str()).collect();
            let text = if left.is_empty() {
                "changes nothing".to_string()
            } else {
                format!("changes only {}", left.join(", "))
            };
            out.push(("drop frame entry", text));
            if let (Some(open), true) = (items[i].find('('), items[i].contains('~')) {
                let args = split_list(&items[i][open + 1..items[i].len() - 1]);
                for k in 0..args.len() {
                    if args[k] != "*" && !args[k].is_empty() {
                        let wide: Vec<&str> =
                            args.iter().enumerate().map(|(j, a)| if j == k { "*" } else { a }).collect();
                        let mut all = items.clone();
                        all[i] = format!("{}({})", &items[i][..open], wide.join(", "));
                        out.push(("widen frame", format!("changes only {}", all.join(", "))));
                    }
                }
            }
        }
    }
    for (a, b) in [
        ("private ", ""),
        ("guarded ", ""),
        ("fallible ", ""),
        (" and ", " or "),
        (" or ", " and "),
        ("some unique", "some"),
    ] {
        if let Some(i) = line.find(a) {
            let kind = match a {
                "private " | "guarded " => "open gate",
                "fallible " => "drop fallible",
                "some unique" => "drop unique",
                _ => "swap connective",
            };
            out.push((kind, format!("{}{b}{}", &line[..i], &line[i + a.len()..])));
        }
    }
    out
}

fn depth_at(t: &[tree::Token], i: usize) -> i32 {
    t[..i]
        .iter()
        .map(|t| match t.text.as_str() {
            "(" | "[" => 1,
            ")" | "]" => -1,
            _ => 0,
        })
        .sum()
}

/// First token of the item before the comma at `i`.
fn start_of(t: &[tree::Token], i: usize) -> usize {
    let d = depth_at(t, i);
    (0..i)
        .rev()
        .take_while(|j| {
            depth_at(t, *j + 1) >= d && !(depth_at(t, *j + 1) == d && matches!(t[*j].text.as_str(), "," | "("))
        })
        .last()
        .unwrap_or(i)
}

/// Last token of the item after the comma at `i`.
fn end_of(t: &[tree::Token], i: usize) -> usize {
    let d = depth_at(t, i);
    (i + 1..t.len())
        .take_while(|j| depth_at(t, *j + 1) >= d && !(depth_at(t, *j) == d && t[*j].text == ","))
        .last()
        .unwrap_or(i)
}

fn split_list(text: &str) -> Vec<String> {
    let mut out = vec![String::new()];
    let mut depth = 0;
    for c in text.chars() {
        depth += match c {
            '(' => 1,
            ')' => -1,
            _ => 0,
        };
        if c == ',' && depth == 0 {
            out.push(String::new());
        } else {
            out.last_mut().expect("starts with one item").push(c);
        }
    }
    out.iter().map(|s| s.trim().to_string()).collect()
}

pub fn mutants(case: usize, source: &str) -> Vec<Mutant> {
    let nodes = tree::parse(source);
    let mut out: Vec<Mutant> = vec![];
    let mut seen = BTreeSet::new();
    let mut add = |kind, what: String, changed: Vec<Node>| {
        let source = tree::print(&changed);
        if seen.insert(source.clone()) {
            out.push(Mutant { case, kind, what, source });
        }
    };
    for p in tree::paths(&nodes) {
        let node = tree::get(&nodes, &p).clone();
        let parent = (p.len() > 1).then(|| tree::get(&nodes, &p[..p.len() - 1]));
        if let Some(kind) = drop_kind(&node, parent) {
            let mut changed = nodes.clone();
            let (list, i) = tree::siblings(&mut changed, &p);
            list.remove(i);
            if list.is_empty() && p.len() > 1 {
                list.push(Node::leaf("pass"));
            }
            let shown = std::iter::once(node.line.as_str())
                .chain(node.children.iter().map(|c| c.line.as_str()))
                .collect::<Vec<_>>()
                .join(" ");
            add(kind, shown, changed);
        }
        // A method group can lose its seal and keep its members.
        if node.line == "closed action *:" {
            let mut changed = nodes.clone();
            let (list, i) = tree::siblings(&mut changed, &p);
            let group = list.remove(i);
            list.extend(group.children);
            add("drop seal", node.line.clone(), changed);
        }
        let mut lines = line_changes(&node.line);
        // The frame of one receiver becomes that of all.
        let owner = (1..p.len()).rev().map(|n| tree::tokens(&tree::get(&nodes, &p[..n]).line)).find_map(|t| {
            let i = t.iter().position(|t| t.text == "entity")?;
            t.get(i + 1).map(|t| t.text.clone())
        });
        if let Some(owner) = owner.filter(|_| node.line.starts_with("changes only") && node.line.contains("self.~")) {
            lines.push(("widen frame", node.line.replace("self.~", &format!("{owner}.~"))));
        }
        for (kind, line) in lines {
            let mut changed = nodes.clone();
            let (list, i) = tree::siblings(&mut changed, &p);
            list[i].line = line.clone();
            add(kind, format!("{} => {line}", node.line), changed);
        }
    }
    out
}

pub struct Outcome {
    pub mutant: Mutant,
    pub result: Comparison,
    /// Verdicts that differ from those of the original.
    pub changes: Vec<String>,
}

fn load(dir: &Path, c: &Case, source: &str) {
    // Imported files keep their names.
    if let Some(home) = c.dir.as_ref().filter(|_| !c.single()) {
        for e in fs::read_dir(home).into_iter().flatten().filter_map(|e| Some(e.ok()?.path())) {
            if e.extension().is_some_and(|x| x == "pudding") {
                let _ = fs::copy(&e, dir.join(e.file_name().expect("a file has a name")));
            }
        }
    }
    fs::write(dir.join(&c.entry), source).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
}

/// Verdicts with method checks, for the table.
fn answers(r: &Comparison) -> BTreeMap<String, String> {
    let mut out: BTreeMap<String, String> =
        r.verdicts.iter().filter(|(_, v)| !v.is_empty()).map(|(k, v)| (k.clone(), v.clone())).collect();
    let report = r.pd.as_ref().and_then(|o| o.json()).unwrap_or(Json::Null);
    if let Some(checks) = report.get("checks") {
        for k in ["consistency", "feasibility"] {
            if let Some(c) = checks.get(k) {
                out.insert(format!("({k})"), crate::compare::text(c, "status").to_string());
            }
        }
    }
    out
}

pub fn campaign(t: &Tools, s: &Settings, cases: &[Case], l: &Limits) -> Vec<Outcome> {
    let limits = |c: &Case| Limits { flags: c.flags.clone(), root: c.root.clone(), ..l.clone() };
    let base = parallel(cases, s.jobs, &s.work, |c, dir| {
        load(dir, c, &tree::print(&tree::parse(&c.source)));
        answers(&compare_file(t, &c.entry, dir, &limits(c)))
    });
    let all: Vec<Mutant> = cases.iter().enumerate().flat_map(|(i, c)| mutants(i, &c.source)).collect();
    let results = parallel(&all, s.jobs, &s.work, |m, dir| {
        let c = &cases[m.case];
        load(dir, c, &m.source);
        compare_file(t, &c.entry, dir, &limits(c))
    });
    let mut out = vec![];
    for (mutant, result) in all.into_iter().zip(results) {
        let (before, after) = (&base[mutant.case], answers(&result));
        let keys: BTreeSet<&String> = before.keys().chain(after.keys()).collect();
        let show = |m: &BTreeMap<String, String>, k: &String| m.get(k).cloned().unwrap_or("absent".into());
        let changes = keys
            .into_iter()
            .filter(|k| before.get(*k) != after.get(*k))
            .map(|k| format!("{k}: {} → {}", show(before, k), show(&after, k)));
        let changes = if result.valid { changes.collect() } else { vec![] };
        out.push(Outcome { mutant, result, changes });
    }
    out
}

fn cell(s: &str) -> String {
    s.replace('|', "\\|").replace('\n', " ")
}

pub fn table(cases: &[Case], outcomes: &[Outcome], header: &str) -> String {
    let mut out = format!("# One-clause mutations of the examples\n\n{header}\n\n");
    let mut kinds: BTreeMap<&str, [usize; 5]> = BTreeMap::new();
    for o in outcomes {
        let k = kinds.entry(o.mutant.kind).or_default();
        k[0] += 1;
        k[1] += usize::from(!o.result.valid);
        k[2] += usize::from(o.result.valid && !o.changes.is_empty());
        k[3] += usize::from(o.result.valid && o.changes.is_empty());
        k[4] += usize::from(o.result.findings.iter().any(|f| f.severity <= crate::compare::Severity::High));
    }
    out += "| Mutation | Mutants | Rejected as invalid | Some verdict changed | Nothing changed | Critical or high disagreement |\n| --- | ---: | ---: | ---: | ---: | ---: |\n";
    for (k, n) in &kinds {
        let _ = writeln!(out, "| {k} | {} | {} | {} | {} | {} |", n[0], n[1], n[2], n[3], n[4]);
    }
    for (i, c) in cases.iter().enumerate() {
        let _ = writeln!(
            out,
            "\n## {}\n\n| Mutation | Clause | Effect on verdicts | Oracle |\n| --- | --- | --- | --- |",
            c.name
        );
        for o in outcomes.iter().filter(|o| o.mutant.case == i) {
            let effect = match (&o.result.valid, o.changes.is_empty()) {
                (false, _) => "invalid source".to_string(),
                (_, true) => "none".into(),
                _ => o.changes.join("; "),
            };
            let bad: Vec<String> =
                o.result.findings.iter().map(|f| format!("{} {} {}", f.severity.name(), f.kind, f.claim)).collect();
            let oracle = match (&o.result.valid, bad.is_empty(), o.result.oracle) {
                (false, ..) => "".to_string(),
                (_, false, _) => format!("**{}**", bad.join("; ")),
                (.., None) => "no answer".into(),
                (.., Some(true)) => "agrees".into(),
                (.., Some(false)) => "no disagreement (incomplete)".into(),
            };
            let _ = writeln!(
                out,
                "| {} | `{}` | {} | {} |",
                o.mutant.kind,
                cell(&o.mutant.what).replace('`', "'"),
                cell(&effect),
                cell(&oracle)
            );
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn changes_of_a_line() {
        let has = |line: &str, kind: &str, to: &str| {
            let all = line_changes(line);
            assert!(all.iter().any(|(k, l)| *k == kind && l == to), "{line}: {all:?}");
        };
        has("ensures ~a := x.p() if first", "flip polarity", "ensures ~a := !(x.p()) if first");
        has("rejects if self.~full()", "flip guard", "rejects if !(self.~full())");
        has("changes only self.~p(a), new T", "drop frame entry", "changes only new T");
        has("changes only self.~p(a, b), new T", "widen frame", "changes only self.~p(a, *), new T");
        has("requires f(x.q(a), b)", "swap arguments", "requires f(b, x.q(a))");
        has("invokes a.m(b, c)", "swap arguments", "invokes a.m(c, b)");
    }
}
