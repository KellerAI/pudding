//! Reports as text. Everything shown comes from the [`Report`]. A saved report renders the same, with the
//! settings of its run and the files that changed since.

use crate::args::Depth;
use crate::report::*;
use std::fmt::{Display, Write};

const NOT_VERIFIED: &str = "The design was not verified; `pudding check` does that.";
pub const PREVIEW_BANNER: &str = "MODEL-ONLY PREVIEW — not an acceptance";
/// Begins the conclusion of a saved report whose files are not what they were.
pub const STALE: &str = "STALE";

/// Collects lines. Writing to a `String` cannot fail.
pub(crate) struct Page(pub String);

impl Page {
    pub fn line(&mut self, indent: usize, text: impl Display) {
        // Text from sources, such as assumption reasons, may span lines.
        for part in text.to_string().lines() {
            let _ = writeln!(self.0, "{:1$}{part}", "", indent);
        }
    }
    pub fn heading(&mut self, text: &str) {
        let _ = writeln!(self.0, "\n{text}");
    }
    pub fn list(&mut self, indent: usize, label: &str, items: &[String]) {
        if !items.is_empty() {
            self.line(indent, format!("{label}: {}", items.join(", ")));
        }
    }
    /// Left-aligned columns two spaces apart.
    fn table(&mut self, indent: usize, rows: &[Vec<String>]) {
        let columns = rows.iter().map(Vec::len).max().unwrap_or(0);
        let widths: Vec<usize> = (0..columns)
            .map(|c| rows.iter().filter_map(|r| r.get(c)).map(|s| s.chars().count()).max().unwrap_or(0))
            .collect();
        for row in rows {
            let cells: Vec<String> = row.iter().zip(&widths).map(|(s, w)| format!("{s:w$}")).collect();
            self.line(indent, cells.join("  ").trim_end());
        }
    }
}

pub(crate) fn at(span: &Option<Span>) -> String {
    span.as_ref().map(|s| format!("  ({}:{}:{})", s.file, s.line, s.column)).unwrap_or_default()
}

fn with_detail(text: impl Display, detail: &Option<String>) -> String {
    match detail {
        Some(d) => format!("{text}: {d}"),
        None => text.to_string(),
    }
}

fn status(s: Status) -> &'static str {
    match s {
        Status::NotApplicable => "not applicable",
        Status::NotRun => "not run",
        other => other.name(),
    }
}

/// The whole report, ending in the acceptance and what prevents it. Without a verification there is none.
pub fn report(r: &Report) -> String {
    page(r, false)
}

/// The same for a report from a file, whose reader has not seen the command line.
pub fn saved(r: &Report) -> String {
    page(r, true)
}

fn page(r: &Report, saved: bool) -> String {
    let mut p = Page(String::new());
    let preview = r.acceptance.mode.offline;
    if preview {
        p.line(0, PREVIEW_BANNER);
    }
    source(&mut p, r);
    if r.is_verified() {
        formal(&mut p, r);
        opened(&mut p, r);
        assumptions(&mut p, r);
        inventories(&mut p, r);
    }
    evidence(&mut p, &r.evidence, preview);
    if let Some(s) = &r.solver {
        solver(&mut p, s);
    }
    if saved {
        settings(&mut p, r);
    }
    p.0.push('\n');
    if !r.is_verified() && !preview && r.stale_files.is_none() {
        evidence_only(&mut p, r);
        return p.0;
    }
    let accepted = match (r.acceptance.accepted, preview) {
        (_, true) => PREVIEW_BANNER,
        (Some(true), _) => "ACCEPTED",
        _ => "NOT ACCEPTED",
    };
    match (&r.stale_files, &r.acceptance.target) {
        // Only a run about the files as they are may read as an acceptance.
        (Some(files), _) => {
            p.line(0, format!("{STALE}: not a result for the files as they are now"));
            for file in files {
                p.line(2, format!("- {file} changed or cannot be read"));
            }
        }
        (None, Some(id)) => p.line(0, format!("{accepted}: {id} alone, not the whole design")),
        (None, None) => p.line(0, accepted),
    }
    if let (Some(true), Some(n)) = (r.acceptance.accepted, r.checks.feasibility_bound) {
        p.line(2, format!("bounded: not every action is proved to finish; this was searched with up to {n} objects per type before a step"));
    }
    for reason in &r.acceptance.reasons {
        p.line(2, format!("- {reason}"));
    }
    p.0
}

/// The end of `pudding evidence`. Nothing in it may read as an acceptance, and the last line is the result.
fn evidence_only(p: &mut Page, r: &Report) {
    for reason in &r.acceptance.reasons {
        p.line(0, format!("- {reason}"));
    }
    p.line(0, NOT_VERIFIED);
    // The reasons, not `accepted`: reports of older versions have an acceptance here.
    let result = if r.acceptance.reasons.is_empty() { "EVIDENCE PASSED" } else { "EVIDENCE NOT PASSED" };
    match &r.acceptance.target {
        Some(id) => p.line(0, format!("{result}: {id} alone, not the whole design")),
        None => p.line(0, result),
    }
}

fn source(p: &mut Page, r: &Report) {
    let s = &r.source;
    p.line(0, format!("pudding {} {}", r.command, s.entry));
    if let Some(root) = &s.root {
        p.line(2, format!("design: {root}"));
    }
    if let Some(id) = &s.claim {
        let kind = s.target_kind.map_or(String::new(), |k| format!("{} ", k.name()));
        p.line(2, format!("target: {kind}{id}; the rest of the design is not judged"));
    }
    if let Some(o) = &s.observations {
        let mode = s.observation_mode.map_or(String::new(), |m| format!(" (--{})", m.name()));
        p.line(2, format!("observations{mode}: {}", o.path));
    }
    for c in &s.selections {
        p.line(2, format!("{} is implemented by {}", c.role, c.realization));
    }
    p.list(2, "without", &s.without);
    if s.open_inventories {
        p.line(2, "inventories and seals withdrawn");
    }
    for d in &r.diagnostics {
        let text = format!("{}:{}:{}: {}[{}]: {}", d.file, d.line, d.column, d.severity.name(), d.code, d.message);
        p.line(2, text);
    }
}

fn formal(p: &mut Page, r: &Report) {
    p.heading("FORMAL RESULT");
    let c = &r.checks;
    let row = |name: &str, check: &Check| vec![name.to_string(), with_detail(status(check.status), &check.detail)];
    let mut rows = vec![row("link", &c.link), row("consistency", &c.consistency), row("feasibility", &c.feasibility)];
    rows.extend(c.dependencies.iter().map(|d| row("dependencies", d)));
    p.table(2, &rows);
    let inapplicable = c.not_applicable.len();
    p.line(
        2,
        match (c.goals, inapplicable) {
            (0, 0) => match &r.source.claim {
                None => "0 goals: this model states nothing to prove".to_string(),
                Some(id) => format!("0 goals: {id} states nothing to prove"),
            },
            (1, 0) => "1 goal".to_string(),
            (n, 0) => format!("{n} goals"),
            (n, m) => format!("goals: {n} applicable, {m} inapplicable"),
        },
    );
    for id in &c.not_applicable {
        let missing = c.missing_context.iter().flatten().find(|m| m.id == *id);
        let why = missing.map_or("does not apply here".into(), |m| format!("requires {}", m.requires));
        p.line(4, format!("{id} {why}"));
    }
    p.list(2, "can get stuck", &c.stuck);
    p.list(2, "never succeeds", &c.no_success);
    if !c.usability.0.is_empty() {
        p.0.push('\n');
        p.line(2, "Usability (remarks, no verdict depends on them)");
        c.usability.0.iter().for_each(|u| p.line(4, u));
    }

    let (constraints, judged): (Vec<_>, Vec<_>) = r.claims.iter().partition(|c| c.verdict.is_none());
    for one in judged {
        claim(p, one);
    }
    if !constraints.is_empty() {
        p.0.push('\n');
        p.line(2, "Constraints on the model (not proved, not goals)");
        for c in constraints {
            // A goal without a verdict is a defect of the producer; do not let it pass as a constraint.
            let mark = if c.kind == ClaimKind::Constraint { "" } else { " [no verdict]" };
            p.line(4, format!("{}{mark}{}", c.id, at(&c.span)));
        }
    }
}

fn claim(p: &mut Page, c: &Claim) {
    let verdict = c.verdict.map_or("", Verdict::name);
    p.0.push('\n');
    p.line(2, format!("{verdict:<11}  {} [{}]{}", c.id, c.kind.name(), at(&c.span)));
    if let Some(s) = &c.statement {
        p.line(6, s);
    }
    for j in &c.judgments {
        p.line(6, with_detail(format!("{}: {}", j.name, status(j.status)), &j.detail));
    }
    p.list(6, "supported by", &c.supports);
    p.list(6, "relies on assumptions", &c.assumptions_relied_on);
    p.list(6, "relies on what every commit keeps", c.transaction_boundaries.as_deref().unwrap_or(&[]));
    p.list(6, "needs what is not established", &c.unestablished);
    if let Some(v) = &c.vacuity {
        p.line(6, format!("vacuous: {v}"));
    }
    if let Some(l) = &c.limitation {
        p.line(6, format!("limitation {}: {}", l.code, l.text));
    }
    if let Some(x) = &c.counterexample {
        counterexample(p, x);
    }
}

/// Bindings, the steps taken, then one row per fact and one column per world.
pub(crate) fn counterexample(p: &mut Page, x: &Counterexample) {
    let bindings: Vec<String> = x.bindings.iter().map(|b| format!("{} = {}", b.name, b.value)).collect();
    let tail = if bindings.is_empty() { String::new() } else { format!(" with {}", bindings.join(", ")) };
    p.line(6, format!("counterexample{tail}"));
    for w in &x.worlds {
        if let Some(step) = &w.step {
            p.line(8, format!("{}: {step}", w.label));
        }
        for e in &w.events {
            p.line(10, e);
        }
    }

    let mut rows: Vec<(String, Vec<&'static str>)> = Vec::new();
    let mut fill = |key: String, world: usize, value: &'static str| {
        let i = rows.iter().position(|(k, _)| *k == key).unwrap_or_else(|| {
            rows.push((key, vec![""; x.worlds.len()]));
            rows.len() - 1
        });
        rows[i].1[world] = value;
    };
    for (i, w) in x.worlds.iter().enumerate() {
        for o in &w.objects {
            fill(format!("{}: {}", o.name, o.entity), i, "exists");
        }
    }
    for (i, w) in x.worlds.iter().enumerate() {
        for f in &w.facts {
            let value = match f.value {
                Some(true) => "true",
                Some(false) => "false",
                None => "either",
            };
            fill(format!("{}({})", f.relation, f.arguments.join(", ")), i, value);
        }
    }
    if !rows.is_empty() {
        let head = std::iter::once(String::new()).chain(x.worlds.iter().map(|w| w.label.clone())).collect();
        let body = rows
            .into_iter()
            .map(|(key, cells)| std::iter::once(key).chain(cells.into_iter().map(String::from)).collect());
        let table: Vec<Vec<String>> = std::iter::once(head).chain(body).collect();
        p.table(8, &table);
    }
    if let Some(n) = &x.note {
        p.line(8, n);
    }
}

/// What `--open-inventories` did to each goal.
fn opened(p: &mut Page, r: &Report) {
    let all: Vec<_> = r.claims.iter().filter_map(|c| Some((c, c.open_inventories.as_ref()?))).collect();
    if all.is_empty() {
        return;
    }
    p.heading("WITHOUT INVENTORIES AND SEALS");
    for (c, o) in all {
        let bounds = if o.bounds.is_empty() { String::new() } else { format!(" {}", o.bounds.join(", ")) };
        p.line(
            2,
            match o.outcome {
                OpenOutcome::Survived => format!("survived     {}", c.id),
                OpenOutcome::Depended => format!("depended     {} on{bounds}", c.id),
                OpenOutcome::Undecided => {
                    format!("undecided    {}: its proof used{bounds}, and no other was found", c.id)
                }
                OpenOutcome::NotProved => format!("not proved   {} with them either", c.id),
            },
        );
        if let Some(a) = &o.action {
            let known = if o.reachable { "now possible" } else { "not excluded, and not shown to be reachable" };
            p.line(6, format!("{known}: {a}"));
        }
    }
}

fn assumptions(p: &mut Page, r: &Report) {
    if r.assumptions.is_empty() {
        return;
    }
    p.heading("ASSUMPTIONS");
    for a in &r.assumptions {
        p.line(2, format!("{}{}", a.id, at(&a.span)));
        p.line(6, &a.reason);
        let users: Vec<String> =
            r.claims.iter().filter(|c| c.assumptions_relied_on.contains(&a.id)).map(|c| c.id.clone()).collect();
        p.list(6, "needed by", &users);
    }
}

fn inventories(p: &mut Page, r: &Report) {
    if r.inventories.is_empty() {
        return;
    }
    p.heading("INVENTORIES RELIED ON");
    for i in &r.inventories {
        p.line(2, format!("{} [{}]{}", i.id, i.kind, at(&i.span)));
        p.list(6, "used by", &i.relied_on_by);
    }
}

fn evidence(p: &mut Page, e: &EvidenceSection, preview: bool) {
    p.heading("EVIDENCE RESULT");
    if preview {
        p.line(2, "not run (--offline)");
    } else if e.items.is_empty() {
        p.line(2, "no evidence supplied");
    }
    for i in &e.items {
        p.line(2, format!("{:<15}  {}{}", i.status.name(), i.id, at(&i.span)));
        p.line(6, &i.annotation);
        if let Some(d) = &i.detail {
            p.line(6, d);
        }
    }
    let gaps = |required| e.gaps.iter().filter(move |g| g.required == required);
    for g in gaps(true) {
        p.line(2, with_detail(format!("missing          {} requires evidence", g.id), &g.detail));
    }
    for g in gaps(false) {
        p.line(2, with_detail(format!("no evidence      {}", g.id), &g.detail));
    }
    let covered = || e.covered.iter().flatten();
    for c in covered() {
        // "covered via …" says it all; a proof from nothing is covered too.
        let detail = if c.via.is_empty() { format!(": {}", c.detail) } else { format!(" via {}", c.via.join(", ")) };
        p.line(2, format!("covered          {}{detail}", c.id));
    }
    // A gap already says that there is nothing, and a covered goal needs nothing.
    let said = |r: &&Receipt| {
        r.status == ReceiptStatus::Missing
            && (e.gaps.iter().any(|g| g.id == r.id)
                || covered().any(|c| pudding_evidence::subject::bare(&c.id) == r.id))
    };
    for r in e.receipts.iter().filter(|r| !said(r)) {
        p.line(2, with_detail(format!("receipt {:<7}  {}", r.status.name(), r.id), &r.detail));
    }
}

fn solver(p: &mut Page, s: &Solver) {
    p.heading("SOLVER");
    let mut parts = vec![format!("{} {}", s.name, s.version)];
    let depth = s.depth.map(|d| match d {
        Depth::Levels(n) => n.to_string(),
        Depth::All => "all".to_string(),
    });
    let limits = [
        ("seed", s.seed.map(|n| n.to_string())),
        ("scope", s.scope.map(|n| n.to_string())),
        ("depth", depth),
        ("steps", s.steps.map(|n| n.to_string())),
        ("timeout", s.timeout_ms.map(|n| format!("{n} ms"))),
    ];
    parts.extend(limits.into_iter().filter_map(|(k, v)| v.map(|v| format!("{k} {v}"))));
    p.line(2, parts.join(", "));
}

/// The settings that no other section shows.
fn settings(p: &mut Page, r: &Report) {
    p.heading("SETTINGS OF THE RUN");
    let Some(s) = &r.settings else { return p.line(2, "not recorded") };
    let depth = match s.depth {
        Depth::Levels(n) => n.to_string(),
        Depth::All => "all".to_string(),
    };
    let not = |set: bool| if set { "" } else { "not " };
    let (trusted, reused) = (not(s.trust_evidence), not(s.reuse_receipts));
    let (review, timeout) = (&s.review, s.evidence_timeout_ms);
    p.line(2, format!("evidence commands {trusted}trusted, receipts {reused}reused, review {review}, depth {depth}, timeout {timeout} ms"));
    if let Some(z3) = &s.z3 {
        p.line(2, format!("solver: {z3}{}", s.jobs.map_or(String::new(), |n| format!(", {n} jobs"))));
    }
    let mode = &r.acceptance.mode;
    let mut rules = Vec::new();
    rules.extend(mode.no_assumptions.then(|| "--no-assumptions".to_string()));
    rules.extend(mode.require_evidence.then(|| "--require-evidence".to_string()));
    rules.extend(mode.fail_on_warning.iter().flatten().map(|w| format!("--fail-on-warning {w}")));
    p.list(2, "acceptance rules", &rules);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::args::Options;
    use crate::report::tests::full;

    /// Position of `part`, which must occur.
    fn find(text: &str, part: &str) -> usize {
        text.find(part).unwrap_or_else(|| panic!("no {part:?} in\n{text}"))
    }

    #[test]
    fn sections_are_separate_and_complete() {
        let text = report(&full());
        let order = [
            "pudding check queue.pudding\n  design: Production\n  target: claim Queue.consistent;",
            "FORMAL RESULT",
            "goals: 3 applicable, 1 inapplicable\n    seeded requires an initial world",
            "Satisfied    Queue.consistent [goal]  (queue.pudding:3:5)",
            "Violated     Job.owner#given [given]",
            "limitation L-bound: no history within 3 steps",
            "Constraints on the model",
            "ASSUMPTIONS",
            "INVENTORIES RELIED ON",
            "EVIDENCE RESULT",
            "skipped-offline",
            "z3 4.13.3, seed 0, scope 3, depth all, timeout 10000 ms",
            "NOT ACCEPTED: Queue.consistent alone, not the whole design",
        ];
        assert!(order.windows(2).all(|w| find(&text, w[0]) < find(&text, w[1])), "{text}");
    }

    #[test]
    fn a_saved_report_adds_its_settings_and_what_changed() {
        let mut r = full();
        assert!(!report(&r).contains("SETTINGS OF THE RUN"));
        r.acceptance.mode.fail_on_warning = Some(vec!["W3001".into()]);
        let text = saved(&r);
        find(&text, "SETTINGS OF THE RUN\n  evidence commands trusted, receipts not reused, review graph, depth 2, timeout 60000 ms\n  solver: z3, 4 jobs\n  acceptance rules: --fail-on-warning W3001\n\nNOT ACCEPTED: Queue.consistent alone");
        // Not even a run that was accepted reads as an acceptance once a file changed.
        r = Report::new("check", "queue.pudding", &Options::default());
        r.acceptance.accepted = Some(true);
        find(&saved(&r), "SETTINGS OF THE RUN\n  not recorded\n\nACCEPTED\n");
        r.stale_files = Some(vec!["queue.pudding".into()]);
        let text = saved(&r);
        find(
            &text,
            "\nSTALE: not a result for the files as they are now\n  - queue.pudding changed or cannot be read\n",
        );
        assert!(!text.contains("ACCEPTED"), "{text}");
    }

    #[test]
    fn counterexample_table() {
        let text = report(&full());
        find(
            &text,
            "      counterexample with self = j1
        after 1: Job.drop(j1)
          emits Mail(m1)
                            start   after 1
        j1: Job             exists  exists
        Job.~owner(j1, w1)  true    false
        Job.~late(j1)               either
        replayed
",
        );
    }

    #[test]
    fn preview_and_zero_goals() {
        let options = Options { offline: true, ..Options::default() };
        let mut r = Report::new("check", "a.pudding", &options);
        for c in [&mut r.checks.link, &mut r.checks.consistency, &mut r.checks.feasibility] {
            c.status = Status::Passed;
        }
        r.conclude();
        let text = report(&r);
        assert!(text.starts_with(PREVIEW_BANNER));
        find(&text, "0 goals");
        assert!(!text.contains("ACCEPTED"));

        r.acceptance.mode.offline = false;
        r.conclude();
        let text = report(&r);
        assert!(text.ends_with("\nACCEPTED\n") && !text.contains("PREVIEW"));
    }
}
