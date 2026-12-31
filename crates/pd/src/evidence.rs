//! From the evidence layer to the [`Report`] and to `pudding receipts`.
//!
//! Evidence never touches the formal sections. The proofs only tell which claims inherit coverage.

use crate::args::{self, Options};
use crate::report::{self, Codec, Report, Verdict};
use crate::source::SourceSet;
use pudding_evidence as ev;
use pudding_sema::{core::Model, Source};
use pudding_util::Json;
use pudding_verify as verify;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::PathBuf;
use std::time::Duration;

fn options(o: &Options, trusted: bool, id: Option<&str>) -> ev::EvidenceOptions {
    ev::EvidenceOptions {
        trusted,
        offline: o.offline,
        require_evidence: o.require_evidence,
        timeout: o.timeout_ms.map_or(ev::DEFAULT_TIMEOUT, Duration::from_millis),
        depth: match o.depth {
            Some(args::Depth::Levels(n)) => ev::Depth::Levels(n),
            Some(args::Depth::All) | None => ev::Depth::All,
        },
        review: match o.review {
            Some(args::Review::Scoped) => ev::Review::Scoped,
            Some(args::Review::Graph) | None => ev::Review::Graph,
            Some(args::Review::Source) => ev::Review::Source,
        },
        scope: id.map(String::from).into_iter().collect(),
        reuse_receipts: o.reuse_receipts,
        records: records(),
        ..Default::default()
    }
}

/// Where the runs of this user are on record: below `$XDG_STATE_HOME`, or else `~/.local/state`. Not in
/// the directory for temporary files, where an unpacked archive could bring records of its own.
fn records() -> Option<PathBuf> {
    let variable = |name| std::env::var_os(name).map(PathBuf::from).filter(|p| p.is_absolute());
    let state = variable("XDG_STATE_HOME").or_else(|| Some(variable("HOME")?.join(".local/state")))?;
    Some(state.join("pudding/runs"))
}

/// What the proofs in the report rest on. Only a `Satisfied` claim can hand on coverage.
fn supports(r: &Report) -> ev::SupportMap {
    let proved = r.claims.iter().filter(|c| c.verdict == Some(Verdict::Satisfied));
    proved.map(|c| (c.id.clone(), c.supports.clone().into())).collect()
}

/// What becomes of the goals of a run when more premises are withdrawn from it.
pub(crate) fn prove_again(m: &Model, run: &verify::Options, without: &[String]) -> BTreeMap<String, ev::Retry> {
    let known: BTreeSet<String> = verify::explain::elements(m).into_iter().map(|e| e.id).collect();
    let mut again = verify::Options { open_inventories: false, ..run.clone() };
    if run.open_inventories {
        let lists = m.seals.iter().filter(|s| s.kind.is_inventory());
        again.without.extend(lists.map(|s| s.id.clone()).chain(m.inventories.iter().map(|i| i.id.clone())));
    }
    again.without.extend(without.iter().filter(|id| known.contains(*id)).cloned());
    // A run that fails has no answer for any goal, and the evidence layer says so.
    let Ok(outcome) = verify::verify(m, &again) else { return BTreeMap::new() };
    let one = |c: verify::ClaimResult| {
        let retry = match &c.verdict {
            Some(verify::Verdict::Satisfied(_)) => ev::Retry::Proof(c.supports),
            Some(verify::Verdict::Violated(_)) => ev::Retry::NoProof,
            _ => ev::Retry::Unresolved(match (c.limitation, c.unestablished.is_empty()) {
                (Some(l), _) => format!("{} ({})", l.text, l.code.code()),
                (None, false) => format!("it needs {}, which is not established", c.unestablished.join(", ")),
                (None, true) => "no proof and no counterexample was found".into(),
            }),
        };
        (c.id, retry)
    };
    let goals = |c: &verify::ClaimResult| matches!(c.kind, verify::Kind::Goal | verify::Kind::Given);
    outcome.claims.into_iter().filter(goals).map(one).collect()
}

/// The design that evidence is about.
pub(crate) struct Place<'a> {
    pub model: &'a Model,
    pub sources: &'a [Source],
    pub set: &'a SourceSet,
}

/// Run the supplied evidence and fill the section. Call it after the claims are filled in and
/// before [`Report::conclude`]. `id` limits it to one declaration and what that needs. `search` looks
/// for other proofs, if coverage is required.
pub(crate) fn fill(
    r: &mut Report,
    place: &Place,
    o: &Options,
    trusted: bool,
    id: Option<&str>,
    search: Option<&ev::Search>,
) {
    let runner = ev::ProcessRunner::default();
    let (options, supports) = (options(o, trusted, id), supports(r));
    let found = ev::evaluate_searching(place.model, place.sources, &options, &supports, &runner, search);
    let status = |s| match s {
        ev::Status::Passed => report::EvidenceStatus::Passed,
        ev::Status::Failed => report::EvidenceStatus::Failed,
        ev::Status::Blocked => report::EvidenceStatus::Blocked,
        ev::Status::Stale => report::EvidenceStatus::Stale,
        ev::Status::Unavailable => report::EvidenceStatus::Unavailable,
        ev::Status::Inconclusive => report::EvidenceStatus::Inconclusive,
        ev::Status::SkippedOffline => report::EvidenceStatus::SkippedOffline,
    };
    let coverage = |c: Option<ev::Coverage>| c.map(|c| c.name().to_string());
    let items = found.items.into_iter().map(|i| report::EvidenceItem {
        id: i.id,
        annotation: i.annotation,
        status: status(i.status),
        detail: i.detail,
        requested_coverage: coverage(i.requested),
        reported_coverage: coverage(i.reported),
        coverage: coverage(i.coverage),
        reused: i.reused.map(ev::receipt::utc),
        span: Some(place.set.locate(i.span)),
    });
    let gaps = found.gaps.into_iter().map(|g| report::Gap { id: g.id, required: g.required, detail: Some(g.detail) });
    let receipts = found.receipts.into_iter().map(|x| report::Receipt {
        id: x.id,
        status: receipt(x.status),
        detail: Some(x.detail),
    });
    let covered = found.covered.into_iter().map(|c| report::Covered { detail: c.text(), id: c.id, via: c.via });
    r.evidence = report::EvidenceSection {
        items: items.collect(),
        gaps: gaps.collect(),
        covered: Some(covered.collect()),
        receipts: receipts.collect(),
    };
}

fn receipt(s: ev::ReceiptStatus) -> report::ReceiptStatus {
    match s {
        ev::ReceiptStatus::Matched => report::ReceiptStatus::Matched,
        ev::ReceiptStatus::Missing => report::ReceiptStatus::Missing,
        ev::ReceiptStatus::Stale => report::ReceiptStatus::Stale,
    }
}

/// `pudding receipts`: the receipts of a claim and of the declarations it needs, compared with the
/// sources as they are now. Runs nothing. Text and JSON.
pub fn receipts(m: &Model, sources: &[Source], o: &Options, id: Option<&str>) -> (String, Json) {
    let runner = ev::ProcessRunner::default();
    let found = ev::inspect_receipts(m, sources, &options(o, false, id), &Default::default(), &runner);
    let stored = ev::list_receipts(&ev::module_root(sources), None).items;
    let mut text = format!(
        "receipts for {}\n",
        id.unwrap_or(if m.root_name.is_empty() { "the whole file" } else { &m.root_name })
    );
    let mut list = vec![];
    for r in found {
        let _ = writeln!(text, "  {:<7}  {}: {}", r.status.name(), r.id, r.detail);
        if let Some(a) = &r.annotation {
            let _ = writeln!(text, "           {a}");
        }
        let kept = stored.iter().find(|s| Some(&s.file) == r.file.as_ref()).map(|s| &s.receipt);
        if let Some(k) = kept {
            let b = &k.binding;
            let (time, depth) = (ev::receipt::utc(k.timestamp), b.depth.name());
            let _ = writeln!(
                text,
                "           {} {time}, {}, depth {depth}, review {}",
                k.result.name(),
                k.coverage_text(),
                b.review.name()
            );
        }
        list.push(Json::obj([
            ("id", r.id.as_str().into()),
            ("status", receipt(r.status).to_json()),
            ("detail", r.detail.as_str().into()),
            ("annotation", r.annotation.to_json()),
            ("file", r.file.map(|f| f.display().to_string()).to_json()),
            ("receipt", kept.map_or(Json::Null, ev::Receipt::to_json)),
        ]));
    }
    text.push_str("Nothing was run. For what a proof rests on, see `pudding check`.\n");
    (text, Json::obj([("id", id.unwrap_or(&m.root_name).into()), ("receipts", Json::Array(list))]))
}
