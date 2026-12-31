//! Receipts across edits: matching by content, staleness, baselines.
mod common;
use common::*;
use pudding_evidence::*;
use pudding_sema::rules::SEMANTICS;
use pudding_util::Json;

fn decision(name: &str) -> String {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/decisions/Q11-clause-ids/");
    std::fs::read_to_string(format!("{dir}{name}")).unwrap()
}

/// A named claim with one check.
const NAMED: &str = r#"entity Q:
    attribute ~e(self) := opaque "E"
    requires ~safe := self.~e() or !self.~e()
        :: evidence shell("verify", "data.txt")
"#;

/// Reports `state.txt` as an input, with the members of `extra`, and counts its runs.
const REPORTING: &str = r#"echo run >> runs
sum=$(sha256sum state.txt | cut -d' ' -f1)
printf '{"version":2,"status":"pass","coverage":"%s","inputs":[{"path":"state.txt","sha256":"%s"}],"mapping":{"e":"flag"},%s}' "${COVERAGE:-$(cat coverage)}" "$sum" "$(cat extra)" > "$PUDDING_RESULT""#;

fn project() -> Project {
    let p = Project::new(NAMED);
    p.write("state.txt", "1");
    p.write("data.txt", "d");
    p.write("coverage", "sampled");
    p.write("extra", "\"inputs_complete\":true");
    p.double("verify", REPORTING);
    p
}

fn runs(p: &Project) -> usize {
    p.read("runs").lines().count()
}

fn state(p: &Project, options: &EvidenceOptions) -> (ReceiptStatus, String) {
    let a = p.analysis();
    let all = inspect_receipts(a.model.as_ref().unwrap(), &a.sources, options, &SupportMap::new(), &p.runner());
    let r = all.into_iter().find(|r| r.annotation.is_some()).unwrap();
    (r.status, r.detail)
}

#[test]
fn a_receipt_follows_its_clause_when_ordinals_move() {
    let p = Project::new(&decision("before.pudding"));
    p.double("check-ticket", "touch ran");
    let r = p.check(&trusted());
    assert_eq!(receipt_of(&r, "Queue.submit#requires[1]").status, ReceiptStatus::Matched);
    std::fs::remove_file(p.dir().join("ran")).unwrap();

    p.write("main.pudding", decision("after.pudding"));
    // Without running anything: the old receipt belongs to the moved clause and is not current.
    let r = p.check(&EvidenceOptions::default());
    assert_eq!(receipt_of(&r, "Queue.submit#requires[1]").status, ReceiptStatus::Missing);
    let moved = receipt_of(&r, "Queue.submit#requires[2]");
    assert_eq!(moved.status, ReceiptStatus::Stale);
    assert_eq!(moved.detail, "the declaring file changed");

    let r = p.check(&trusted());
    assert!(r.accepted && p.exists("ran"));
    assert_eq!(receipt_of(&r, "Queue.submit#requires[1]").status, ReceiptStatus::Missing);
    assert_eq!(receipt_of(&r, "Queue.submit#requires[2]").status, ReceiptStatus::Matched);
    assert!(r.gaps.iter().any(|g| g.id == "Queue.submit#requires[1]" && !g.required));
    let stored = p.stored();
    assert_eq!(stored.len(), 1);
    assert_eq!(stored[0].len(), 32 + ".json".len());
}

#[test]
fn the_same_check_on_an_inserted_clause_gets_no_old_receipt() {
    let p = Project::new(&decision("before.pudding"));
    p.double("check-ticket", "exit 0");
    p.check(&trusted());
    let note = "            :: evidence shell(\"check-ticket\", \"submit\")\n";
    let line = "        requires t.~paid() = old(t.~paid())\n";
    p.write("main.pudding", decision("after.pudding").replace(line, &format!("{line}{note}")));
    let r = p.check(&EvidenceOptions::default());
    assert_eq!(receipt_of(&r, "Queue.submit#requires[1]").status, ReceiptStatus::Missing);
    assert_eq!(receipt_of(&r, "Queue.submit#requires[2]").status, ReceiptStatus::Stale);
}

#[test]
fn an_edited_anonymous_clause_leaves_its_receipt_behind() {
    let p = Project::new(&decision("before.pudding"));
    p.double("check-ticket", "exit 0");
    p.check(&trusted());
    p.write(
        "main.pudding",
        decision("before.pudding").replace("requires result = t", "requires t = result or t.~paid()"),
    );
    let r = p.check(&EvidenceOptions::default());
    assert_eq!(receipt_of(&r, "Queue.submit#requires[1]").status, ReceiptStatus::Missing);
    assert!(receipt_of(&r, "Queue.submit#requires").detail.contains("no current check covers"));
}

fn reuse() -> EvidenceOptions {
    EvidenceOptions { reuse_receipts: true, ..trusted() }
}

/// Runs with reuse allowed. Whether the check ran, and what is said about it.
fn again(p: &Project) -> (bool, EvidenceReport) {
    let before = runs(p);
    let r = p.check(&reuse());
    (runs(p) > before, r)
}

/// The same, for a check that has to run. The reason is part of the detail.
fn reruns(p: &Project, why: &str) {
    let (ran, r) = again(p);
    let detail = r.items[0].detail.as_deref().unwrap_or_default();
    assert!(ran && r.items[0].reused.is_none(), "{why}: reused");
    assert!(r.items[0].status != Status::Passed || detail.contains(why), "{why}: {detail}");
}

#[test]
fn supplied_checks_run_again_unless_reuse_is_requested() {
    let p = project();
    assert!(p.check(&trusted()).accepted);
    let r = p.check(&trusted());
    assert_eq!((runs(&p), r.receipts[0].detail.as_str()), (2, "confirmed by this run"));
    let recorded = list_receipts(&p.dir(), None).items[0].receipt.timestamp;
    let (ran, r) = again(&p);
    assert!(r.accepted && !ran, "a current receipt was enough");
    // Reuse, the time of the real run and its coverage are reported. A sample stays a sample.
    let item = &r.items[0];
    assert_eq!((item.reused, item.coverage), (Some(recorded), Some(Coverage::Sampled)));
    assert_eq!(item.detail, Some(format!("sampled; not run again: receipt of {}", receipt::utc(recorded))));
    // Trust is still needed.
    assert_eq!(statuses(&p.check(&EvidenceOptions { trusted: false, ..reuse() })), [Status::Blocked]);
    p.write("state.txt", "2");
    reruns(&p, "input state.txt changed");
    assert_eq!(runs(&p), 3);
    // Other review settings are another check.
    let before = runs(&p);
    p.check(&EvidenceOptions { depth: Depth::Levels(1), ..reuse() });
    assert_eq!(runs(&p), before + 1);
}

#[test]
fn without_complete_inputs_a_receipt_is_never_reused() {
    let p = project();
    // A list of inputs that did not change says nothing about files that are not on it.
    for extra in ["\"inputs_complete\":false", "\"notes\":\"n\""] {
        p.write("extra", extra);
        p.check(&trusted());
        reruns(&p, "does not declare its inputs complete");
    }
    p.double("verify", "echo run >> runs");
    p.check(&trusted());
    reruns(&p, "does not declare its inputs complete");
}

/// Reports every file in `plugins`, as a set and one by one.
const DISCOVERING: &str = r#"echo run >> runs
files=$(find plugins -name '*.py' | sort)
members=$(printf '"%s",' $files); inputs=
for f in $files; do inputs="$inputs{\"path\":\"$f\",\"sha256\":\"$(sha256sum "$f" | cut -d' ' -f1)\"},"; done
[ -n "$SKIP" ] && inputs=
printf '{"version":2,"status":"pass","inputs_complete":true,"inputs":[%s],"input_sets":[{"directory":"./plugins","pattern":"*.py","recursive":true,"members":[%s]}]}' "${inputs%,}" "${members%,}" > "$PUDDING_RESULT""#;

#[test]
fn a_discovered_set_of_files_is_looked_at_again() {
    let p = project();
    p.double("verify", DISCOVERING);
    p.write("plugins/a.py", "a");
    p.write("plugins/deep/b.py", "b");
    let settle = || {
        assert!(p.check(&trusted()).accepted);
        let (ran, r) = again(&p);
        assert!(!ran && r.accepted, "{:?}", r.items);
    };
    settle();
    p.write("plugins/notes.txt", "not in the set");
    assert!(!again(&p).0);

    p.write("plugins/deep/new.py", "c");
    assert_eq!(state(&p, &trusted()).1, "the files *.py in plugins changed: plugins/deep/new.py is new");
    reruns(&p, "plugins/deep/new.py is new");
    settle();
    p.write("plugins/deep/b.py", "changed below");
    reruns(&p, "input plugins/deep/b.py changed");
    settle();
    std::fs::remove_file(p.dir().join("plugins/a.py")).unwrap();
    reruns(&p, "plugins/a.py cannot be read");
    settle();
    // What cannot be looked at again is no ground for reuse, and none for calling the receipt stale.
    std::os::unix::fs::symlink(p.dir().join("src"), p.dir().join("plugins/linked")).unwrap();
    std::fs::create_dir(p.dir().join("src")).unwrap();
    assert_eq!(state(&p, &trusted()).0, ReceiptStatus::Matched);
    reruns(&p, "plugins/linked is a link to a directory");
    std::fs::remove_file(p.dir().join("plugins/linked")).unwrap();
    // A member whose content is not recorded.
    p.double("verify", &DISCOVERING.replace("[ -n \"$SKIP\" ] && ", ""));
    p.check(&trusted());
    reruns(&p, "its content is not recorded");
}

#[test]
fn a_later_unsuccessful_run_bars_the_older_pass() {
    let p = project();
    for (bad, word) in [("exit 1", "failed"), ("echo '{' > \"$PUDDING_RESULT\"", "inconclusive")] {
        p.double("verify", REPORTING);
        p.check(&trusted());
        assert!(!again(&p).0);
        p.double("verify", bad);
        assert!(!p.check(&trusted()).accepted);
        // The checker is what it was, and its old pass is still on disk.
        p.double("verify", REPORTING);
        assert_eq!(state(&p, &trusted()), (ReceiptStatus::Stale, format!("the last run was {word}")));
        reruns(&p, &format!("the last run was {word}"));
        assert!(!again(&p).0, "the new pass counts");
    }
}

/// Rewrites a stored receipt together with its digest, as another version or build would have left it.
fn rewrite(p: &Project, change: impl Fn(&mut Json)) {
    let file = p.dir().join(receipt::DIRECTORY).join(&p.stored()[0]);
    let mut json = Json::parse(&std::fs::read_to_string(&file).unwrap()).unwrap();
    change(&mut json);
    let members = json.as_object().unwrap().iter().filter(|(k, _)| k != "digest").cloned().collect();
    let mut json = Json::Object(members);
    let digest = pudding_util::sha256::hex(pudding_util::sha256::sha256(json.to_compact()));
    json.set("digest", digest);
    std::fs::write(&file, json.to_pretty()).unwrap();
}

#[test]
fn receipts_of_other_builds_and_formats_are_not_reused() {
    let p = project();
    p.check(&trusted());
    rewrite(&p, |_| ());
    assert!(!again(&p).0, "the same content");
    rewrite(&p, |j| j.set("build", "0".repeat(64)));
    reruns(&p, "another build of pudding");
    rewrite(&p, |j| j.set("version", 1));
    assert!(state(&p, &trusted()).1.contains("receipt format 1 is not 2"));
    reruns(&p, "receipt format 1 is not 2");
}

const NOT_ON_RECORD: &str = "no matching run of this user is on record";

/// PD-18: a digest that fits does not make a receipt the user's own, whatever was edited.
#[test]
fn a_forged_receipt_is_not_reused() {
    let p = project();
    let settle = || {
        // An honest run would not replace a forged baseline that claims more.
        let _ = std::fs::remove_dir_all(p.dir().join(receipt::DIRECTORY));
        p.check(&trusted());
        assert!(!again(&p).0, "the user's own run is good enough");
    };
    // What the check found.
    settle();
    rewrite(&p, |j| j.set("reported_coverage", "exhaustive"));
    reruns(&p, NOT_ON_RECORD);
    // Its inputs.
    settle();
    let sha = |text: &str| pudding_util::sha256::hex(pudding_util::sha256::sha256(text));
    p.write("state.txt", "2");
    rewrite(&p, |j| *j = Json::parse(&j.to_compact().replace(&sha("1"), &sha("2"))).unwrap());
    reruns(&p, NOT_ON_RECORD);
    // The settings.
    settle();
    rewrite(&p, |j| j.set("depth", 1));
    let before = runs(&p);
    p.check(&EvidenceOptions { depth: Depth::Levels(1), ..reuse() });
    assert_eq!(runs(&p), before + 1);
    // The checker, which now objects.
    settle();
    p.double("verify", "echo run >> runs; exit 1");
    let program = p.runner().identify("verify", &p.dir()).unwrap();
    rewrite(&p, |j| j.set("program_sha256", program.as_str()));
    assert_eq!(state(&p, &trusted()).0, ReceiptStatus::Matched, "nothing in the receipt gives it away");
    let (ran, r) = again(&p);
    assert_eq!((ran, statuses(&r), r.accepted), (true, vec![Status::Failed], false));
}

#[test]
fn without_the_receipt_of_a_failure_the_older_pass_stays_barred() {
    let p = project();
    p.check(&trusted());
    p.double("verify", "exit 1");
    assert!(!p.check(&trusted()).accepted);
    let failure = p.stored().into_iter().find(|name| name.ends_with(".latest.json")).unwrap();
    std::fs::remove_file(p.dir().join(receipt::DIRECTORY).join(failure)).unwrap();
    p.double("verify", REPORTING);
    assert_eq!(state(&p, &trusted()).0, ReceiptStatus::Matched);
    reruns(&p, NOT_ON_RECORD);
}

/// The same program in another place may find other files beside it.
#[test]
fn a_checker_in_another_place_runs_again() {
    let p = project();
    p.check(&trusted());
    let bin = p.dir().with_file_name("other");
    std::fs::create_dir(&bin).unwrap();
    script(&bin.join("verify"), REPORTING);
    let a = p.analysis();
    let options = EvidenceOptions { records: Some(p.records()), ..reuse() };
    let elsewhere = ProcessRunner { search_path: Some(bin.into()) };
    let r = evaluate_with(a.model.as_ref().unwrap(), &a.sources, &options, &SupportMap::new(), &elsewhere);
    assert_eq!((runs(&p), r.items[0].reused), (2, None));
}

#[test]
fn an_argument_that_names_a_new_file_is_a_new_input() {
    let p = project();
    std::fs::remove_file(p.dir().join("data.txt")).unwrap();
    p.check(&trusted());
    assert!(!again(&p).0);
    p.write("data.txt", "d");
    reruns(&p, "input data.txt is new");
}

#[test]
fn records_count_only_where_nobody_else_can_write() {
    use std::os::unix::fs::{symlink, PermissionsExt};
    let p = project();
    let beside = |name: &str| p.dir().with_file_name(name);
    let open = beside("open");
    std::fs::create_dir(&open).unwrap();
    std::fs::set_permissions(&open, std::fs::Permissions::from_mode(0o777)).unwrap();
    symlink(beside("own"), beside("link")).unwrap();
    for (dir, counts) in [(beside("own"), true), (p.dir().join("state"), false), (open, false), (beside("link"), false)]
    {
        let options = EvidenceOptions { records: Some(dir.clone()), ..reuse() };
        p.check(&EvidenceOptions { reuse_receipts: false, ..options.clone() });
        let before = runs(&p);
        assert!(p.check(&options).accepted);
        assert_eq!(runs(&p) == before, counts, "{}", dir.display());
    }
    let mode = std::fs::metadata(beside("own")).unwrap().permissions().mode();
    assert_eq!(mode & 0o777, 0o700);
}

/// D89: the annotation asks, the checker answers.
#[test]
fn an_exhaustive_request_needs_a_report() {
    let p = project();
    p.write("main.pudding", NAMED.replace("evidence shell", "evidence exhaustive shell"));
    p.write("coverage", "exhaustive");
    let r = p.check(&trusted());
    let (item, full) = (&r.items[0], Some(Coverage::Exhaustive));
    assert_eq!((item.status, item.requested, item.reported, item.coverage), (Status::Passed, full, full, full));
    let json = list_receipts(&p.dir(), None).items[0].receipt.to_json();
    let member = |k: &str| json.get(k).unwrap().as_str().unwrap().to_string();
    assert_eq!((member("requested_coverage"), member("reported_coverage")), ("exhaustive".into(), "exhaustive".into()));
    // A receipt that rests on the annotation alone is not relied on.
    rewrite(&p, |j| j.set("reported_coverage", Json::Null));
    assert!(state(&p, &trusted()).1.contains("is not confirmed"));
    reruns(&p, "is not confirmed");

    p.double("verify", "echo run >> runs");
    let r = p.check(&trusted());
    let item = &r.items[0];
    assert_eq!((item.status, item.requested, item.reported, item.coverage), (Status::Inconclusive, full, None, None));
    assert!(!r.accepted);
}

#[test]
fn every_binding_makes_a_receipt_stale() {
    let p = project();
    let fresh = |p: &Project| {
        p.write("main.pudding", NAMED);
        p.write("state.txt", "1");
        p.write("data.txt", "d");
        p.double("verify", REPORTING);
        assert!(p.check(&trusted()).accepted);
        assert_eq!(state(p, &trusted()).0, ReceiptStatus::Matched);
    };
    let edits: &[(&str, &str, &str)] = &[
        ("claim", "self.~e() or !self.~e()", "!self.~e() or self.~e()"),
        ("arguments", "\"data.txt\"", "\"data.txt\", \"--all\""),
        ("exhaustive", "evidence shell", "evidence exhaustive shell"),
        ("resolves", "opaque \"E\"", "opaque \"Other\""),
        ("declaring file", "entity Q:", "# comment\nentity Q:"),
    ];
    for (word, from, to) in edits {
        fresh(&p);
        p.write("main.pudding", NAMED.replace(from, to));
        let (status, detail) = state(&p, &trusted());
        assert_eq!(status, ReceiptStatus::Stale, "{word}: {detail}");
        assert!(detail.contains(word), "{word}: {detail}");
    }
    for (file, text) in [("state.txt", "2"), ("data.txt", "e")] {
        fresh(&p);
        p.write(file, text);
        assert_eq!(state(&p, &trusted()), (ReceiptStatus::Stale, format!("input {file} changed")));
    }
    fresh(&p);
    p.double("verify", "exit 0");
    assert_eq!(state(&p, &trusted()), (ReceiptStatus::Stale, "the checker program changed".into()));
    fresh(&p);
    for options in [
        EvidenceOptions { review: Review::Source, ..trusted() },
        EvidenceOptions { depth: Depth::Levels(3), ..trusted() },
    ] {
        assert_eq!(state(&p, &options), (ReceiptStatus::Stale, "the review settings changed".into()));
    }
}

#[test]
fn another_role_selection_makes_a_receipt_stale() {
    let source = r#"abstract entity Store:
    abstract attribute ~has(self)

entity Red(Store):
    attribute ~has(self) := opaque "Red"

entity Blue(Store):
    attribute ~has(self) := opaque "Blue"

entity User:
    uses Red as Store
    attribute ~e(self) := opaque "E"
    requires ~safe := self.~e() or !self.~e()
        :: evidence shell("verify")
"#;
    let p = Project::new(source);
    p.double("verify", "cp \"$PUDDING_CONTEXT\" context.json");
    assert!(p.check(&trusted()).accepted);
    assert!(p.read("context.json").contains("\"implementation\": \"Red\""), "{}", p.read("context.json"));
    p.write("main.pudding", source.replace("uses Red", "uses Blue"));
    let (status, detail) = state(&p, &trusted());
    assert_eq!(status, ReceiptStatus::Stale);
    assert!(detail.contains("role selections"), "{detail}");
}

#[test]
fn edited_arguments_replace_the_old_receipt() {
    let p = project();
    p.check(&trusted());
    p.write("main.pudding", NAMED.replace("\"data.txt\"", "\"state.txt\""));
    let r = p.check(&trusted());
    assert!(
        r.receipts[0].detail.contains("renewed") && r.receipts[0].detail.contains("arguments"),
        "{:?}",
        r.receipts[0]
    );
    assert_eq!(p.stored().len(), 1);
}

#[test]
fn a_weaker_run_does_not_replace_the_baseline() {
    let p = project();
    p.write("coverage", "exhaustive");
    p.check(&trusted());
    let baseline = p.stored();
    p.write("coverage", "sampled");
    let r = p.check(&trusted());
    assert_eq!(statuses(&r), [Status::Passed]);
    assert!(r.receipts[0].detail.contains("weaker") && r.receipts[0].detail.contains("sampled instead of exhaustive"));
    let list = |p: &Project| list_receipts(&p.dir(), None).items;
    assert_eq!(p.stored().len(), 2);
    let kept = list(&p).into_iter().find(|s| s.baseline).unwrap();
    assert_eq!(
        (kept.file.file_name().unwrap().to_str().unwrap(), kept.receipt.coverage()),
        (baseline[0].as_str(), Coverage::Exhaustive)
    );

    let r = p.check(&EvidenceOptions { review: Review::Scoped, depth: Depth::Levels(1), ..trusted() });
    let detail = &r.receipts[0].detail;
    assert!(detail.contains("depth 1 instead of all") && detail.contains("review scoped instead of graph"), "{detail}");
    // An equally strong run replaces it and clears the weaker record.
    p.write("coverage", "exhaustive");
    p.check(&trusted());
    assert_eq!(p.stored(), baseline);
}

#[test]
fn a_failed_run_withdraws_support_without_refuting_anything() {
    let p = project();
    p.check(&trusted());
    p.write("main.pudding", NAMED);
    p.double("verify", "echo broken >&2; exit 1");
    let r = p.check(&trusted());
    assert_eq!(statuses(&r), [Status::Failed]);
    assert_eq!(r.receipts[0].status, ReceiptStatus::Stale);
    assert!(!r.accepted);
    let all = list_receipts(&p.dir(), None).items;
    let failed = all.iter().find(|s| !s.baseline).unwrap();
    assert_eq!(failed.receipt.result, Status::Failed);
    assert!(failed.receipt.failure.as_ref().unwrap().contains("broken"));
    assert!(all.iter().any(|s| s.baseline && s.receipt.result == Status::Passed));
    let everything = format!("{:?} {}", r, failed.receipt.to_json()).to_lowercase();
    for word in ["refute", "violat", "contradict"] {
        assert!(!everything.contains(word));
    }
    // Restoring the checker does not bring the old receipt back into use: the failure is newer.
    p.double("verify", REPORTING);
    let before = runs(&p);
    assert_eq!(state(&p, &trusted()), (ReceiptStatus::Stale, "the last run was failed".into()));
    // A weaker pass does not hide the failure either.
    p.check(&EvidenceOptions { review: Review::Scoped, ..trusted() });
    assert!(p.check(&reuse()).accepted);
    assert_eq!(runs(&p), before + 2);
    assert_eq!(state(&p, &trusted()).0, ReceiptStatus::Matched);
}

#[test]
fn results_for_other_files_are_stale() {
    let p = project();
    let wrong = "a".repeat(64);
    p.double("verify", &format!(r#"printf '{{"version":2,"status":"pass","inputs":[{{"path":"state.txt","sha256":"{wrong}"}}]}}' > "$PUDDING_RESULT""#));
    let r = p.check(&trusted());
    assert_eq!(statuses(&r), [Status::Stale]);
    assert!(!r.accepted);
    // So is a result obtained while the declaring file was edited.
    p.double("verify", "echo '# late' >> main.pudding");
    assert_eq!(statuses(&p.check(&trusted())), [Status::Stale]);
}

#[test]
fn damaged_and_misplaced_receipts_are_not_used() {
    let p = project();
    p.check(&trusted());
    let file = p.dir().join(receipt::DIRECTORY).join(&p.stored()[0]);
    let text = std::fs::read_to_string(&file).unwrap();
    std::fs::write(&file, text.replace("\"reported_coverage\": \"sampled\"", "\"reported_coverage\": \"exhaustive\""))
        .unwrap();
    let (status, detail) = state(&p, &trusted());
    assert_eq!(status, ReceiptStatus::Stale);
    assert!(detail.contains("digest"), "{detail}");
    std::fs::remove_file(&file).unwrap();
    std::fs::write(file.with_file_name("0123.json"), text).unwrap();
    assert_eq!(state(&p, &trusted()).0, ReceiptStatus::Missing);
    let found = list_receipts(&p.dir(), None);
    assert!(found.items.is_empty() && found.damaged.len() == 1);
}

/// Both hold a valid receipt, so they would be used if they were read. An endless file in their
/// place would use up all memory, which is no way for a test to fail.
#[test]
fn a_receipt_that_is_too_large_or_a_link_is_not_read() {
    let p = project();
    p.check(&trusted());
    let file = p.dir().join(receipt::DIRECTORY).join(&p.stored()[0]);
    let text = std::fs::read_to_string(&file).unwrap();
    let refused = |why: &str| {
        let found = list_receipts(&p.dir(), None);
        assert!(found.items.is_empty() && found.damaged[0].1.contains(why), "{why}: {found:?}");
        let (status, detail) = state(&p, &trusted());
        assert!(status == ReceiptStatus::Stale && detail.contains(why), "{why}: {detail}");
    };
    std::fs::write(&file, format!("{text}{}", " ".repeat(16 << 20))).unwrap();
    refused("larger than");
    std::fs::remove_file(&file).unwrap();
    p.write("elsewhere", text);
    std::os::unix::fs::symlink("../elsewhere", &file).unwrap();
    refused("symbolic link");
}

/// `/dev/null` stands for a device that never ends.
#[test]
fn an_input_that_is_no_regular_file_is_not_read() {
    let p = project();
    p.check(&trusted());
    let file = p.dir().join(receipt::DIRECTORY).join(&p.stored()[0]);
    let mut r = list_receipts(&p.dir(), None).items.remove(0).receipt;
    r.inputs[0].path = "/dev/null".into();
    r.inputs[0].sha256 = pudding_util::sha256::hex(pudding_util::sha256::sha256(""));
    std::fs::write(&file, r.to_json().to_pretty()).unwrap();
    assert_eq!(state(&p, &trusted()), (ReceiptStatus::Stale, "input /dev/null cannot be read".into()));
}

#[test]
fn receipts_are_not_kept_behind_links() {
    let p = project();
    let directory = p.dir().join(receipt::DIRECTORY);
    let outside = p.dir().with_file_name("outside");
    let refused = |r: EvidenceReport| {
        let detail = &r.receipts[0].detail;
        assert!(detail.contains("cannot be stored") && detail.contains("symbolic link"), "{detail}");
        assert!(r.accepted, "the check itself passed");
    };
    std::fs::create_dir(&outside).unwrap();
    std::os::unix::fs::symlink(&outside, &directory).unwrap();
    refused(p.check(&trusted()));
    assert_eq!(std::fs::read_dir(&outside).unwrap().count(), 0);

    // What is there already is not read either.
    std::fs::remove_file(&directory).unwrap();
    p.check(&trusted());
    std::fs::remove_dir(&outside).unwrap();
    std::fs::rename(&directory, &outside).unwrap();
    std::os::unix::fs::symlink(&outside, &directory).unwrap();
    let found = list_receipts(&p.dir(), None);
    assert!(found.items.is_empty() && found.damaged[0].1.contains("symbolic link"), "{found:?}");

    // The same for a link in the place of one receipt.
    std::fs::remove_file(&directory).unwrap();
    std::fs::rename(&outside, &directory).unwrap();
    let file = directory.join(&p.stored()[0]);
    std::fs::remove_file(&file).unwrap();
    std::os::unix::fs::symlink("../data.txt", &file).unwrap();
    refused(p.check(&trusted()));
    assert!(file.is_symlink() && p.read("data.txt") == "d");
}

#[test]
fn receipts_survive_a_round_trip_and_filter_by_claim() {
    let p = project();
    p.check(&trusted());
    let a = p.analysis();
    let model = a.model.as_ref().unwrap();
    let key = |id: &str| subject::describe(model, &a.sources, id, None).key();
    let found = list_receipts(&p.dir(), Some(&key("Q.safe")));
    assert_eq!(found.items.len(), 1);
    let r = &found.items[0].receipt;
    assert_eq!(Receipt::from_json(&r.to_json()).as_ref(), Ok(r));
    assert_eq!(r.mapping.to_compact(), r#"{"e":"flag"}"#);
    assert!(list_receipts(&p.dir(), Some(&key("Q.e"))).items.is_empty());
}

#[test]
fn dates() {
    for (seconds, text) in [
        (0, "1970-01-01T00:00:00Z"),
        (951_782_400, "2000-02-29T00:00:00Z"),
        (1_798_533_000, "2026-12-29T08:30:00Z"),
        (4_107_542_399, "2100-02-28T23:59:59Z"),
    ] {
        assert_eq!(receipt::utc(seconds), text);
    }
}

// ---- What the rules of the language mean ----

const GRANT: &str = r#"entity Regulator:
    pass

private model Banking:
    permits Regulator invokes self
        :: evidence shell("verify")

    private entity Account:
        permits Regulator invokes self.freeze
        private action freeze():
            pass
"#;

fn status(p: &Project) -> (ReceiptStatus, String) {
    let a = p.analysis();
    let m = a.model.as_ref().unwrap_or_else(|| panic!("{:#?}", a.diagnostics));
    let all = inspect_receipts(m, &a.sources, &trusted(), &SupportMap::new(), &p.runner());
    let r = all.into_iter().find(|r| r.annotation.is_some()).unwrap();
    (r.status, r.detail)
}

/// The text of the grant is the same, but a mark elsewhere takes a gate out of its reach.
#[test]
fn a_policy_receipt_is_bound_to_what_the_grant_opens() {
    let p = Project::new(GRANT);
    p.double("verify", "true");
    assert!(p.check(&trusted()).accepted);
    assert_eq!(status(&p).0, ReceiptStatus::Matched);
    p.write("main.pudding", GRANT.replace("private entity Account", "entity Account"));
    let (status, detail) = status(&p);
    assert_eq!(status, ReceiptStatus::Stale);
    assert!(detail.contains("what the claim resolves to changed"), "{detail}");
}

/// The source stays the same, and its meaning got a new name. Receipts from before name another one or none,
/// and only a real run makes a current one.
#[test]
fn receipts_of_other_semantics_are_stale() {
    let p = Project::new(NAMED);
    p.double("verify", "true");
    assert!(p.check(&trusted()).accepted);
    assert_eq!(status(&p).0, ReceiptStatus::Matched);
    let file = p.dir().join(receipt::DIRECTORY).join(&p.stored()[0]);
    let new = Receipt::from_json(&Json::parse(&std::fs::read_to_string(&file).unwrap()).unwrap()).unwrap();
    let line = format!("\nrules: {SEMANTICS}");
    assert_eq!(new.binding.resolved.matches(&line).count(), 1, "{}", new.binding.resolved);
    let before = "\nrules of access: stage 4\nsemantics: access-reviewed-2026-12-30.3";
    for before in ["", before, "\nrules: semantics 2026-12-31.1", "\nrules: semantics 2026-12-31.3"] {
        let mut old = new.clone();
        old.binding.resolved = old.binding.resolved.replace(&line, before);
        std::fs::write(&file, old.to_json().to_compact()).unwrap();
        let (status, detail) = status(&p);
        assert!(status == ReceiptStatus::Stale && detail.contains("what the claim resolves to changed"), "{detail}");
    }
    assert!(p.check(&trusted()).accepted);
    assert_eq!(status(&p).0, ReceiptStatus::Matched);
}
