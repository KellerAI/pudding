//! `scope`, `explain`, `why-not` and `ways` as a user sees them.

use pudding_cli::golden::TempDir;
use pudding_cli::report::{OpenOutcome, Report, Verdict::*};
use pudding_util::Json;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn pd(args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_pudding")).args(args).current_dir(repo()).output().unwrap();
    let text = |b| String::from_utf8(b).unwrap();
    (out.status.code().unwrap(), text(out.stdout), text(out.stderr))
}

/// The `result` of a command that has to exit with `code`.
fn result(code: i32, args: &[&str]) -> Json {
    let (got, out, err) = pd(&[args, &["--json"]].concat());
    assert_eq!(got, code, "{args:?}: {out}{err}");
    at(&Json::parse(&out).unwrap(), "result").clone()
}

fn at<'j>(j: &'j Json, path: &str) -> &'j Json {
    path.split('.')
        .fold(j, |j, key| j.get(key).unwrap_or_else(|| panic!("no `{key}` of `{path}` in {}", j.to_compact())))
}

fn list<'j>(j: &'j Json, path: &str) -> &'j [Json] {
    at(j, path).as_array().unwrap_or_else(|| panic!("`{path}` is no list"))
}

fn text<'j>(j: &'j Json, path: &str) -> &'j str {
    at(j, path).as_str().unwrap_or_else(|| panic!("`{path}` is no string"))
}

fn words(j: &Json, path: &str) -> Vec<String> {
    list(j, path).iter().map(|x| x.as_str().unwrap().to_string()).collect()
}

fn ids(j: &Json, path: &str) -> Vec<String> {
    list(j, path).iter().map(|x| text(x, "id").to_string()).collect()
}

const QUEUE: &str = "examples/queue.pudding";
const TWO: &str = "crates/pd/tests/models/two-supports.pudding";
const UNLISTED: &str = "tests/conformance/03-unlisted-writer/after.pudding";
const ALIAS: &str = "tests/conformance/01-rename-and-include";

// ---- explain ----

#[test]
fn a_proof_is_explained_by_kind() {
    let r = result(0, &["explain", QUEUE, "Queue.consistent"]);
    assert_eq!(text(&list(&r, "claims")[0], "verdict"), "Satisfied");
    assert_eq!(at(&r, "supports.minimal"), &Json::Bool(true));
    assert_eq!(ids(&r, "supports.guarantees"), ["Queue.start"]);
    assert_eq!(ids(&r, "supports.contracts"), ["Queue.push#ensures[1]", "Queue.pop#ensures[1]"]);
    assert_eq!(ids(&r, "supports.frames"), ["Queue.push#changes[1]", "Queue.pop#changes[1]"]);
    assert_eq!(ids(&r, "supports.policies"), ["root#blocks[1]"]);
    assert_eq!(ids(&r, "supports.inventories"), ["Queue#closed[1]", "Queue#closed[2]"]);
    assert!(list(&r, "supports.seals").is_empty());
    let start = &list(&r, "supports.guarantees")[0];
    assert!(text(start, "assumption").starts_with("Every queue starts empty with room"));
    assert_eq!(text(start, "evidence.status"), "missing");
    assert_eq!(at(start, "span.line").to_compact(), "5");
    // `Queue` is there because both range over all queues.
    assert_eq!(words(start, "bears_on"), ["Queue.empty", "Queue.full", "Queue"]);
    assert_eq!(ids(&r, "definitions"), ["Queue.empty", "Queue.full"]);
    assert_eq!(at(&r, "failure"), &Json::Null);

    let (_, out, _) = pd(&["explain", QUEUE, "Queue.consistent"]);
    assert!(out.contains("ASSUMPTION: Every queue starts empty with room"), "{out}");
}

#[test]
fn a_failure_is_explained_by_its_class() {
    for (file, id) in
        [("examples/intent.pudding", "Job.oneOwner"), ("examples/inventory.pudding", "Warehouse.coverage")]
    {
        let r = result(0, &["explain", file, id]);
        assert_eq!(text(&r, "failure.class"), "reachable-violation", "{id}");
        assert_eq!(text(&r, "failure.judgment.name"), "base");
        assert_eq!(list(&r, "failure.counterexample.worlds").len(), 1);
        assert_eq!(at(&r, "supports"), &Json::Null);
    }
    // A step that defeats the induction is not presented as a counterexample.
    let dir = TempDir::new("explain").unwrap();
    let file = dir.path().join("gap.pudding");
    fs::write(&file, GAP).unwrap();
    let r = result(0, &["explain", file.to_str().unwrap(), "Pair.calm"]);
    assert_eq!(text(&r, "failure.class"), "induction-gap");
    assert_eq!(at(&r, "failure.counterexample"), &Json::Null);
    let (_, out, _) = pd(&["explain", file.to_str().unwrap(), "Pair.calm"]);
    assert!(out.contains("proves nothing either way"), "{out}");
}

/// `a` never holds, but only because `b` never does, which the claim does not say.
const GAP: &str = "\
entity Pair:
    attribute ~a(self) := opaque \"a\"
    attribute ~b(self) := opaque \"b\"

    ensures ~start := (!self.~a() and !self.~b()) if (first or new(self))
    requires ~calm := !self.~a()

    action shift():
        rejects if !self.~b()
        changes only self.~a()

    closes action *
";

#[test]
fn premises_and_methods_can_be_explained() {
    let r = result(0, &["explain", QUEUE, "Queue#closed[1]"]);
    assert_eq!(at(&r, "premise"), &Json::Bool(true));
    assert_eq!(words(&r, "used_by"), ["Queue.consistent"]);
    let r = result(0, &["explain", QUEUE, "Queue.push"]);
    assert_eq!(text(&r, "feasibility.status"), "feasible");
    // Conformance row 3: the unlisted writer cannot keep its promise.
    let r = result(0, &["explain", UNLISTED, "Queue.reset"]);
    assert_eq!(text(&r, "feasibility.status"), "conflicted");
    assert_eq!(text(&r, "failure.class"), "infeasible");
}

#[test]
fn a_removed_path_changes_the_witness_and_not_the_safety_proof() {
    // Conformance row 11.
    let file = |with: &str| format!("tests/conformance/11-only-path/{with}-close.pudding");
    let safe = |f: &str| text(&list(&result(0, &["explain", f, "neverJammed"]), "claims")[0], "verdict").to_string();
    assert_eq!((safe(&file("with")), safe(&file("without"))), ("Satisfied".into(), "Satisfied".into()));
    let routes = |f: &str| result(0, &["ways", f, "Latch.closedNow", "--routes"]);
    let r = routes(&file("with"));
    assert_eq!(words(&list(&r, "routes")[0], "actors"), ["Latch.close"]);
    assert_eq!(at(&list(&r, "routes")[0], "witnessed"), &Json::Bool(true));
    assert!(list(&routes(&file("without")), "routes").is_empty());
}

// ---- IDs ----

#[test]
fn ids_resolve_exactly_or_by_an_unambiguous_end() {
    for asked in ["Queue.consistent", "consistent"] {
        assert_eq!(text(&result(0, &["explain", QUEUE, asked]), "id"), "Queue.consistent");
    }
    assert_eq!(text(&result(0, &["explain", QUEUE, "push#ensures[1]"]), "id"), "Queue.push#ensures[1]");

    let dir = TempDir::new("ids").unwrap();
    let file = dir.path().join("two.pudding");
    fs::write(&file, "entity A:\n    ensures same := true\nentity B:\n    ensures same := true\n").unwrap();
    let file = file.to_str().unwrap();
    let (code, _, err) = pd(&["explain", file, "same"]);
    assert!(code == 3 && err.contains("ambiguous") && err.contains("A.same") && err.contains("B.same"), "{err}");
    let (code, _, err) = pd(&["explain", file, "nothing"]);
    assert!(code == 3 && err.contains("no claim `nothing`"), "{err}");
    for bad in ["Queue.~consistent", "Queue.push()"] {
        assert_eq!(pd(&["explain", QUEUE, bad]).0, 3);
    }
}

// ---- why-not ----

#[test]
fn why_not_shows_the_start() {
    for (file, id) in
        [("examples/intent.pudding", "Job.oneOwner"), ("examples/inventory.pudding", "Warehouse.coverage")]
    {
        let r = result(0, &["why-not", file, id]);
        assert_eq!(text(&r, "claim.verdict"), "Violated");
        assert_eq!(text(&list(&r, "failure.counterexample.worlds")[0], "label"), "start");
        assert!(list(&r, "trials").is_empty());
        assert!(!list(&r, "suggestions").is_empty());
        assert!(list(&r, "suggestions").iter().all(|s| at(s, "tested") == &Json::Bool(false)));
    }
    let r = result(0, &["why-not", QUEUE, "Queue.consistent"]);
    assert_eq!(at(&r, "failure"), &Json::Null);
}

/// Changes of a trial, whether they prove the claim, and whether they are a remedy.
fn trials(r: &Json) -> Vec<(Vec<String>, bool, bool)> {
    let yes = |t: &Json, k: &str| at(t, k) == &Json::Bool(true);
    let one = |t: &Json| {
        (
            list(t, "changes").iter().map(|c| format!("{} {}", text(c, "change"), text(c, "id"))).collect(),
            yes(t, "proves_claim"),
            yes(t, "verified_remedy"),
        )
    };
    list(r, "trials").iter().map(one).collect()
}

#[test]
fn a_remedy_is_verified_against_everything() {
    // Two withdrawn bounds, and neither is enough alone.
    let r = result(
        0,
        &["why-not", QUEUE, "Queue.consistent", "--without", "Queue#closed[1]", "--without", "root#blocks[1]"],
    );
    let got = trials(&r);
    assert_eq!(got.len(), 3);
    assert!(got[..2].iter().all(|(_, proves, remedy)| !proves && !remedy));
    assert_eq!(got[2], (vec!["restore root#blocks[1]".into(), "restore Queue#closed[1]".into()], true, true));
    let names: Vec<&str> = list(&list(&r, "trials")[2], "rechecked").iter().map(|c| text(c, "name")).collect();
    assert_eq!(names, ["independence", "consistency", "feasibility", "other goals", "meaning", "actions", "witnesses"]);

    // Both blocks prove the goal. The first does so by making the relay impossible to invoke, which
    // costs a witness, so only the second is a remedy.
    let r = result(
        0,
        &[
            "why-not",
            TWO,
            "Blob.safe",
            "--without",
            "root#blocks[2]",
            "--without",
            "root#blocks[3]",
            "--candidates",
            "root#blocks[2],root#blocks[3]",
        ],
    );
    assert_eq!(
        trials(&r),
        [(vec!["restore root#blocks[2]".into()], true, false), (vec!["restore root#blocks[3]".into()], true, true)]
    );
    assert!(
        words(&list(&r, "trials")[0], "problems")[0].contains("witnesses: no history with a success of Relay.forward")
    );
    assert_eq!(words(&r, "action.actors"), ["Relay.forward", "Blob.store"]);
    assert_eq!(words(&r, "action.changes"), ["Blob.stored"]);
}

#[test]
fn assuming_the_goal_is_no_remedy() {
    let (code, _, err) = pd(&["why-not", QUEUE, "Queue.consistent", "--candidates", "Queue.consistent"]);
    assert!(code == 3 && err.contains("is the goal"), "{err}");

    let dir = TempDir::new("assume").unwrap();
    let file = dir.path().join("same.pudding");
    fs::write(&file, "entity Job:\n    attribute ~done(self) := opaque \"done\"\n    requires ~goal := self.~done()\n    ensures ~wish := self.~done()\n").unwrap();
    let r = result(
        0,
        &["why-not", file.to_str().unwrap(), "Job.goal", "--without", "Job.wish", "--candidates", "Job.wish"],
    );
    assert_eq!(trials(&r), [(vec!["restore Job.wish".into()], true, false)]);
    assert!(words(&list(&r, "trials")[0], "problems")[0].contains("assume the goal"));
}

#[test]
fn a_change_that_costs_another_goal_is_no_remedy() {
    let dir = TempDir::new("cost").unwrap();
    let file = dir.path().join("cost.pudding");
    // The inventory keeps `reset` from its promise and is all that keeps strangers from `~empty`.
    let source = "\
entity Queue:
    attribute ~empty(self) := opaque \"No elements\"

    ensures ~start := !self.~empty() if (first or new(self))
    requires ~used := !self.~empty()

    closed * changes Queue.~empty():
        Queue.push changes Queue.~empty()

    action push():
        changes only self.~empty()
        ensures !self.~empty()

    action reset():
        accepts if true
        never invokes *
        ensures self.~empty()
";
    fs::write(&file, source).unwrap();
    let r = result(0, &["why-not", file.to_str().unwrap(), "Queue.reset"]);
    assert_eq!(text(&r, "failure.class"), "infeasible");
    let t = trials(&r);
    assert_eq!(t.len(), 1);
    assert_eq!((t[0].0.as_slice(), t[0].2), (["withdraw Queue#closed[1]".to_string()].as_slice(), false));
    assert!(
        t[0].1 && words(&list(&r, "trials")[0], "problems").iter().any(|p| p.contains("no longer proved: Queue.used")),
        "{}",
        at(&r, "trials").to_compact()
    );
}

// ---- ways ----

/// `P and C and D and (R or F)`: the frame of the auditor, the inventory, the block on calls of `store`, and one of two blocks on
/// the relay.
const P: &str = "Auditor.probe#changes[1]";
const C: &str = "Blob#closed[1]";
const D: &str = "root#blocks[1]";
const R: &str = "root#blocks[2]";
const F: &str = "root#blocks[3]";

fn supports(args: &[&str]) -> (Vec<Vec<String>>, bool) {
    let r = result(0, &[&["ways", TWO, "Blob.safe", "--supports"], args].concat());
    let mut all: Vec<Vec<String>> = list(&r, "supports").iter().map(|s| words(s, "ids")).collect();
    all.iter_mut().for_each(|s| s.sort());
    all.sort();
    (all, at(&r, "complete") == &Json::Bool(true))
}

#[test]
fn both_minimal_supports_are_found() {
    assert_eq!(
        supports(&["--all"]),
        (vec![vec![P.into(), C.into(), D.into(), R.into()], vec![P.into(), C.into(), D.into(), F.into()]], true)
    );
    let (one, complete) = supports(&[]);
    assert!(one.len() == 1 && !complete, "one support says nothing about others");
    // Without R the proof rests on F, and the other way around.
    assert_eq!(supports(&["--all", "--without", R]), (vec![vec![P.into(), C.into(), D.into(), F.into()]], true));
    assert_eq!(supports(&["--all", "--without", F]), (vec![vec![P.into(), C.into(), D.into(), R.into()]], true));
}

#[test]
fn a_claim_without_a_needed_support_has_none() {
    for off in [vec![C], vec![D], vec![R, F]] {
        let without: Vec<&str> = off.iter().flat_map(|id| ["--without", id]).collect();
        let r = result(1, &[&["ways", TWO, "Blob.safe", "--supports", "--all"], without.as_slice()].concat());
        assert_eq!(at(&r, "proved"), &Json::Bool(false), "{off:?}");
        assert_eq!(at(&r, "complete"), &Json::Bool(false));
        let (_, out, _) = pd(&[&["check", TWO], without.as_slice()].concat());
        assert!(out.contains("Violated     Blob.safe"), "{off:?}: {out}");
    }
}

#[test]
fn a_queue_has_one_support() {
    let r = result(0, &["ways", QUEUE, "Queue.consistent", "--supports", "--all"]);
    assert_eq!(list(&r, "supports").len(), 1);
    assert_eq!(words(&list(&r, "supports")[0], "ids").len(), 8);
    assert_eq!(pd(&["ways", QUEUE, "Queue.start", "--supports"]).0, 3);
}

fn route<'j>(r: &'j Json, actors: &[&str]) -> &'j Json {
    list(r, "routes").iter().find(|x| words(x, "actors") == actors).unwrap_or_else(|| panic!("no route {actors:?}"))
}

#[test]
fn routes_to_storage() {
    let r = result(0, &["ways", "examples/storage.pudding", "DatabaseStorage", "--routes"]);
    assert_eq!(text(&r, "verb"), "generates");
    let direct = route(&r, &["Sink.persist"]);
    assert_eq!(at(direct, "direct"), &Json::Bool(true));
    assert_eq!(words(direct, "action.required_by"), ["Sink.persist#generates[1]"]);
    assert_eq!(text(direct, "contract.action"), "required");
    let indirect = route(&r, &["Assistant.reply", "Sink.persist"]);
    assert_eq!(words(&list(indirect, "calls")[0], "required_by"), ["Assistant.reply#invokes[1]"]);
    for x in [direct, indirect] {
        assert_eq!(at(x, "witnessed"), &Json::Bool(true));
        assert_eq!(at(x, "contract.feasible"), &Json::Bool(true));
    }
    // A search that finds nothing says that and no more.
    for x in list(&r, "routes").iter().filter(|x| at(x, "witnessed") == &Json::Bool(false)) {
        assert_eq!(at(x, "history"), &Json::Null);
        assert!(!text(x, "witness_note").is_empty());
    }
    let owners: Vec<&str> =
        list(&r, "gaps").iter().filter(|g| text(g, "kind") == "unsealed-owner").map(|g| text(g, "of")).collect();
    assert_eq!(owners, ["Blob", "Sink", "Assistant"]);
}

#[test]
fn authority_that_an_inventory_overrides_is_listed_apart() {
    // Conformance row 3.
    let r = result(0, &["ways", UNLISTED, "Queue.empty", "--routes"]);
    assert_eq!(at(route(&r, &["Queue.push"]), "witnessed"), &Json::Bool(true));
    assert!(list(&r, "routes")
        .iter()
        .all(|x| !words(x, "actors").contains(&"Queue.reset".to_string()) || !at(x, "direct").eq(&Json::Bool(true))));
    let out: Vec<&Json> = list(&r, "excluded").iter().filter(|x| text(x, "actor") == "Queue.reset").collect();
    assert_eq!(words(out[0], "by"), ["Queue#closed[1]"]);
}

#[test]
fn routes_to_a_method() {
    let r = result(0, &["ways", TWO, "Relay.forward", "--routes", "--without", R]);
    assert_eq!(text(&r, "verb"), "invokes");
    route(&r, &["external actors"]);
    assert!(list(&result(0, &["ways", TWO, "Relay.forward", "--routes"]), "routes").is_empty());
}

/// Nothing enters a method that is running, whatever policy says about it (D61).
#[test]
fn no_route_enters_a_running_method() {
    let r = result(0, &["ways", "examples/services.pudding", "Ledger.erase", "--routes"]);
    let erase = "Operations.Billing.Ledger.erase".to_string();
    assert!(list(&r, "routes").iter().all(|x| !words(x, "actors").contains(&erase)));
    route(&r, &["unknown actions of Reports", "Operations.Billing.Ledger.summary"]);
    // The search ends with one history. Which route has it is chance: since D94 it may also pass through an
    // undeclared descendant of Ledger.
    assert!(list(&r, "routes").iter().any(|x| at(x, "witnessed") == &Json::Bool(true)));
}

// ---- scope ----

fn saved(dir: &TempDir, name: &str, json: &str) -> String {
    let path = dir.path().join(name);
    fs::write(&path, json).unwrap();
    path.to_str().unwrap().into()
}

#[test]
fn scope_shows_the_resolved_design() {
    let (code, out, _) = pd(&["scope", QUEUE]);
    assert_eq!(code, 0);
    assert!(out.contains("creates Queue: nobody") && out.contains("inventories: Queue#closed[1]"), "{out}");
    let r = result(0, &["scope", "examples/production.pudding", "--model", "Production"]);
    assert_eq!(text(&r, "root"), "Production");
    let (code, _, err) = pd(&["scope", QUEUE, "Nope"]);
    assert!(code == 3 && err.contains("Nope"), "{err}");
}

#[test]
fn scope_diff_ignores_names_of_imports_and_shows_a_grant() {
    let dir = TempDir::new("diff").unwrap();
    let before = pd(&["scope", &format!("{ALIAS}/before.pudding"), "--model", "Production", "--json"]).1;
    let base = saved(&dir, "base.json", &before);
    let diff = |file: &str| {
        result(0, &["scope", &format!("{ALIAS}/{file}.pudding"), "--model", "Production", "--diff", &base])
    };
    assert_eq!(at(&diff("renamed"), "identical"), &Json::Bool(true));
    // The model that is included composes both ends of its grant (D41).
    let before = pd(&["scope", &format!("{ALIAS}/composed/before.pudding"), "--model", "Production", "--json"]).1;
    let base = saved(&dir, "composed.json", &before);
    let file = format!("{ALIAS}/composed/included.pudding");
    let r = result(0, &["scope", &file, "--model", "Production", "--diff", &base]);
    assert_eq!(at(&r, "identical"), &Json::Bool(false));
    let added = list(&r, "permissions.added");
    assert_eq!((added.len(), text(&added[0], "kind")), (1, "grant"));
    assert!(list(&r, "permissions.removed").is_empty() && list(&r, "permissions.changed").is_empty());

    let production = pd(&["scope", "examples/services.pudding", "--model", "Reports", "--json"]).1;
    let base = saved(&dir, "reports.json", &production);
    assert_eq!(pd(&["scope", "examples/services.pudding", "--model", "Reports", "--diff", &base]).0, 0);
    let bad = saved(&dir, "bad.json", "{}");
    assert_eq!(pd(&["scope", QUEUE, "--diff", &bad]).0, 3);
}

#[test]
fn scope_diff_says_on_what_basis_a_goal_is_affected() {
    let dir = TempDir::new("affected").unwrap();
    let scope = pd(&["scope", QUEUE, "--json"]).1;
    let source = fs::read_to_string(repo().join(QUEUE)).unwrap();
    let edited = saved(&dir, "queue.pudding", &source.replace("blocks * creates Queue\n", ""));
    let bare = saved(&dir, "bare.json", &scope);
    let r = result(0, &["scope", &edited, "--diff", &bare]);
    assert_eq!(at(&r, "proof_data"), &Json::Bool(false));
    assert_eq!(ids(&r, "affected"), ["Queue.consistent"]);

    let mut both = Json::parse(&scope).unwrap();
    both.set("check", Json::parse(&pd(&["check", QUEUE, "--json"]).1).unwrap());
    let both = saved(&dir, "both.json", &both.to_compact());
    let r = result(0, &["scope", &edited, "--diff", &both]);
    assert_eq!(at(&r, "proof_data"), &Json::Bool(true));
    assert!(words(&list(&r, "affected")[0], "basis").contains(&"its proof used a changed declaration".to_string()));

    // Inserting a clause moves the numbers of the others and changes nothing about them.
    let more = saved(
        &dir,
        "more.pudding",
        &source.replace("blocks * creates Queue\n", "blocks * invokes Queue.pop\nblocks * creates Queue\n"),
    );
    let r = result(0, &["scope", &more, "--diff", &bare]);
    assert_eq!(
        (
            list(&r, "permissions.added").len(),
            list(&r, "permissions.removed").len(),
            list(&r, "permissions.changed").len()
        ),
        (1, 0, 0)
    );
}

/// Reports may ask for a summary, and a method of Ledger may erase (D43). Nothing in the published
/// example forbids it, so the tool shows the way.
#[test]
fn services_show_the_local_way_to_erase() {
    let erase = "Operations.Billing.Ledger.erase";
    let (code, out, _) = pd(&["ways", "examples/services.pudding", erase, "--routes"]);
    assert_eq!(code, 0);
    assert!(out.contains("unknown actions of Reports -> Operations.Billing.Ledger.summary -> invokes"), "{out}");
    // One history is shown. Whether it passes through summary or through an undeclared descendant is chance.
    assert!(
        out.contains("witnessed: a history of") && out.contains("Operations.Billing.Ledger.erase on ledger1()"),
        "{out}"
    );
    // The grants open the gates on the way, not the private one.
    assert!(!out.contains("  unknown actions of Reports -> invokes"), "{out}");
}

// ---- check --open-inventories ----

#[test]
fn open_inventories_are_reported_claim_by_claim() {
    let args = ["check", "tests/access-migration/local/vault-blocks.pudding", "--open-inventories"];
    let (code, out, _) = pd(&args);
    assert_eq!(code, 1);
    for line in [
        "depended     Vault.shut on Vault#closed[1]",
        "depended     Vault.audited on Vault#closed[2]",
        "now possible: an undeclared action of Vault",
    ] {
        assert!(out.contains(line), "{out}");
    }
    let report =
        |args: &[&str]| Report::from_json(&Json::parse(&pd(&[args, &["--json"]].concat()).1).unwrap()).unwrap();
    let r = report(&args);
    let open = |id: &str| r.claims.iter().find(|c| c.id == id).unwrap().open_inventories.clone().unwrap();
    assert_eq!(open("Vault.shut").outcome, OpenOutcome::Depended);
    let audited = open("Vault.audited");
    assert_eq!(
        (audited.outcome, audited.bounds.as_slice(), audited.reachable),
        (OpenOutcome::Depended, ["Vault#closed[2]".to_string()].as_slice(), true)
    );
    assert!(audited.action.unwrap().contains("Vault.logged"));

    // Without an inventory of its own, shut falls either way.
    let granted = ["check", "tests/decisions/Q14-open-inventories/baseline.pudding"];
    let verdict = |r: &Report, id: &str| r.claims.iter().find(|c| c.id == id).unwrap().verdict;
    let (closed, open) = (report(&granted), report(&[&granted[..], &["--open-inventories"]].concat()));
    assert_eq!((verdict(&closed, "Vault.shut"), verdict(&open, "Vault.shut")), (Some(Violated), Some(Violated)));
    assert_eq!((verdict(&closed, "Vault.audited"), verdict(&open, "Vault.audited")), (Some(Satisfied), Some(Violated)));
    let (_, out, _) = pd(&[&granted[..], &["--open-inventories"]].concat());
    assert!(out.contains("not proved   Vault.shut with them either"), "{out}");
}

// ---- Stability ----

#[test]
fn two_runs_give_the_same_bytes() {
    let runs: &[&[&str]] = &[
        &["scope", QUEUE],
        &["explain", QUEUE, "Queue.consistent"],
        &["why-not", TWO, "Blob.safe", "--without", R, "--without", F],
        &["ways", TWO, "Blob.safe", "--supports", "--all"],
        &["ways", "examples/storage.pudding", "DatabaseStorage", "--routes"],
    ];
    for args in runs {
        let json = [args, &["--json"][..]].concat();
        assert_eq!(pd(&json), pd(&json), "{args:?}");
        assert_eq!(pd(args), pd(args), "{args:?}");
    }
}

// ---- Policies in scope and check ----

fn run_json(args: &[&str]) -> (i32, Json) {
    let (code, out, _) = pd(&[args, &["--json"]].concat());
    (code, Json::parse(&out).unwrap_or_else(|_| panic!("{args:?}: {out}")))
}

/// What a partial grant leaves shut, and which rules sleep, is part of the scope (D46, decision 5).
#[test]
fn scope_shows_unopened_destinations_and_dormant_rules() {
    let shown = |args: &[&str]| {
        let (code, j) = run_json(&[&["scope"], args].concat());
        assert_eq!(code, 0, "{}", j.to_compact());
        list(&j, "result.model.policies").iter().map(Json::to_compact).collect::<Vec<_>>().join("\n")
    };
    let partial = shown(&["tests/access-migration/partial/related.pudding"]);
    assert!(partial.contains("\"unreachable\":[\"Store.Box.secret\"]"), "{partial}");
    assert!(partial.contains("Store.key"), "{partial}");
    assert!(
        shown(&["tests/access-migration/issuers/dormant.pudding", "--model", "Preview"]).contains("\"dormant\":true")
    );
}

/// What a rule covers and for whom (D61, B), who comes from outside (D76), and who changes a fact (D73).
#[test]
fn scope_shows_what_a_rule_comes_to() {
    let text = |file: &str| pd(&["scope", file]).1;
    let cases = "tests/access-migration/exhibits/";
    // An object that acts is tied to itself, a static method to nothing.
    let f04 = text(&format!("{cases}F04-self-grant-frees-statics.pudding"));
    assert!(f04.contains("since they run on none: "), "{f04}");
    assert!(f04.contains("Heir.sweep, unknown static actions of"), "{f04}");
    // Creating a family is creating one of its types, each with its own way.
    let f08 = text(&format!("{cases}F08-private-type-public-heir.pudding"));
    assert!(f08.contains("of its family, SpareKey: anyone"), "{f08}");
    // Nobody changes the abstract slot of the published roles.
    let roles = text("examples/roles.pudding");
    assert!(roles.contains("changes Principal.owns: nobody"), "{roles}");
    let outage = text("tests/facts/outage/server.pudding");
    assert!(outage.contains("invokes Server.powerLoss: external actors"), "{outage}");
}

/// The text of the grant stays, what it covers does not (F06).
#[test]
fn scope_diff_shows_new_destinations() {
    let dir = TempDir::new("destinations").unwrap();
    let source = |extra: &str| {
        format!(
            "entity Regulator:\n    pass\nmodel Bank:\n    permits Regulator invokes self\n    guarded action pause():\n        pass\n\
             \x20   entity Account:\n        guarded action freeze():\n            pass\n{extra}"
        )
    };
    let file = dir.path().join("bank.pudding");
    let file = file.to_str().unwrap();
    fs::write(file, source("")).unwrap();
    let (code, j) = run_json(&["scope", file]);
    assert_eq!(code, 0);
    let old = saved(&dir, "old.json", &j.to_compact());
    fs::write(file, source("    entity Premium(Account):\n        guarded action owe():\n            pass\n")).unwrap();
    let (_, j) = run_json(&["scope", file, "--diff", &old]);
    let all = list(at(&j, "result"), "permissions.contributions");
    assert_eq!(all.len(), 1, "{}", j.to_compact());
    let shown = all[0].to_compact();
    assert!(shown.contains("\"covers\"") && shown.contains("Bank.Premium.owe"), "{shown}");
}

/// What a run of `pudding check` says about one claim: the verdict and its whole entry.
fn reviewed(file: &str, claim: &str) -> (String, Json, String) {
    let (_, j) = run_json(&["check", file]);
    let all = list(&j, "claims");
    let one = all.iter().find(|c| at(c, "id").as_str() == Some(claim)).unwrap_or_else(|| panic!("{claim}"));
    let one = one.to_compact();
    (at(all.iter().find(|c| at(c, "id").as_str() == Some(claim)).unwrap(), "verdict").as_str().unwrap().into(), j, one)
}

/// The history that breaks the goal is another method that repairs the state, not `m5` in `m5` (D61).
#[test]
fn nobody_enters_a_method_that_runs() {
    let files = [
        "tests/adversarial/steps/unrelated-entity-keeps-proof.pudding",
        "tests/stress-findings/unrelated-entity-loses-proof/model.pudding",
    ];
    for file in files {
        let (verdict, _, text) = reviewed(file, "T0.m5#requires[1]");
        assert_eq!(verdict, "Violated");
        assert!(text.contains("\"step\":\"an undeclared action of T0"), "{text}");
        // Whether m5 or its caller breaks the state is chance. The caller repairs it afterwards.
        let order = ["T0.m5 on t01(t11)", "T0.p1(t01) := true"].map(|e| text.find(e).unwrap());
        assert!(order.is_sorted() && text.contains("T0.p1(t01) := false"), "{text}");
        assert_eq!(text.matches("T0.m5 on t01(t11)").count(), 1, "{text}");
    }
}

/// What was not decided about a method has the name of the method, and what nobody can use is said
/// without a verdict (D61, group C, answers 1 and 19).
#[test]
fn undecided_methods_and_unusable_operations_are_named() {
    let files = [("tests/oracles/relational/foreign-fact.pudding", "Planner.foo")];
    for (file, method) in files {
        let (verdict, j, text) = reviewed(file, method);
        assert_eq!((verdict.as_str(), at(&j, "exit").as_i64()), ("Unsupported", Some(1)), "{text}");
        assert!(text.contains("help of other actions"), "{text}");
    }
    let remarks = |file: &str| {
        let (code, j) = run_json(&["check", file]);
        (code, list(&j, "checks.usability").iter().map(Json::to_compact).collect::<Vec<_>>().join("\n"))
    };
    let (code, text) = remarks("tests/access-migration/open/outer-final.pudding");
    assert_eq!(code, 0);
    assert!(text.contains("no usable operations") && text.contains("changes Account.frozen"), "{text}");
}

/// Nobody writes a row of an abstract relation, and the report says what is left open (D61, answer 2).
#[test]
fn no_history_writes_what_is_abstract() {
    let (verdict, _, text) = reviewed("tests/access-migration/storage/open.pudding", "staysShut");
    assert_eq!(verdict, "Unsupported");
    assert!(text.contains("Lock.shut is abstract"), "{text}");
    let (verdict, _, text) = reviewed("tests/access-migration/storage/real.pudding", "staysShut");
    assert!(verdict == "Violated" && text.contains("Bolt.shut(bolt1) := false"), "{text}");
}
