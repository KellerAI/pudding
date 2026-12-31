//! Facts that the documents and research scripts state, or that can be counted by hand.

use pudding_ref::*;
use pudding_sema::core::Model;
use pudding_util::Json;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

fn repo(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(path)
}

fn load(path: &str) -> Model {
    let a = pudding_sema::analyze(repo(path), None);
    a.model.unwrap_or_else(|| panic!("{path}: {:?}", a.diagnostics))
}

fn example(name: &str) -> Model {
    load(&format!("examples/{name}.pudding"))
}

fn source(text: &str) -> Model {
    let a = pudding_sema::analyze_sources(&[("m.pudding", text)], "m.pudding", None);
    a.model.unwrap_or_else(|| panic!("{:?}", a.diagnostics))
}

fn scope(n: usize, steps: usize) -> Config {
    Config { scope: n, steps, ..Config::default() }
}

fn run(m: &Model, c: &Config) -> RefOutcome {
    let o = check(m, c).unwrap();
    assert!(o.bounds.complete, "the bounds are too tight for this test");
    o
}

fn failure<'a>(o: &'a RefOutcome, id: &str) -> &'a History {
    match o.claim(id) {
        Some(RefResult::Counterexample(h)) => h,
        other => panic!("{id}: {other:?}"),
    }
}

/// The last world of a history.
fn end(h: &History) -> &[String] {
    h.steps.last().map_or(&h.start, |s| &s.world)
}

fn has(world: &[String], fact: &str) -> bool {
    world.iter().any(|f| f.starts_with(fact))
}

// ---- Rollout ----

/// Values of new ready, routed new, old ready.
type Route = [bool; 3];
const RELATIONS: [&str; 3] = ["Route.newReady", "Route.routedNew", "Route.oldReady"];

fn available([new, routed, old]: Route) -> bool {
    if routed {
        new
    } else {
        old
    }
}

fn route_json(r: Route) -> Json {
    let row = |on: bool| {
        Json::obj([
            ("true", if on { Json::arr([Json::arr(["r"])]) } else { Json::arr(Vec::<Json>::new()) }),
            ("coverage", "complete".into()),
        ])
    };
    Json::obj([
        (
            "entities",
            Json::obj([("Route", Json::obj([("instances", Json::arr(["r"])), ("coverage", "complete".into())]))]),
        ),
        ("relations", Json::obj(RELATIONS.iter().zip(r).map(|(n, on)| (*n, row(on))))),
    ])
}

fn route_of(world: &[String]) -> Route {
    RELATIONS.map(|r| has(world, r))
}

/// Exits of successful outer calls of one method from one valuation, with no other start rule.
fn after(r: Route, method: &str, guards: bool) -> BTreeSet<Route> {
    let mut without = vec!["Route.legacy".to_string()];
    if !guards {
        without.extend(["Route.switch#rejects[1]".into(), "Route.retire#rejects[1]".into()]);
    }
    let c = Config { start: Some(route_json(r)), without, ..scope(1, 1) };
    let all = steps(&example("rollout"), &c).unwrap();
    all.iter()
        .filter(|s| s.action.starts_with(&format!("Route.{method}(")) && !s.refused)
        .map(|s| route_of(&s.world))
        .collect()
}

#[test]
fn rollout_reaches_the_four_available_valuations() {
    let o = run(&example("rollout"), &scope(1, 6));
    assert_eq!(o.claim("Route.continuity"), Some(&RefResult::Holds));
    let seen: BTreeSet<Route> = o.worlds.iter().map(|w| route_of(w)).collect();
    assert_eq!(o.worlds.len(), 4);
    assert_eq!(
        seen,
        BTreeSet::from([[false, false, true], [true, false, true], [true, true, true], [true, true, false]])
    );
    assert!(seen.iter().all(|r| available(*r)));
}

#[test]
fn rollout_has_thirteen_enabled_pairs() {
    let mut pairs = 0;
    for bits in 0..8 {
        let r = [bits & 4 != 0, bits & 2 != 0, bits & 1 != 0];
        if available(r) {
            // Doing nothing is always possible.
            pairs += 1;
            for m in ["prepare", "switch", "retire"] {
                let exits = after(r, m, true);
                assert!(exits.iter().all(|r| available(*r)));
                pairs += usize::from(!exits.is_empty());
            }
        }
    }
    assert_eq!(pairs, 13);
}

#[test]
fn only_one_unguarded_order_keeps_the_route_available() {
    let m = ["prepare", "switch", "retire"];
    let mut safe = vec![];
    for order in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        let mut at = [false, false, true];
        let mut ok = true;
        for i in order {
            // Another method cannot help within the step: each frame leaves one bit, and its
            // guarantee fixes the value.
            let exits = after(at, m[i], false);
            assert_eq!(exits.len(), 1);
            at = *exits.first().unwrap();
            ok &= available(at);
        }
        assert_eq!(at, [true, true, false]);
        if ok {
            safe.push(order.map(|i| m[i]));
        }
    }
    assert_eq!(safe, [["prepare", "switch", "retire"]]);
}

// ---- Quarantine and queue ----

#[test]
fn quarantine_reaches_three_configurations() {
    let o = run(&example("quarantine"), &scope(1, 5));
    assert_eq!(o.claim("Agent.containment"), Some(&RefResult::Holds));
    let agents = o.worlds.iter().filter(|w| has(w, "Agent#0"));
    let seen: BTreeSet<_> = agents.map(|w| (has(w, "Agent.flagged"), has(w, "Agent.Quarantined"))).collect();
    assert_eq!(seen, BTreeSet::from([(false, false), (true, true), (false, true)]));
    let feasible = o.feasibility.iter().all(|m| m.succeeds && m.stuck.is_none());
    assert!(feasible, "{:?}", o.feasibility);
}

#[test]
fn queue_is_never_empty_and_full() {
    let both =
        |o: &RefOutcome| o.worlds.iter().any(|w| has(w, "Queue.empty(Queue#0)") && has(w, "Queue.full(Queue#0)"));
    let o = run(&example("queue"), &scope(1, 4));
    assert_eq!(o.claim("Queue.consistent"), Some(&RefResult::Holds));
    assert!(!both(&o));

    let c = Config { without: vec!["Queue.push#ensures[1]".into()], ..scope(1, 4) };
    let o = run(&example("queue"), &c);
    assert!(both(&o));
    let h = failure(&o, "Queue.consistent");
    assert_eq!(h.steps.len(), 1);
    assert!(h.steps[0].events.iter().any(|e| e == "write Queue.full(Queue#0) = true"), "{h:?}");
}

#[test]
fn without_assumptions_the_queue_fails_at_the_start() {
    let o = run(&example("queue"), &Config { no_assumptions: true, ..scope(1, 1) });
    assert!(failure(&o, "Queue.consistent").steps.is_empty());
}

// ---- Audit ----

#[test]
fn audit_mappings_count_16_4_2_1() {
    let m = example("audit");
    let mut counts = [0; 4];
    for i in 0..16 {
        let text = std::fs::read_to_string(repo(&format!("tests/oracles/audit/mapping-{i:02}.json"))).unwrap();
        let o = audit(&m, &Json::parse(&text).unwrap(), &Config::default()).unwrap();
        assert_eq!(o.completions, 1);
        let holds = |id: &str| o.claims.iter().any(|c| c.0 == id && c.1 == AuditResult::True);
        let mut ok = true;
        for (n, id) in
            [None, Some("Audit.covered"), Some("Audit.accounted"), Some("Audit.preserved")].iter().enumerate()
        {
            ok &= id.is_none_or(holds);
            counts[n] += usize::from(ok);
        }
    }
    assert_eq!(counts, [16, 4, 2, 1]);
}

// ---- Counterexamples of the examples ----

#[test]
fn intent_starts_with_no_owner_or_two() {
    let o = run(&example("intent"), &scope(2, 0));
    assert!(failure(&o, "Job.oneOwner").steps.is_empty());
    let owners = |w: &Vec<String>| w.iter().filter(|f| f.starts_with("Job.ownedBy(Job#0,")).count();
    let starts: BTreeSet<_> = o.worlds.iter().filter(|w| has(w, "Job#0")).map(owners).collect();
    assert_eq!(starts, BTreeSet::from([0, 1, 2]));
}

#[test]
fn startup_commits_an_online_newcomer() {
    let o = run(&example("startup"), &scope(2, 1));
    assert!(failure(&o, "Fleet.available").steps.is_empty());
    // The outside may create a server that is online at once.
    let h = failure(&o, "Fleet.Server.coldArrival");
    assert_eq!(h.steps[0].action, "external action", "{h:?}");
    assert!(h.steps[0].events[0].starts_with("create Server#1 with Fleet.Server.online(Server#1)"));

    // Where only the helper creates servers, its caller starts the cold one before the commit.
    let o = run(&load("tests/decisions/Q3-atomic-steps/start-in-same-operation.pudding"), &scope(1, 1));
    let h = failure(&o, "Server.coldArrival");
    let calls: Vec<_> = h.steps[0].events.iter().map(|e| e.trim_start()).filter(|e| e.starts_with("call")).collect();
    let at = |c: &str| calls.iter().position(|x| x.starts_with(c)).unwrap_or_else(|| panic!("{c}: {h:?}"));
    assert!(at("call Server.initialize()") < at("call Server.start()"), "{h:?}");
}

#[test]
fn retry_starts_with_two_matches_and_is_stuck_there() {
    let c = Config { scope: 1, scopes: vec![("Job".into(), 3)], start_scope: Some(2), steps: 0, ..Config::default() };
    let o = run(&example("retry"), &c);
    let h = failure(&o, "Request.atMostOne");
    assert!(h.steps.is_empty());
    assert_eq!(h.start.iter().filter(|f| f.starts_with("Job.forRequest")).count(), 2);
    let stuck = o.method("Dispatch.submit").unwrap().stuck.as_ref().expect("submit cannot repair two matches");
    assert_eq!(stuck.start.iter().filter(|f| f.starts_with("Job.forRequest")).count(), 2);
}

#[test]
fn storage_and_opening_fail_through_the_named_routes() {
    let o = run(&example("storage"), &scope(1, 1));
    let h = failure(&o, "Assistant.noPII");
    let last = h.steps.last().unwrap();
    assert!(last.action.starts_with("Assistant.reply("), "{h:?}");
    assert_eq!(last.events, ["call Sink.persist(Blob#0) on Sink#0", "  attempt DatabaseStorage(Blob#0)"]);
    assert!(has(end(h), "Blob.personal"));

    let o = run(&example("opening"), &scope(1, 1));
    let h = failure(&o, "safeOpening");
    assert!(h
        .steps
        .last()
        .unwrap()
        .events
        .iter()
        .any(|e| e.contains("attempt Listen") && e.contains("breaking the goal")));
}

#[test]
fn goals_that_hold() {
    for (name, n, ids) in [
        ("lookup", 1, &["Kiosk.lookup#requires[1]", "Kiosk.quick#requires[1]"][..]),
        ("display", 2, &["Viewer.display#requires[1]"]),
        ("heartbeat", 2, &["Service.protocol"]),
        ("batch", 2, &["BoxOffice.admit#requires[1]"]),
        ("support", 2, &["Package.compliant"]),
        ("latch", 2, &["Door.close#requires[1]"]),
        ("deployment", 1, &["exposed"]),
    ] {
        let o = run(&example(name), &scope(n, 2));
        for id in ids {
            assert_eq!(o.claim(id), Some(&RefResult::Holds), "{name}");
        }
        // Not for want of a success.
        assert!(o.feasibility.iter().all(|m| m.succeeds && m.stuck.is_none()), "{name}: {:?}", o.feasibility);
    }
}

#[test]
fn heartbeat_fails_without_the_required_call() {
    // The same goal is not empty talk: an optional call does not establish it.
    let m = source(
        "entity Peer:\n    action receive(sender: Service):\n        changes nothing\n\nentity Service:\n    requires ~protocol := for all Peer(b): (self.heartbeat(b) invokes b.receive(self))\n\n    action heartbeat(b: Peer):\n        pass\n",
    );
    let o = run(&m, &scope(1, 1));
    failure(&o, "Service.protocol");
}

// ---- Steps ----

#[test]
fn a_refusal_keeps_the_world() {
    let all =
        steps(&example("rollout"), &Config { start: Some(route_json([false, false, true])), ..scope(1, 1) }).unwrap();
    let refused: Vec<_> = all.iter().filter(|s| s.refused).collect();
    assert_eq!(
        refused.iter().map(|s| s.action.as_str()).collect::<Vec<_>>(),
        ["Route.switch() on r", "Route.retire() on r"]
    );
    assert!(refused.iter().all(|s| route_of(&s.world) == [false, false, true] && s.events.is_empty()));
}

#[test]
fn newcomers_bring_their_own_rows_only() {
    // One worker manages, or not, a job that did not exist. Only a write may say so.
    let m = source(
        "entity Job:\n    attribute ~urgent(self) := opaque \"Urgent\"\n    attribute sealed(self) := opaque \"Sealed\"\n\nentity Worker:\n    attribute ~manages(self, j: Job) := opaque \"Current\"\n    attribute knows(self, j: Job) := opaque \"Recorded\"\n\nentity Office:\n    action open() returns Job:\n        accepts if true\n        changes only new(result)\n        ensures new(result)\n",
    );
    let count = |rows: &[(&str, bool)]| {
        let c = Config { scopes: vec![("Office".into(), 1), ("Worker".into(), 1), ("Job".into(), 1)], ..scope(1, 1) };
        let start = Json::parse(r#"{"entities": {"Office": {"instances": ["o"], "coverage": "complete"}, "Worker": {"instances": ["w"], "coverage": "complete"}, "Job": {"instances": [], "coverage": "complete"}}}"#).unwrap();
        let all = steps(&m, &Config { start: Some(start), ..c }).unwrap();
        let open: Vec<_> = all.into_iter().filter(|s| s.action.starts_with("Office.open")).collect();
        open.iter().filter(|s| rows.iter().all(|(r, on)| has(&s.world, r) == *on)).count()
    };
    // Urgent, sealed and known are open: two to the third.
    assert_eq!(count(&[]), 8);
    assert_eq!(count(&[("Worker.manages", true)]), 0);
    assert_eq!(count(&[("Job.urgent", true), ("Job.sealed", true), ("Worker.knows", true)]), 1);
}

#[test]
fn local_deliveries_follow_the_call_tree() {
    let delegated = run(&load("tests/decisions/Q15-local-effects/delegated.pudding"), &scope(1, 1));
    failure(&delegated, "Assistant.quiet");
    let sibling = run(&load("tests/decisions/Q15-local-effects/sibling.pudding"), &scope(1, 1));
    assert_eq!(sibling.claim("Assistant.quiet"), Some(&RefResult::Holds));
}

#[test]
fn latch_has_witnesses_for_both_queries() {
    let c = Config {
        reach: vec!["Latch.canClose".into(), "Latch.crosses".into(), "Latch.closedNow".into()],
        ..scope(1, 1)
    };
    let o = run(&example("latch"), &c);
    assert!(o.reach.iter().all(|r| r.1.is_some()), "{:?}", o.reach);
}

#[test]
fn output_is_deterministic() {
    let c = scope(2, 1);
    let one = || run(&example("startup"), &c).to_json().to_pretty();
    assert_eq!(one(), one());
}

/// `never P` speaks of boundaries where its participants are live, mentioned in P or not.
#[test]
fn unmentioned_participants_have_to_be_live() {
    let m = source("entity T:\n    attribute ~p(self) := opaque \"P\"\n    ensures ~c := !self.~p()\n    requires g := never (for all T(x): x.~p())\n");
    assert!(matches!(run(&m, &scope(2, 2)).claim("T.g"), Some(RefResult::Holds)));
    // The empty start alone does not make it true of somebody.
    let m = source("entity T:\n    attribute ~p(self) := opaque \"P\"\n    requires g := reachable (for all T(x): !x.~p())\n    ensures ~c := for all T(x): x.~p()\n");
    assert!(!matches!(run(&m, &scope(2, 2)).claim("T.g"), Some(RefResult::Witness(_))));
}

/// The outside breaks the goal with two calls in one step (D57), unless one excludes the other.
#[test]
fn an_external_step_may_be_a_sequence() {
    let text = |rule: &str| {
        format!("entity T:\n    attribute ~a(self) := opaque \"A\"\n    attribute ~b(self) := opaque \"B\"\n    ensures ~s := !self.~a() if (first or new(self))\n    requires ~g := !(enters(self.~a()) and enters(self.~b()))\n{rule}    action m():\n        changes only self.~a()\n    action n():\n        changes only self.~b()\n")
    };
    let holds = |rule: &str| match run(&source(&text(rule)), &scope(1, 2)).claim("T.g") {
        Some(RefResult::Holds) => true,
        Some(RefResult::Counterexample(_)) => false,
        other => panic!("{other:?}"),
    };
    assert!(!holds("    closes action *\n"));
    assert!(!holds(""));
    assert!(holds("    closes action *\n    blocks * invokes self.n\n"));
    // A commit in between is something the model has to say.
    assert!(holds("    closes action *\n    ensures ~apart := old(self.~a()) if enters(self.~b())\n"));
}
