//! Verdicts that need steps: small changes to a model move its verdicts in the expected direction,
//! irrelevant ones do not move them at all.

mod common;

use common::*;
use pudding_verify::{Options, Outcome, Status};
use std::collections::BTreeMap;

fn text(name: &str) -> String {
    let path = format!("{}/../../examples/{name}.pudding", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
}

/// The example with one passage replaced, which has to occur exactly once.
fn changed(name: &str, from: &str, to: &str) -> String {
    let t = text(name);
    assert_eq!(t.matches(from).count(), 1, "{name}: `{from}`");
    t.replace(from, to)
}

fn check(text: &str) -> Outcome {
    run(&model(text), Options::default())
}

fn verdicts(o: &Outcome) -> BTreeMap<String, String> {
    o.claims.iter().map(|c| (c.id.clone(), format!("{:?}", c.verdict.as_ref().map(|_| verdict(o, &c.id))))).collect()
}

/// The steps of the counterexample, each with everything that happens inside.
fn steps(o: &Outcome, id: &str) -> Vec<String> {
    let x = claim(o, id).counterexample().unwrap_or_else(|| panic!("{id} is {}", verdict(o, id)));
    x.steps.iter().map(|s| format!("{}\n{}", s.title, s.events.join("\n"))).collect()
}

const PUSH: &str = "        rejects if self.~full()
        accepts if !self.~full()
        changes only self.~empty(), self.~full()
        ensures !self.~empty()
";

#[test]
fn a_dropped_clause_exposes_the_goal() {
    for (name, goal, from, to, last) in [
        // Without its promise a successful push may leave both flags true.
        ("queue", "Queue.consistent", "        ensures !self.~empty()\n", "", "Queue.push"),
        ("queue", "Queue.consistent", "        ensures !self.~full()\n", "", "Queue.pop"),
        ("rollout", "Route.continuity", "        rejects if !self.~newReady()\n", "", "Route.switch"),
        ("rollout", "Route.continuity", "        rejects if !self.~routedNew()\n", "", "Route.retire"),
        ("rollout", "Route.continuity", "        ensures self.~newReady()\n", "", "Route.prepare"),
        ("quarantine", "Agent.containment", "        ensures self.~Quarantined()\n", "", "Agent.flag"),
        // Newcomers no longer start clean.
        ("quarantine", "Agent.containment", "if (first or new(self))", "if first", ""),
    ] {
        assert_eq!(verdict(&check(&text(name)), goal), "Satisfied", "{name}");
        let o = check(&changed(name, from, to));
        let steps = steps(&o, goal);
        assert!(steps.last().is_some_and(|s| s.contains(last)), "{name} without `{}`: {steps:?}", from.trim());
    }
}

#[test]
fn push_without_its_promise_sets_both_flags() {
    let o = check(&changed("queue", "        ensures !self.~empty()\n", ""));
    let x = claim(&o, "Queue.consistent").counterexample().expect("a counterexample");
    assert_eq!(x.steps.len() + 1, x.worlds.len());
    let last = x.worlds.last().unwrap();
    assert!(last.facts.values().filter(|v| **v == Some(true)).count() >= 2, "{last:?}");
}

#[test]
fn a_dropped_inventory_admits_an_undeclared_writer() {
    let inventory = "    closed * changes Queue.~full():
        Queue.push changes Queue.~full()
        Queue.pop changes Queue.~full()
";
    let o = check(&changed("queue", inventory, ""));
    let steps = steps(&o, "Queue.consistent");
    assert!(steps.last().unwrap().contains("undeclared"), "{steps:?}");
}

#[test]
fn a_dropped_inventory_row_only_takes_a_right_away() {
    let row = "        Queue.push changes Queue.~full()\n";
    let o = check(&changed("queue", row, ""));
    assert_eq!(verdict(&o, "Queue.consistent"), "Satisfied");
    assert_eq!(o.feasibility.status, Status::Passed, "{:?}", o.feasibility);
}

#[test]
fn a_frame_without_any_repair_is_a_conflict() {
    let o = check(&changed("queue", PUSH, &PUSH.replace("self.~empty(), self.~full()", "self.~full()")));
    assert_eq!(verdict(&o, "Queue.push"), "Conflicted");
    assert_eq!(o.feasibility.status, Status::Failed);
    assert!(claim(&o, "Queue.push").unreached.is_some(), "the stuck input is shown");
}

#[test]
fn an_entry_that_must_happen_cannot_happen_twice() {
    let o = check(&changed(
        "quarantine",
        "        ensures self.~Quarantined()\n",
        "        ensures enters(self.~Quarantined())\n",
    ));
    assert_eq!(verdict(&o, "Agent.flag"), "Conflicted");
}

#[test]
fn a_composite_operation_is_one_step() {
    let o = check(
        "
entity Server:
    attribute ~online(self) := opaque \"Accepting traffic\"

    requires ~coldArrival := !self.~online() if new(self)

    static action initialize() returns Server:
        accepts if true
        changes only new(result)
        ensures new(result)
        ensures !result.~online()

    action start():
        accepts if true
        changes only self.~online()
        ensures self.~online()

    closes action *

entity Operator:
    action launch():
        accepts if true

blocks (* except Server.initialize) creates Server
",
    );
    let x = claim(&o, "Server.coldArrival").counterexample().expect("a counterexample");
    assert_eq!(x.steps.len(), 1, "{x:?}");
    let events = x.steps[0].events.join("\n");
    let (made, started) = (events.find("Server.initialize"), events.find("Server.start"));
    assert!(made.is_some() && made < started, "{events}");
}

#[test]
fn unrelated_declarations_change_nothing() {
    let more = "
entity Bystander:
    attribute ~awake(self) := opaque \"Awake\"

    action wake():
        accepts if true
        changes only self.~awake()
        ensures self.~awake()
";
    for name in ["queue", "rollout", "quarantine", "retry", "startup", "roles", "batch"] {
        let (before, after) = (check(&text(name)), check(&format!("{}{more}", text(name))));
        assert_eq!(verdicts(&before), verdicts(&after), "{name}");
        assert_eq!(before.feasibility.status, after.feasibility.status, "{name}: {:?}", after.feasibility);
    }
}

#[test]
fn an_authorized_writer_that_promises_nothing_matters() {
    // It only counts once the inventory admits it.
    let method = "
    action reset():
        accepts if true
        changes only self.~full()

ensures ~seed";
    let with = changed("queue", "\nensures ~seed", method);
    assert_eq!(verdict(&check(&with), "Queue.consistent"), "Satisfied");
    let row = "        Queue.pop changes Queue.~full()\n";
    let listed = with.replace(row, &format!("{row}        Queue.reset changes Queue.~full()\n"));
    let o = check(&listed);
    let steps = steps(&o, "Queue.consistent");
    assert!(steps.last().unwrap().contains("Queue.reset"), "{steps:?}");
}

#[test]
fn verdicts_do_not_depend_on_the_seed() {
    for name in ["queue", "rollout", "quarantine", "retry", "startup", "roles", "batch", "registration"] {
        let m = model(&text(name));
        let first = run(&m, Options::default());
        for seed in [1, 7, 4242] {
            let o = run(&m, Options { seed: Some(seed), ..Options::default() });
            assert_eq!(verdicts(&first), verdicts(&o), "{name} with seed {seed}");
            assert_eq!(first.feasibility.status, o.feasibility.status, "{name} with seed {seed}");
        }
    }
}

#[test]
fn opened_inventories_report_what_depended_on_them() {
    let o = run(&model(&text("queue")), Options { open_inventories: true, ..Options::default() });
    let judged = &claim(&o, "Queue.consistent").judgments;
    let c = &judged.iter().find(|j| j.name == "open inventories").expect("a comparison").check;
    assert_eq!(c.status, Status::Failed);
    assert!(c.detail.as_ref().unwrap().contains("Queue#closed[1], Queue#closed[2]"), "{c:?}");
}

#[test]
fn an_input_that_never_comes_about_is_no_conflict() {
    // Nobody can fill a queue here, so `pop` never meets the full one that it could not finish.
    let o = check(
        "
entity Queue:
    attribute ~empty(self) := opaque \"No elements\"
    attribute ~full(self) := opaque \"No room\"

    ensures ~start := (self.~empty() and !self.~full()) if first
    requires ~consistent := !(self.~empty() and self.~full())

    closed * changes Queue.~empty():
        Queue.pop changes Queue.~empty()
    closed * changes Queue.~full():
        Queue.pop changes Queue.~full()

    action pop():
        accepts if true
        changes only self.~empty()
        ensures !self.~full()

blocks * creates Queue
",
    );
    assert_eq!(verdict(&o, "Queue.consistent"), "Satisfied");
    // Undecided and named, not a conflict.
    assert_eq!(verdict(&o, "Queue.pop"), "L-induction");
    assert_eq!(o.feasibility.status, Status::Inconclusive, "{:?}", o.feasibility);
}

#[test]
fn a_forbidden_call_is_not_owed_by_a_method_that_refuses_everything() {
    let text = |guard: &str| {
        format!(
            "
model Store:
    action save():
        accepts if true
        changes nothing

model Reports:
    action run():
{guard}        invokes Store.save()

blocks Reports invokes Store
"
        )
    };
    let o = check(&text("        accepts if true\n"));
    assert_eq!(verdict(&o, "Reports.run"), "Conflicted");
    let o = check(&text("        rejects if true\n"));
    assert!(o.claim("Reports.run").is_none());
    assert_eq!(o.no_success, ["Reports.run"]);
}

/// Fails in the middle of its work.
struct Defective;

impl pudding_verify::StepAnalysis for Defective {
    fn preserve(
        &self,
        _: &mut pudding_verify::engine::Engine,
        _: &[pudding_verify::Candidate],
    ) -> Result<Vec<pudding_verify::Settled>, pudding_verify::VerifyError> {
        panic!("a defect")
    }
    fn method_goal(
        &self,
        _: &mut pudding_verify::engine::Engine,
        _: &[&pudding_sema::core::Method],
        _: &pudding_sema::core::Clause<pudding_sema::core::Expr>,
    ) -> Result<pudding_verify::Settled, pudding_verify::VerifyError> {
        panic!("a defect")
    }
    fn feasibility(
        &self,
        _: &mut pudding_verify::engine::Engine,
        _: &[&pudding_sema::core::Claim],
    ) -> Result<pudding_verify::judge::Feasibility, pudding_verify::VerifyError> {
        panic!("a defect")
    }
}

#[test]
fn a_defect_is_a_limitation() {
    for name in ["queue", "lookup"] {
        let o = pudding_verify::verify_with(&model(&text(name)), &Options::default(), &Defective).unwrap();
        assert_eq!(o.feasibility.status, Status::Inconclusive, "{name}");
        assert!(o.feasibility.detail.as_ref().is_some_and(|d| d.contains("a defect")), "{:?}", o.feasibility.detail);
        let goals: Vec<_> = o.claims.iter().filter(|c| c.kind == pudding_verify::Kind::Goal).collect();
        assert!(!goals.is_empty());
        for g in goals {
            assert_eq!(verdict(&o, &g.id), "L-internal", "{name}: {}", g.id);
        }
        assert!(!pudding_verify::is_shielded());
    }
}

#[test]
fn an_unbound_variable_is_no_panic() {
    use pudding_verify::encode::{Blocked, Encoding};
    let m = model(&text("lookup"));
    let goal = &m.methods.iter().find(|x| !x.contract.requires.is_empty()).unwrap().contract.requires[0];
    let enc = pudding_verify::unbounded::Unbounded::new(&m);
    let w = enc.world("w", None);
    let givens = Default::default();
    let env = pudding_verify::translate::Env::new(w, pudding_verify::translate::Past::None, &givens);
    let out = pudding_verify::translate::Translator::new(&enc as &dyn Encoding).formula(&goal.body, &env);
    assert!(matches!(&out, Err(Blocked::Internal(what)) if what.contains("is not bound")), "{out:?}");
}

const GUARDED: &str = "
entity Box:
    attribute ~open(self) := opaque \"Open\"
    attribute ~sealed(self) := opaque \"Sealed\"

    action poke():
        accepts if true
        changes only self.~open(), self.~sealed()
        requires self.~sealed() = old(self.~sealed())

closed * changes Box.~sealed():
    pass
";

#[test]
fn a_frame_grants_nothing() {
    let id = "Box.poke#requires[1]";
    let o = check(GUARDED);
    assert_eq!(verdict(&o, id), "Satisfied");
    assert_eq!(claim(&o, id).supports, ["root#closed[1]"]);
    let listed = GUARDED.replace("    pass\n", "    Box.poke changes Box.~sealed()\n");
    assert_eq!(verdict(&check(&listed), id), "Violated");
}

const ARRIVING: &str = "
entity Box:
    attribute ~sealed(self) := opaque \"Sealed\"

    closes action *

    requires ~start := !self.~sealed() if (first or new(self))

    static action make() returns Box:
        accepts if true
        changes only new(result)
        ensures new(result)
        ensures !result.~sealed()

ensures ~none := empty if first
blocks (* except Box.make) creates Box
";

#[test]
fn arrivals_count_as_uses_of_a_claim() {
    use pudding_verify::Vacuity;
    let vacuity = |text: &str| {
        let o = check(text);
        assert_eq!(verdict(&o, "Box.start"), "Satisfied");
        claim(&o, "Box.start").vacuity.clone()
    };
    assert_eq!(vacuity(ARRIVING), Some(Vacuity::Applies));
    // Nobody can arrive, but a search that finds nothing proves nothing.
    let never = ARRIVING
        .replace("        changes only new(result)", "        rejects if true\n        changes only new(result)");
    assert_eq!(vacuity(&never), Some(Vacuity::Unknown));
    // About starts alone it is decided.
    assert_eq!(vacuity(&ARRIVING.replace("(first or new(self))", "first")), Some(Vacuity::Vacuous));
}

#[test]
fn a_forbidden_call_is_no_way_to_refuse() {
    let text = "
entity Auth:
    action reset():
        rejects if true

entity Portal:
    action submit(auth: Auth):
        accepts if true
        never invokes Auth.reset
        invokes fallible auth.reset()
";
    assert_eq!(verdict(&check(text), "Portal.submit"), "Conflicted");
    // It may refuse if nothing says otherwise, although it has not learned what the call would say.
    let o = check(&text.replace("        accepts if true\n", ""));
    assert!(o.claim("Portal.submit").is_none());
    let o = check(&text.replace("        accepts if true\n        never invokes Auth.reset\n", ""));
    assert_eq!(o.no_success, ["Auth.reset", "Portal.submit"]);
}

const WHILE: &str = " while job.~visible() = old(job.~visible())";

#[test]
fn a_viewer_relies_on_what_it_called() {
    let goal = "Viewer.display#requires[1]";
    let o = check(&text("display"));
    assert_eq!(verdict(&o, goal), "Satisfied");
    assert!(claim(&o, goal).supports.contains(&"Authorizer.check#returns[2]".to_string()));
    assert_eq!(o.feasibility.status, Status::Passed);
    // The answer is worth nothing if the denial is ignored, or if the answer means nothing.
    for (from, to) in [
        ("        rejects if decision = Decision.Deny\n", ""),
        (
            "returns some d: Decision where d = Decision.Deny if !job.~visible()",
            "returns some d: Decision where d = Decision.Allow if !job.~visible()",
        ),
    ] {
        assert_eq!(verdict(&check(&changed("display", from, to)), goal), "Violated", "without `{}`", from.trim());
    }
    // Nobody may make the job visible first, so an invisible one can never be asked about. Then there is no
    // decision, and `display` owes nothing (D82).
    let asks = changed("display", WHILE, " while job.~visible()");
    assert!(check(&asks).claim("Viewer.display").is_none());
    let o = check(&asks.replace("        accepts if decision = Decision.Allow\n", "        accepts if true\n"));
    assert_eq!(verdict(&o, "Viewer.display"), "Conflicted");
}

/// What was true when a method was called need not be true at the entry or exit of the caller.
#[test]
fn an_answer_is_about_its_own_instant() {
    let model = |frame: &str, condition: &str| {
        format!(
            "
entity Doc:
    attribute ~approved(self) := opaque \"Approved\"

entity Clerk:
    action check(d: Doc):
        accepts if d.~approved()
        changes nothing
        rejects if !d.~approved()

entity Desk:
    action file(d: Doc, c: Clerk):
        changes {frame}
        invokes fallible c.check(d){condition}
        requires d.~approved()
"
        )
    };
    let goal = "Desk.file#requires[1]";
    assert_eq!(verdict(&check(&model("nothing", "")), goal), "Satisfied");
    let loose = check(&model("only d.~approved()", ""));
    assert_eq!(verdict(&loose, goal), "Violated");
    // The condition ties the call to the entry, but nothing ties the exit to either.
    assert_eq!(
        verdict(&check(&model("only d.~approved()", " while d.~approved() = old(d.~approved())")), goal),
        "Violated"
    );
}

#[test]
fn a_backup_has_to_accept_what_the_first_refuses() {
    let o = check(&text("lookup"));
    for goal in ["Kiosk.quick#requires[1]", "Kiosk.lookup#requires[1]"] {
        assert_eq!(verdict(&o, goal), "Satisfied");
    }
    assert_eq!(o.feasibility.status, Status::Passed);
    let same = check(&changed(
        "lookup",
        "        rejects if !p.~archived()\n        accepts if p.~archived()",
        "        rejects if p.~archived()\n        accepts if !p.~archived()",
    ));
    assert_eq!(verdict(&same, "Kiosk.lookup"), "Conflicted");
    // Without a backup and without passing the refusal on, the call has to be accepted.
    let plain = check(&changed("lookup", " otherwise a.read(p)", ""));
    assert_eq!(verdict(&plain, "Kiosk.lookup"), "Conflicted");
    // A backup that answers with something else.
    let other = text("lookup").replace(
        "        accepts if p.~archived()\n        ensures result = p\n",
        "        accepts if p.~archived()\n",
    );
    assert_eq!(verdict(&check(&other), "Kiosk.lookup#requires[1]"), "Violated");
}

const ACCOUNTS: &str = "
entity Account:
    attribute ~held(self) := opaque \"Held\"

    action hold():
        accepts if true
        changes only self.~held()
        ensures self.~held()

entity Clerk:
    action release(a: Account):
        accepts if true
        changes only a.~held()
        ensures !a.~held()
";

#[test]
fn what_others_promise_can_rule_out_their_help() {
    let on = |text: &str| run(&model(text), Options::default());
    // An unlisted method of Account may clear what Account declares (D43), and makes no promise.
    assert_eq!(verdict(&on(ACCOUNTS), "Clerk.release"), "L-bound");
    let sealed = ACCOUNTS.replace("entity Account:\n", "entity Account:\n    closes action *\n")
        + "\ncloses entity *(Account)\n";
    assert_eq!(verdict(&on(&sealed), "Clerk.release"), "Conflicted");
    // Whoever does not promise to leave it held might clear it.
    let help = on(&sealed.replace("        ensures self.~held()\n", ""));
    assert_eq!(verdict(&help, "Clerk.release"), "L-bound");
    assert_eq!(help.feasibility.status, Status::Inconclusive);
}

#[test]
fn succeeding_inside_a_step_is_success() {
    let text = "
entity Desk:
    attribute ~open(self) := opaque \"Open\"
    ensures ~pinned := self.~open()

    action swap(b: Box):
        accepts if true
        changes only self.~open(), b.~broken()
        invokes b.smash(self) while !self.~open()

entity Box:
    attribute ~broken(self) := opaque \"Broken\"

    action smash(d: Desk):
        accepts if !d.~open()
        rejects if d.~open()
        changes only self.~broken()
";
    let o = run(&model(text), Options::default());
    assert!(!format!("{:?}", o.no_success).contains("Box.smash"), "it succeeds while the desk is not open");
}

#[test]
fn what_is_left_without_a_premise_has_to_be_possible() {
    // Without `fine`, a vault that is not fine has no legal reset, so its promise proves nothing.
    let text = "
entity Vault:
    attribute fine(self) := opaque \"Fine\"
    attribute ~shut(self) := opaque \"Shut\"
    ensures fineAll := self.fine()
    ensures ~start := self.~shut() if (first or new(self))
    requires ~stays := self.~shut()

    action reset():
        accepts if true
        changes only self.~shut()
        ensures self.~shut()
        ensures self.fine()

closed * changes Vault.~shut():
    Vault.reset changes Vault.~shut()

checks Vault.stays without Vault.fineAll
";
    let status = |text: &str| {
        let o = run(&model(text), Options::default());
        assert_eq!(verdict(&o, "Vault.stays"), "Satisfied");
        o.dependency_checks[0].check.status
    };
    assert_eq!(status(text), Status::Inconclusive);
    // When it can be kept, the goal does not depend on the premise.
    assert_eq!(status(&text.replace("        ensures self.fine()\n", "")), Status::Failed);
}

#[test]
fn a_method_may_write_around_a_delivery() {
    // It becomes ready, says so, and is not ready when it is done.
    let text = "
effect Listen(s: Server)
effect Leave(s: Server)

entity Server:
    attribute ~ready(self) := opaque \"Ready\"

    action blink():
        accepts if true
        changes only self.~ready()
        generates Listen(self) while self.~ready()
        generates Leave(self) while !self.~ready()
        ensures self.~ready() = old(self.~ready())

entity Boss:
    action run(s: Server):
        accepts if true
        invokes s.blink()
";
    let on = |text: &str| run(&model(text), Options::default());
    let o = on(text);
    assert_eq!(o.feasibility.status, Status::Passed, "{:?}", o.feasibility.detail);
    assert!(o.no_success.is_empty());
    // Without the right to write it, the two moments cannot both be there.
    let frozen = on(&text.replace("        changes only self.~ready()\n", "        changes nothing\n"));
    assert_eq!(verdict(&frozen, "Server.blink"), "Conflicted");
}

#[test]
fn what_a_method_sets_in_motion_happens_through_others() {
    let text = "
entity File:
    attribute ~sealed(self) := opaque \"Sealed\"
    permits Desk invokes File.flip

    guarded action flip():
        accepts if true
        changes only self.~sealed()
        ensures self.~sealed() = !old(self.~sealed())

entity Desk:
    action pass_on(f: File):
        accepts if true
        changes only f.~sealed()
        invokes f.flip()

entity Clerk:
    action go(f: File, d: Desk):
        accepts if true
        changes only f.~sealed()
        invokes d.pass_on(f)
        ensures f.~sealed() = !old(f.~sealed())
";
    let o = run(&model(text), Options::default());
    assert!(!conflicted(&o, "Clerk.go"), "whatever flip does comes out right");
}

/// Two parts of one claim, each a goal of its own in the induction. What the second rests on is not lost.
#[test]
fn a_goal_rests_on_what_the_part_that_it_used_rests_on() {
    for parts in ["(always !self.~b()) and (always !self.~a())", "(always !self.~a()) and (always !self.~b())"] {
        let o = check(&format!(
            "
final entity Job:
    attribute ~a(self) := opaque \"A\"
    attribute ~b(self) := opaque \"B\"
    attribute ~c(self) := opaque \"C\"
    ensures ~start := (!self.~a() and !self.~b() and !self.~c()) if (first or new(self))
    requires ~g := !self.~c()
    requires h := {parts}

    closed action *:
        action copy():
            accepts if true
            changes only self.~c()
            ensures self.~c() = self.~a()
        action clear():
            accepts if true
            changes only self.~a()
            ensures !self.~a()
"
        ));
        let expected = [
            "Job#closes-actions",
            "Job.clear#changes[1]",
            "Job.clear#ensures[1]",
            "Job.copy#changes[1]",
            "Job.copy#ensures[1]",
            "Job.start",
        ];
        assert_eq!(claim(&o, "Job.g").supports, expected, "{parts}");
        assert_eq!(verdict(&o, "Job.h"), "Satisfied", "{parts}");
    }
}

/// A policy may be part of what an obligation says and not show in its text. Without the policy the proof has to
/// be made again.
#[test]
fn a_policy_about_a_required_call_is_a_support() {
    let text = "
final entity Gate:
    attribute ~used(self) := opaque \"Used\"
    attribute ~seen(self) := opaque \"Seen\"
    state Shut(self):
        blocks * invokes self.open
    ensures ~start := !self.~used() if (first or new(self))
    requires ~through := !self.Shut() if self.~used()

    closed action *:
        action open():
            accepts if true
            changes only self.~seen()
        action enter():
            changes only self.~used()
            invokes self.open()
";
    let (id, policy) = ("Gate.through", "Gate.Shut#blocks[1]");
    let o = check(text);
    assert_eq!(verdict(&o, id), "Satisfied");
    assert!(claim(&o, id).supports.contains(&policy.to_string()), "{:?}", claim(&o, id).supports);
    let o = run(&model(text), Options { without: vec![policy.into()], ..Options::default() });
    assert_eq!(verdict(&o, id), "Violated");
}

#[test]
fn a_policy_about_newcomers_is_a_support() {
    let model = "
entity Key:
    state ~Lost(self):
        blocks * creates self
    requires ~healthy := !self.~Lost() if new(self)
    closes action *

closes entity *(Key)
";
    let o = check(model);
    assert_eq!(verdict(&o, "Key.healthy"), "Satisfied");
    assert_eq!(claim(&o, "Key.healthy").supports, ["Key#closes-actions", "Key.Lost#blocks[1]"]);
}
