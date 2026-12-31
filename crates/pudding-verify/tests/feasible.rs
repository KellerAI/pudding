//! What feasibility may conclude (semantics.md, A7 and B5): a conflict needs an input that comes
//! about, and a pass needs every outcome that a callee's contract allows.

mod common;

use common::*;
use pudding_verify::{Options, Outcome, Status};

fn check(text: &str) -> Outcome {
    run(&model(text), Options::default())
}

/// A model of the adversarial corpus.
fn pinned(name: &str) -> Outcome {
    let path = format!("{}/../../tests/adversarial/{name}.pudding", env!("CARGO_MANIFEST_DIR"));
    check(&std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}")))
}

/// A control of the access migration: the actor stands outside the scope of what is hidden (D43).
/// Feasibility is undecided for `method`, for this reason, and it is no conflict.
fn undecided(o: &Outcome, method: &str, why: &str) {
    assert_eq!(o.feasibility.status, Status::Inconclusive, "{:?}", o.feasibility);
    let detail = o.feasibility.detail.clone().unwrap_or_default();
    assert!(detail.contains(method) && detail.contains(why), "{detail}");
    // A named method that is undecided is a claim of its own, but never a conflict.
    assert!(!o.claims.iter().any(|c| c.id == method) || verdict(o, method).starts_with("L-"), "{method} is settled");
    assert!(o.stuck.is_empty(), "{:?}", o.stuck);
}

/// Feasibility passed. Whether that is proved for this method, for any number of objects.
fn proved(text: &str, method: &str) -> bool {
    let o = check(text);
    assert_eq!(o.feasibility.status, Status::Passed, "{:?}\n{text}", o.feasibility);
    let proved = o.unbounded.contains(&method.to_string());
    let detail = o.feasibility.detail.clone().unwrap_or_default();
    assert_eq!(o.feasibility_bound, (!proved).then_some(2), "{detail}");
    assert_eq!(detail.contains("(a bounded search, not a proof)"), !proved, "{detail}");
    proved
}

const LIMITED: &str = "
entity Lamp:
    attribute ~lit(self) := opaque \"Lit\"
    attribute ~left(self) := opaque \"Left\"
    ensures ~atMostTwo :=
        for all Lamp(b):
            for all Lamp(c):
                (self = b or b = c or self = c) if (self.~lit() and b.~lit() and c.~lit())

    action light():
        accepts if true
        changes only self.~lit(), self.~left()
        ensures self.~lit()

closes entity *(Lamp)
";

/// The search ends before a third lamp is lit, a proof does not.
#[test]
fn a_method_that_gets_stuck_in_a_larger_world_is_not_proved_to_finish() {
    let text = LIMITED;
    assert!(!proved(text, "Lamp.light"));
    let o = run(&model(text), Options { scope: 4, ..Options::default() });
    assert_eq!(verdict(&o, "Lamp.light"), "Conflicted");
    // Without the promise it can, or if it may take itself off the limit.
    assert!(proved(&text.replace("        ensures self.~lit()\n", ""), "Lamp.light"));
    assert!(proved(
        &text.replace("self = c) if", "self = c or !(self.~left() and b.~left() and c.~left())) if"),
        "Lamp.light"
    ));
}

/// Two writes, and a constraint for which both are needed. What is right depends on the world.
#[test]
fn a_way_to_finish_may_depend_on_what_is_seen() {
    let text = "
entity Door:
    attribute ~open(self) := opaque \"Open\"
    attribute ~locked(self) := opaque \"Locked\"
    ensures ~safe := !(self.~open() and self.~locked())

    action toggle():
        accepts if true
        changes only self.~open(), self.~locked()
        ensures self.~open() if !old(self.~open())
        ensures !self.~open() if old(self.~open())
        ensures self.~locked() if old(self.~open())
";
    assert!(proved(text, "Door.toggle"));
}

/// Mentioning a fact takes no authority, wherever it is declared (D72). An action that has to choose by it can.
#[test]
fn a_choice_may_depend_on_any_fact() {
    let text = "
closed enum Side: Left, Right

private entity Map:
    attribute ~leftClosed(self) := opaque \"Left is closed\"
    closes action *

entity Guide:
    closes action *
    action choose(m: Map) returns Side:
        accepts if true
        changes nothing
        ensures result != Side.Left if m.~leftClosed()
        ensures result != Side.Right if !m.~leftClosed()

closes entity *(Map)
closes entity *(Guide)
";
    assert!(proved(text, "Guide.choose"));
}

/// Whether it calls may depend on a fact, too. Only the call needs a permit.
#[test]
fn a_call_may_depend_on_any_fact() {
    let text = "
entity Box:
    attribute ~full(self) := opaque \"Full\"
    attribute ~wanted(self) := opaque \"Wanted\"
    permits Clerk invokes self.fill
    closed action *:
        private action fill():
            accepts if true
            changes only self.~full()
            ensures self.~full()
        private action drain():
            accepts if true
            changes only self.~full()
            ensures !self.~full()

entity Clerk:
    closes action *
    action fill(b: Box):
        accepts if b.~wanted()
        rejects if !b.~wanted()
        changes only b.~full()
        invokes b.fill()
        ensures b.~full() = b.~wanted()

closes entity *(Box)
closes entity *(Clerk)
";
    let o = check(text);
    assert_eq!(o.feasibility.status, Status::Passed, "{:?}", o.feasibility.detail);
    // Without the permit there is no way to fill a box that is wanted.
    let o = check(&text.replace("    permits Clerk invokes self.fill\n", ""));
    assert_eq!(verdict(&o, "Clerk.fill"), "Conflicted");
}

/// That methods finish in small worlds is no premise for a proof about all worlds: the only way to a
/// history of an undeclared lamp is a promise, and nobody can keep it once three lamps are lit.
#[test]
fn no_proof_rests_on_a_bounded_search() {
    let path = "feasibility/promise-kept-only-in-small-worlds";
    let o = pinned(path);
    assert_eq!((o.feasibility.status, o.feasibility_bound), (Status::Passed, Some(2)));
    assert_eq!(verdict(&o, "Lamp.can_light"), "L-bound");
    // The same promise without the limit is kept in every world.
    let file = format!("{}/../../tests/adversarial/{path}.pudding", env!("CARGO_MANIFEST_DIR"));
    let text = std::fs::read_to_string(file).unwrap();
    let (from, to) = (text.find("    ensures ~atMostThree").unwrap(), text.find("    requires can_light").unwrap());
    let o = check(&format!("{}{}", &text[..from], &text[to..]));
    assert_eq!(o.feasibility_bound, None);
    assert_eq!(verdict(&o, "Lamp.can_light"), "Satisfied");
}

#[test]
fn callees_may_do_harm_through_others() {
    for (name, method) in [
        ("calls/callee-spoils-through-calls", "T0.m8"),
        ("calls/callee-births-through-calls", "Top.go"),
        ("calls/backup-spoils-through-calls", "A.top"),
        ("calls/callee-spoils-pair-through-calls", "T0.m8"),
    ] {
        undecided(&pinned(name), method, "through further calls");
    }
    assert_eq!(pinned("calls/callee-repaired").feasibility.status, Status::Passed);
    assert_eq!(pinned("calls/callee-births-stable").feasibility.status, Status::Passed);
}

#[test]
fn constraints_on_deliveries_count() {
    undecided(&pinned("effects/constraint-forbids-delivery"), "T0.m5", "Alarm");
    undecided(&pinned("effects/callee-may-deliver"), "T0.m8", "after which it cannot finish");
}

#[test]
fn methods_of_abstract_entities_are_checked_for_who_has_them() {
    for name in ["abstract-owner-selected", "abstract-owner-sealed", "abstract-owner-empty"] {
        assert_eq!(pinned(&format!("inheritance/{name}")).feasibility.status, Status::Passed, "{name}");
    }
    undecided(
        &pinned("inheritance/abstract-owner-empty-stuck"),
        "Job.advance",
        "no implementation could keep its contract",
    );
    assert_eq!(verdict(&pinned("inheritance/abstract-owner-heir-stuck"), "StoredJob.advance"), "Conflicted");
}

#[test]
fn what_does_not_fit_is_a_limitation() {
    let o = pinned("size/nested-quantifiers");
    assert_eq!(verdict(&o, "deep"), "L-scope");
    let o = pinned("size/nested-in-constraint");
    assert_eq!((o.consistency.status, verdict(&o, "g")), (Status::Inconclusive, "Satisfied"));
    let text = std::fs::read_to_string(format!("{}/../../examples/queue.pudding", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let o = run(&model(&text), Options { scope: u32::MAX, ..Options::default() });
    for check in [&o.consistency, &o.feasibility] {
        assert_eq!(check.status, Status::Inconclusive);
        assert!(check.detail.as_ref().is_some_and(|d| d.contains("L-scope")), "{:?}", check.detail);
    }
    assert_eq!(verdict(&o, "Queue.consistent"), "L-scope");
}

/// Two methods that invoke each other over relations between two objects make a history of
/// gigabytes. The search for it ends; the others go on. `T0.m6` is stuck at a start where `~p1(a5, a5)`
/// holds: `a5.m4` refuses, and so does the backup, which is the same call. Smaller scopes show that,
/// too, and it no longer takes the history that is too large.
#[test]
fn an_unrolling_that_is_too_large_is_given_up() {
    let o = run(
        &model(include_str!("../../../tests/stress-findings/unrolling-too-large/model.pudding")),
        Options::default(),
    );
    assert_eq!(verdict(&o, "T0.m6"), "Conflicted");
    let why = o.feasibility.detail.as_deref().unwrap();
    assert!(
        why.contains("T1.m6: a bounded search would be too large") && why.contains("(L-scope)") && !why.contains("m7"),
        "{why}"
    );
}
