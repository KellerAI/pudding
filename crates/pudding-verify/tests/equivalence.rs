//! Logically equal formulas have equal verdicts, whoever uses them and wherever they are written (D72). A
//! definition, a split of one, or a `given` names something and asks for no permission.
mod common;
use common::*;
use pudding_verify::{Options, Outcome};

fn check(text: &str) -> Outcome {
    run(&model(text), Options::default())
}

/// Every version of `text` with `from` replaced has the same verdicts and the same feasibility.
#[track_caller]
fn same(text: &str, from: &[&str], versions: &[&[&str]], expected: &[(&str, &str)]) {
    let first = check(text);
    for (id, v) in expected {
        assert_eq!(verdict(&first, id), *v, "{id}");
    }
    for to in versions {
        let mut other = text.to_string();
        for (a, b) in from.iter().zip(*to) {
            assert_eq!(other.matches(a).count(), 1, "{a}");
            other = other.replacen(a, b, 1);
        }
        let o = check(&other);
        for (id, _) in expected {
            assert_eq!(verdict(&first, id), verdict(&o, id), "{id} in {other}");
        }
        assert_eq!(first.feasibility.status, o.feasibility.status, "{other}\n{:?}", o.feasibility);
    }
}

const VAULT: &str = "
private entity Vault:
    attribute ~open(self) := opaque \"Open\"
    attribute ~logged(self) := opaque \"Entry in the log\"

    permits Clerk.enter invokes self.unlock

    closes action *

    action unlock():
        changes only self.~open()
        ensures self.~open()

entity Clerk:
    closes action *

    action enter(v: Vault):
        rejects if !(v.~logged() and !v.~open())
        changes only v.~open()
        invokes v.unlock()
        ensures v.~open()
        requires v.~open() and v.~logged()

requires ~shown := for all Vault(v): (v.~logged() and !v.~open()) or v.~open() if v.~logged()
requires ~shutStays := for all Vault(v): v.~logged() and !v.~open() if !new(v) and old(v.~logged() and !v.~open())
";

const REFUSAL: &str = "        rejects if !(v.~logged() and !v.~open())\n";

#[test]
fn a_guard_may_be_named_inlined_or_split() {
    let end = "\n    permits Clerk.enter invokes self.unlock\n";
    same(
        VAULT,
        &[REFUSAL, end],
        &[
            // De Morgan.
            &["        rejects if !v.~logged() or v.~open()\n", end],
            &["        rejects if !v.~logged()\n        rejects if v.~open()\n", end],
            // A definition, by the owner of the facts.
            &[
                "        rejects if !v.~ready()\n",
                "    attribute ~ready(self) := self.~logged() and !self.~open()\n\n    permits Clerk.enter invokes self.unlock\n",
            ],
            // The same in two pieces.
            &[
                "        rejects if !(v.~kept() and v.~shut())\n",
                "    attribute ~kept(self) := self.~logged()\n    attribute ~shut(self) := !self.~open()\n\n    permits Clerk.enter invokes self.unlock\n",
            ],
        ],
        &[("shown", "Satisfied"), ("shutStays", "Violated"), ("Clerk.enter#requires[1]", "Satisfied")],
    );
}

#[test]
fn a_definition_may_belong_to_anybody() {
    let clerk = "entity Clerk:\n    closes action *\n";
    same(
        VAULT,
        &[REFUSAL, clerk],
        &[&[
            "        rejects if !self.~sees(v)\n",
            "entity Clerk:\n    closes action *\n    attribute ~sees(self, v: Vault) := v.~logged() and !v.~open()\n",
        ]],
        &[("shown", "Satisfied"), ("shutStays", "Violated"), ("Clerk.enter#requires[1]", "Satisfied")],
    );
}

const JOB: &str = "
entity Worker:
    pass

entity Job:
    attribute ~heldBy(self, w: Worker) := opaque \"Held by\"
    ensures ~single := for all Worker(a): for all Worker(b): a = b if self.~heldBy(a) and self.~heldBy(b)
    ensures ~held := !(for all Worker(w): !self.~heldBy(w))
    closes action *

    action look():
        changes nothing

    requires ~kept := for all Worker(w): self.~heldBy(w) = old(self.~heldBy(w)) if !new(self) and !new(w)

entity Clerk:
    action wait(j: Job, w: Worker):
        rejects if !j.~heldBy(w)
        changes nothing
        requires j.~heldBy(w)
";

#[test]
fn a_binding_changes_nothing() {
    let owned = "    closes action *\n\n    action look():\n";
    let given =
        "    closes action *\n    given ~holder: some unique Worker(w) where self.~heldBy(w)\n\n    action look():\n";
    let first = check(JOB);
    let with = check(&JOB.replace(owned, given));
    for id in ["Job.kept", "Clerk.wait#requires[1]"] {
        assert_eq!(verdict(&first, id), "Satisfied", "{id}");
        assert_eq!(verdict(&with, id), "Satisfied", "{id}");
    }
    assert_eq!(first.feasibility.status, with.feasibility.status);
    let named = JOB.replace(owned, given).replace(
        "    requires ~kept :=",
        "    requires ~same := self.~holder = old(self.~holder) if !new(self)\n    requires ~kept :=",
    );
    assert_eq!(verdict(&check(&named), "Job.same"), "Satisfied");
}

/// The proof names the inventory that it needs, and does without the seal of the actions (D73).
#[test]
fn a_proof_cites_the_change_inventory() {
    let text = "
entity Queue:
    attribute ~empty(self) := opaque \"Nothing is waiting\"
    requires ~sound := !self.~empty() if old(!self.~empty()) and !new(self)

    closed * changes Queue.~empty():
        Queue.push changes Queue.~empty()

    action push():
        changes only self.~empty()
        ensures !self.~empty()
";
    let o = check(text);
    assert_eq!(verdict(&o, "Queue.sound"), "Satisfied");
    let used = &claim(&o, "Queue.sound").supports;
    for id in ["Queue#closed[1]", "Queue.push#ensures[1]"] {
        assert!(used.iter().any(|s| s == id), "{id}: {used:?}");
    }
}
