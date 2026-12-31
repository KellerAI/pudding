//! Parents, descendants, and descendants that nobody declared (Q6).

mod common;

use common::*;
use pudding_verify::{Options, Status};

fn on(text: &str, id: &str) -> String {
    verdict(&run(&model(text), Options::default()), id).to_string()
}

const DOORS: &str = "
entity Switch:
    attribute ~on(self) := opaque \"On\"

    action flip():
        accepts if true
        changes only self.~on()

abstract entity Door:
    abstract attribute ~shut(self)
    ensures ~start := self.~shut() if (first or new(self))
    requires ~stays := self.~shut()

    action look(s: Switch):
        accepts if true
        changes nothing
        requires self.~shut() if old(self.~shut())

    action press(s: Switch):
        accepts if true
        changes only s.~on()
        requires self.~shut() if old(self.~shut())

entity Real(Door):
    attribute ~shut(self) := opaque \"Shut\"

closed * changes Real.~shut():
    pass
";

#[test]
fn an_undeclared_descendant_may_define_what_is_abstract() {
    // It could be shut exactly while a switch is on, and that is no write to the door.
    assert_eq!(on(DOORS, "Door.stays"), "L-induction");
    // The gap is real: this is such a descendant.
    let declared =
        format!("{DOORS}\nentity Follower(Door):\n    attribute ~shut(self) := for all Switch(s): s.~on()\n");
    assert_eq!(on(&declared, "Door.stays"), "Violated");
    // Without undeclared descendants there is a proof.
    assert_eq!(on(&format!("{DOORS}\ncloses entity *(Door)\n"), "Door.stays"), "Satisfied");
}

#[test]
fn only_a_frame_without_places_keeps_it() {
    assert_eq!(on(DOORS, "Door.look#requires[1]"), "Satisfied");
    assert_ne!(on(DOORS, "Door.press#requires[1]"), "Satisfied");
    assert_eq!(on(&format!("{DOORS}\ncloses entity *(Door)\n"), "Door.press#requires[1]"), "Satisfied");
}

#[test]
fn it_may_depend_on_state_that_nobody_declared() {
    // Nothing that is declared can change at all.
    let text = "
abstract entity Door:
    abstract attribute ~shut(self)
    ensures ~start := self.~shut() if (first or new(self))
    requires ~stays := self.~shut()

blocks * creates Door
";
    assert_eq!(on(text, "Door.stays"), "L-induction");
    // A guarantee pins it.
    let promised = text.replace("    requires ~stays", "    ensures ~pinned := self.~shut()\n    requires ~stays");
    assert_eq!(on(&promised, "Door.stays"), "Satisfied");
}

/// D83: the door is open or shut as the switches are, and nobody writes to it. Growth counts too.
#[test]
fn a_definition_may_follow_a_population() {
    let doors = |switch: &str, more: &str| {
        format!(
            "
entity Switch:
    attribute ~on(self) := opaque \"On\"
{switch}
closed * changes Switch.~on():
    pass

abstract entity Door:
    abstract attribute ~shut(self)
    ensures ~start := self.~shut() if (first or new(self))
    requires ~stays := self.~shut()

entity Follower(Door):
    attribute ~shut(self) := for all Switch(s): s.~on()

closes entity *(Door)
{more}"
        )
    };
    // One more switch, and that one is off.
    assert_eq!(on(&doors("", ""), "Door.stays"), "Violated");
    // Each new switch is on, or there is none.
    let lit = "    ensures ~lit := self.~on() if new(self)\n";
    assert_eq!(on(&doors(lit, ""), "Door.stays"), "Satisfied");
    assert_eq!(on(&doors("", "blocks * creates Switch\n"), "Door.stays"), "Satisfied");
    // The other way around: with `some` a further switch does no harm, whatever it is.
    let some = doors("", "").replace("for all Switch(s): s.~on()", "for some Switch(s): s.~on()");
    assert_eq!(on(&some, "Door.stays"), "Satisfied");
    // The inventory is about the primitive and not about the view. Without it a switch may go off.
    let free = doors(lit, "").replace("closed * changes Switch.~on():\n    pass\n", "");
    assert_eq!(on(&free, "Door.stays"), "Violated");
    // With the family open the same definitions prove nothing. That alone is no refutation either.
    let open = doors(lit, "").replace("closes entity *(Door)\n", "");
    assert_eq!(on(&open, "Door.stays"), "L-induction");
}

const LATCHES: &str = "
entity Latch:
    attribute ~shut(self) := opaque \"Shut\"
    attribute ~stuck(self) := opaque \"Stuck\"

    action close():
        accepts if !self.~stuck()
        rejects if self.~stuck()
        changes only self.~shut()
        ensures self.~shut()

entity Quiet(Latch):
    override action close():
        rejects if self.~stuck()
";

const GUARD: &str = "    override action close():\n        rejects if self.~stuck()";

#[test]
fn an_override_refuses_nothing_that_is_accepted() {
    let feasible = |text: &str| run(&model(text), Options::default());
    let o = feasible(LATCHES);
    assert!(!conflicted(&o, "Quiet.close"), "the same guard is fine");
    let rejecting =
        |more: &str| LATCHES.replace(GUARD, &format!("    override action close():\n        rejects if {more}"));
    for more in ["self.~shut()", "(self.~stuck() or self.~shut())", "true"] {
        assert_eq!(verdict(&feasible(&rejecting(more)), "Quiet.close"), "Conflicted", "{more}");
    }
    // A guard that never applies where the parent accepts, because of a guarantee.
    assert!(!conflicted(&feasible(&rejecting("(self.~shut() and self.~stuck())")), "Quiet.close"));
    // One that would, but in no world that comes about.
    let never = rejecting("self.~shut()")
        .replace("entity Quiet", "    ensures ~loose := !self.~shut() if !self.~stuck()\n\nentity Quiet")
        .replace("        ensures self.~shut()\n", "");
    assert!(!conflicted(&feasible(&never), "Quiet.close"));
}

#[test]
fn an_override_may_refuse_what_was_left_open() {
    // The parent says when it refuses and not when it succeeds (D81).
    let open = LATCHES.replace("        accepts if !self.~stuck()\n", "");
    for more in ["self.~shut()", "true"] {
        let text = open.replace(GUARD, &format!("    override action close():\n        rejects if {more}"));
        assert_eq!(run(&model(&text), Options::default()).feasibility.status, Status::Passed, "{more}");
    }
}

#[test]
fn an_override_accepts_nothing_that_is_refused() {
    let open = LATCHES.replace("        accepts if !self.~stuck()\n", "");
    let accepting =
        |more: &str| open.replace(GUARD, &format!("    override action close():\n        accepts if {more}"));
    let feasible = |text: &str| run(&model(text), Options::default());
    assert_eq!(verdict(&feasible(&accepting("true")), "Quiet.close"), "Conflicted");
    assert_eq!(feasible(&accepting("!self.~stuck()")).feasibility.status, Status::Passed);
}

#[test]
fn an_override_can_lose_every_success() {
    let text = LATCHES.replace("        rejects if self.~stuck()\n\";", "        ensures !self.~shut()\n\";");
    let text = text.replace(
        "    override action close():\n        rejects if self.~stuck()",
        "    override action close():\n        ensures !self.~shut()",
    );
    assert_eq!(on(&text, "Quiet.close"), "Conflicted");
}
