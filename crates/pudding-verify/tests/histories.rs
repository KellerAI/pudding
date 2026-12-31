//! Claims about histories and occurrences. For most proofs there is a small change that makes the
//! claim false, and the proof has to go with it.

mod common;

use common::*;
use pudding_verify::engine::Engine;
use pudding_verify::steps::setting;
use pudding_verify::trace::{History, Hunt, Hunted, Setting};
use pudding_verify::{witness_reach, Options, Outcome, Status};

fn check(text: &str) -> Outcome {
    run(&model(text), Options::default())
}

/// The verdict on `id` with the passage as it is, and with each replacement.
fn compare(text: &str, id: &str, expected: &str, from: &str, changes: &[(&str, &str)]) {
    assert_eq!(text.matches(from).count(), 1, "`{from}`");
    assert_eq!(verdict(&check(text), id), expected, "as it is\n{text}");
    for (to, expected) in changes {
        assert_eq!(verdict(&check(&text.replace(from, to)), id), *expected, "`{from}` replaced by `{to}`");
    }
}

const USE: &str = "
entity Doc:
    attribute ~approved(self) := opaque \"Approved\"

private effect Use(d: Doc):
    permits Worker.run generates self

entity Worker:
    action run(d: Doc):
        accepts if d.~approved()
        rejects if !d.~approved()
        changes nothing
        generates only Use(d)
        generates Use(d)

requires approvedAtUse := for all event e of Use(d): d.~approved() before e
";

#[test]
fn attempts_happen_in_worlds_of_their_own() {
    compare(
        USE,
        "approvedAtUse",
        "Satisfied",
        "        changes nothing\n",
        &[("        changes only d.~approved()\n", "Violated"), ("", "Violated")],
    );
    compare(USE, "approvedAtUse", "Satisfied", "        rejects if !d.~approved()\n", &[("", "Violated")]);
    // Another payload than the one that was checked.
    compare(USE, "approvedAtUse", "Satisfied", "        generates only Use(d)\n", &[("", "Violated")]);
    // Another producer.
    compare(
        USE,
        "approvedAtUse",
        "Satisfied",
        "private effect Use(d: Doc):\n    permits Worker.run generates self\n",
        &[("effect Use(d: Doc)\n", "Violated")],
    );
    // A condition of the promised delivery does not speak about other attempts.
    compare(USE, "approvedAtUse", "Satisfied", "        rejects if !d.~approved()\n        changes nothing\n        generates only Use(d)\n        generates Use(d)\n", &[
        ("        changes only d.~approved()\n        generates only Use(d)\n        generates Use(d) while d.~approved()\n", "Violated"),
    ]);
}

#[test]
fn clauses_of_an_effect_hold_at_each_attempt() {
    let text = USE.replace(
        "    permits Worker.run generates self\n",
        "    permits Worker.run generates self\n    requires d.~approved()\n",
    );
    let id = "Use#requires[1]";
    compare(
        &text,
        id,
        "Satisfied",
        "        changes nothing\n",
        &[("        changes only d.~approved()\n", "Violated")],
    );
}

const DOOR: &str = "
entity Door:
    attribute ~shut(self) := opaque \"Closed\"

    action close():
        accepts if true
        changes only self.~shut()
        ensures self.~shut()

requires ~effective := for all Door(d): for all step e of d.close(): d.~shut() after e
";

#[test]
fn steps_are_read_at_both_ends() {
    compare(DOOR, "effective", "Satisfied", "        ensures self.~shut()\n", &[("", "Violated")]);
    compare(DOOR, "effective", "Satisfied", "d.~shut() after e", &[("d.~shut() before e", "Violated")]);
    // Any step, also of methods that nobody declared.
    compare(DOOR, "effective", "Satisfied", "d.close()", &[("d.*", "Violated")]);
}

#[test]
fn always_and_never_use_induction() {
    let text = "
entity Fuse:
    attribute ~blown(self) := opaque \"Blown\"

    ensures ~start := !self.~blown() if (first or new(self))
    requires fine := never self.~blown()
    requires same := always !self.~blown()

    closed * changes Fuse.~blown():
        Fuse.reset changes Fuse.~blown()

    action reset():
        accepts if true
        changes only self.~blown()
        ensures !self.~blown()
";
    for id in ["Fuse.fine", "Fuse.same"] {
        compare(text, id, "Satisfied", "        ensures !self.~blown()\n", &[("", "Violated")]);
        compare(text, id, "Satisfied", "if (first or new(self))", &[("if first", "Violated")]);
    }
}

const CONTACT: &str = "
entity Peer:
    action receive(sender: Service):
        accepts if true
        changes nothing

    action decline(sender: Service):
        changes nothing
        rejects if true

entity Service:
    requires ~contact := for all Peer(b): (self.beat(b) invokes b.receive(self))

    action beat(b: Peer):
        accepts if true
        invokes b.receive(self)
";

#[test]
fn a_success_made_the_call() {
    let id = "Service.contact";
    let o = check(CONTACT);
    let usable = claim(&o, id).judgments.iter().find(|j| j.name == "usable").unwrap();
    assert_eq!(usable.check.status, Status::Passed);
    compare(
        CONTACT,
        id,
        "Satisfied",
        "        invokes b.receive(self)\n",
        &[
            ("", "Violated"),
            // Refusing is no success.
            ("        invokes fallible b.receive(self)\n", "Satisfied"),
            // The call that runs in the end may be the other one.
            ("        invokes b.decline(self) otherwise b.receive(self)\n", "L-induction"),
            ("        invokes b.receive(self) otherwise b.decline(self)\n", "L-induction"),
        ],
    );
    // Somebody else's peer.
    compare(
        CONTACT,
        id,
        "Satisfied",
        "self.beat(b) invokes",
        &[("self.beat invokes", "Violated"), ("self.* invokes", "Violated")],
    );
    // Nobody ever succeeds: true, and it says so.
    let never = check(
        &CONTACT
            .replace("        invokes b.receive(self)\n", "        rejects if true\n        invokes b.receive(self)\n")
            .replace("    action beat(b: Peer):\n        accepts if true\n", "    action beat(b: Peer):\n"),
    );
    assert_eq!(verdict(&never, id), "Satisfied");
    let usable = claim(&never, id).judgments.iter().find(|j| j.name == "usable").unwrap();
    assert_eq!(usable.check.status, Status::Inconclusive);
}

const REACH: &str = "
entity Latch:
    attribute ~shut(self) := opaque \"Closed\"
    ensures ~start := !self.~shut() if (first or new(self))

    action close():
        accepts if true
        changes only self.~shut()
        ensures self.~shut()

    closes action *

requires ~each := for all Latch(l): reachable l.~shut()
";

#[test]
fn a_history_for_every_identity() {
    compare(
        REACH,
        "each",
        "Satisfied",
        "        ensures self.~shut()\n",
        &[("        ensures !self.~shut()\n", "L-bound")],
    );
    // Two that may be the same.
    let two = REACH.replace(
        "for all Latch(l): reachable l.~shut()",
        "for all Latch(l): for all Latch(k): reachable (l.~shut() and !k.~shut())",
    );
    assert_eq!(verdict(&check(&two), "each"), "L-bound");
    // Whether it is broken is not for the history to choose.
    let broken = REACH
        .replace("    attribute ~shut", "    attribute broken(self) := opaque \"Broken\"\n    attribute ~shut")
        .replace("        changes only", "        rejects if self.broken()\n        changes only");
    assert_eq!(verdict(&check(&broken), "each"), "L-bound");
    // What is true at the end of that history need not be true at the end of every other one.
    let mixed = REACH.replace("reachable l.~shut()", "(reachable l.~shut()) and l.~shut()");
    assert_ne!(verdict(&check(&mixed), "each"), "Satisfied");
}

#[test]
fn deliveries_count_for_whoever_is_above() {
    let text = "
entity Blob:
    pass

private effect Stored(b: Blob):
    permits Sink.persist generates self

entity Sink:
    action persist(b: Blob):
        accepts if !b.secret()
        rejects if b.secret()
        generates only Stored(b)
        generates Stored(b)

entity Relay:
    action pass_on(b: Blob, sink: Sink):
        invokes fallible sink.persist(b)

requires clean := never (for some Blob(b): b.secret() and generated Stored(b))
"
    .replace("entity Blob:\n    pass\n", "entity Blob:\n    attribute secret(self) := opaque \"Secret\"\n");
    compare(&text, "clean", "Satisfied", "        rejects if b.secret()\n", &[("", "Violated")]);
    compare(&text, "clean", "Satisfied", "        generates only Stored(b)\n", &[("", "Violated")]);
    // What was not secret when it was stored may be so by the end of the step.
    let mutable = text.replace("attribute secret", "attribute ~secret").replace("b.secret()", "b.~secret()");
    assert_eq!(verdict(&check(&mutable), "clean"), "Violated");
}

#[test]
fn a_witness_shows_only_what_one_history_can_show() {
    let m = model(
        &REACH
            .replace("requires ~each", "    attribute stuck(self) := never self.~shut()\n\nrequires ~each")
            .replace("    closes action *\n\n    attribute", "    closes action *\n    attribute"),
    );
    let ask = |name: &str| witness_reach(&m, &Options::default(), name).unwrap();
    assert!(ask("Latch.shut").history.is_some());
    let w = ask("Latch.stuck");
    assert!(w.found.is_none() && w.note.as_ref().is_some_and(|n| n.contains("all histories")), "{:?}", w.note);
}

#[test]
fn an_undeclared_descendant_may_never_get_there() {
    let text = "
entity Door:
    attribute ~shut(self) := opaque \"Shut\"
    ensures ~start := !self.~shut() if (first or new(self))

    action push():
        accepts if true
        changes only self.~shut()

requires ~each := for all Door(d): reachable d.~shut()
";
    // This is one, and it breaks nothing that Door promises.
    let stiff = format!("{text}\nentity Stiff(Door):\n    override action push():\n        ensures !self.~shut()\n\nclosed * changes Door.~shut():\n    Door.push changes Door.~shut()\n");
    assert_ne!(verdict(&check(&stiff), "each"), "Satisfied");
    assert_eq!(verdict(&check(text), "each"), "L-steps");
    // Closing the family is not enough: `push` may succeed and leave the door open (D77).
    let closed = format!("{text}\ncloses entity *(Door)\n");
    assert_eq!(verdict(&check(&closed), "each"), "L-steps");
    let pushed = "        changes only self.~shut()\n        ensures self.~shut()\n";
    let closed = closed.replace("        changes only self.~shut()\n", pushed);
    assert_eq!(verdict(&check(&closed), "each"), "Satisfied");
    // A promise binds every descendant, but not if the method may refuse.
    let promise = text.replace(
        "        changes only self.~shut()\n",
        "        changes only self.~shut()\n        ensures self.~shut()\n",
    );
    let o = check(&promise);
    assert_eq!(verdict(&o, "each"), "Satisfied");
    assert!(claim(&o, "each").supports.iter().any(|s| s == "Door.push#ensures[1]"), "{:?}", claim(&o, "each").supports);
    let refusing = promise.replace(
        "        changes only self.~shut()\n",
        "        rejects if !self.~shut()\n        changes only self.~shut()\n",
    );
    let refusing = refusing.replace("        accepts if true\n", "");
    assert_eq!(verdict(&check(&refusing), "each"), "L-bound");
    // Nor if nothing says that it succeeds.
    let open = promise.replace("        accepts if true\n", "");
    assert_eq!(verdict(&check(&open), "each"), "L-steps");
}

#[test]
fn an_undeclared_method_is_no_witness() {
    // Only a method that nobody declared could shut it.
    let text = "
entity Door:
    attribute ~shut(self) := opaque \"Shut\"
    ensures ~start := !self.~shut() if (first or new(self))

    action look():
        accepts if true
        changes nothing

closes entity *(Door)
requires ~each := for all Door(d): reachable d.~shut()
";
    assert_eq!(verdict(&check(text), "each"), "L-bound");
}

const FIRE: &str = "
guarded effect Ping(t: Tool)
entity Tool:
    permits self.fire generates Ping(self)
    requires ~alone := for all Tool(t): (never generated Ping(t)) if t != self
    closed action *:
        action fire(o: Tool):
            accepts if true
            generates Ping(self)
        action help(o: Tool):
            accepts if true
closes entity *(Tool)
";

#[test]
fn a_method_may_run_beneath_itself_on_another_object() {
    // No longer: a method never runs beneath itself, whatever the object. `help` makes the nested call.
    let alone = check(&FIRE.replace("        action help(o: Tool):\n            accepts if true\n", ""));
    assert_eq!(verdict(&alone, "Tool.alone"), "L-induction");
    compare(
        FIRE,
        "Tool.alone",
        "Violated",
        "            generates Ping(self)\n        action help(o: Tool):\n            accepts if true\n",
        &[
            (
                "            generates Ping(self)\n            never invokes *\n        action help(o: Tool):\n            never invokes *\n",
                "Satisfied",
            ),
            (
                "            generates Ping(self)\n            generates only Ping(self)\n        action help(o: Tool):\n            generates only Ping(self)\n",
                "Satisfied",
            ),
            // `help` cannot make the call. The proof does not know that `fire` cannot either.
            ("            generates Ping(self)\n        action help(o: Tool):\n            never invokes *\n", "L-induction"),
        ],
    );
    compare(
        FIRE,
        "Tool.alone",
        "Violated",
        "closes entity *(Tool)\n",
        &[("closes entity *(Tool)\nblocks Tool.* invokes Tool.fire\n", "Satisfied")],
    );
    // The same for undeclared methods of one owner.
    let undeclared = "
guarded effect Ping(t: Tool)
entity Tool:
    permits self generates Ping(self)
    requires ~alone := for all Tool(t): (never generated Ping(t)) if t != self
closes entity *(Tool)
";
    compare(
        undeclared,
        "Tool.alone",
        "Violated",
        "closes entity *(Tool)\n",
        &[("closes entity *(Tool)\nblocks Tool.* invokes Tool.*\n", "Satisfied")],
    );
}

#[test]
fn a_nested_run_has_its_own_arguments_and_entry() {
    let text = "
guarded effect Ping(t: Tool)
entity Tool:
    attribute loud(self) := opaque \"Loud\"
    attribute ~armed(self) := opaque \"Armed\"
    permits self.fire generates Ping(self)
    ensures ~idle := !self.~armed()
    closed action *:
        action fire(o: Tool):
            accepts if !(self.loud() and !self.~armed())
            rejects if self.loud() and !self.~armed()
            changes only o.~armed()
        action help(o: Tool):
            accepts if true
closes entity *(Tool)
closed * changes Tool.~armed():
    Tool.fire changes Tool.~armed()
requires ~quiet := for all Tool(t): (never generated Ping(t)) if t.loud()
blocks * creates Tool
";
    // `help` runs `fire` on two tools in one step, and has no other way to arm one.
    // Without the write nobody loud is ever armed, at whatever depth.
    compare(
        text,
        "quiet",
        "Violated",
        "            changes only o.~armed()\n",
        &[("            changes nothing\n", "Satisfied")],
    );
}

#[test]
fn guards_of_a_caller_hold_when_it_is_entered() {
    let text = "
private effect Ping():
    permits Sink.send generates self
entity Assistant:
    static attribute ~busy() := opaque \"Some assistant is busy\"
    requires quiet := never generated Ping()
    closed action *:
        action work():
            accepts if !Assistant.~busy()
            rejects if Assistant.~busy()
            changes only Assistant.~busy()
entity Sink:
    closed action *:
        action send():
            accepts if Assistant.~busy()
            rejects if !Assistant.~busy()
            changes nothing
            generates Ping()
entity Relay:
    closed action *:
        action go(a: Assistant):
            accepts if !Assistant.~busy()
            rejects if Assistant.~busy()
            invokes a.work()
blocks (* except Relay.go) invokes Assistant.work
closes entity *(Assistant)
closes entity *(Sink)
closes entity *(Relay)
";
    // What the caller cannot change stays as it was at its entry.
    compare(
        text,
        "Assistant.quiet",
        "Violated",
        "            changes only Assistant.~busy()\n",
        &[("            changes nothing\n", "Satisfied")],
    );
}

#[test]
fn a_binding_without_a_match_has_no_value() {
    let text = "
entity P:
    closes action *
entity A:
    attribute ~own(self, p: P) := opaque \"Owner\"
    ensures ~u := for some unique P(p): self.~own(p)
    given ~owner: some unique P(p) where self.~own(p)
    closed action *:
        action take(p: P):
            accepts if true
            changes only self.~own(*)
            ensures self.~own(p)
            requires self.~owner = p
        action help(p: P):
            accepts if true
closes entity *(A)
closes entity *(P)
";
    // `help` may write between two runs of `take`, which alone never runs twice in a step.
    // At a nested exit both may own it. Neither `=` nor `!=` has an answer there.
    for goal in ["self.~owner = p", "self.~owner != p", "!(self.~owner = p)"] {
        let o = check(&text.replace("requires self.~owner = p", &format!("requires {goal}")));
        let expected = if goal == "self.~owner = p" { "L-binding" } else { "Violated" };
        assert_eq!(verdict(&o, "A.take#requires[1]"), expected, "{goal}");
        assert_eq!(verdict(&o, "A.owner#given"), "Satisfied");
    }
    let o = check(text);
    let why = &claim(&o, "A.take#requires[1]").limitation.as_ref().unwrap().text;
    assert!(why.contains("A.owner#given"), "{why}");
    // What holds or fails whoever the owner is does not depend on it.
    compare(
        text,
        "A.take#requires[1]",
        "L-binding",
        "requires self.~owner = p",
        &[
            ("requires self.~own(p) or self.~owner = p", "Satisfied"),
            ("requires !self.~own(p) and self.~owner = p", "Violated"),
            // Written so that the exit has one owner, or without callers inside a step.
            ("ensures for all P(q): !self.~own(q) if q != p\n            requires self.~owner = p", "Satisfied"),
        ],
    );
}

const SWITCHED: &str = "
closed enum K: A, B
entity Door:
    static attribute enabled() := opaque \"Doors work\"
    attribute heavy(self) := opaque \"Heavy\"
    attribute kind(self, k: K) := opaque \"Kind\"
    attribute ~open(self) := opaque \"Open\"
    ensures ~s := !self.~open() if (first or new(self))
    requires openable := reachable self.~open()
    closed action *:
        action push():
            accepts if true
            changes only self.~open()
            ensures self.~open()
        action kick():
            accepts if self.heavy()
            rejects if !self.heavy()
            changes only self.~open()
            ensures self.~open()
closes entity *(Door)
";

#[test]
fn a_witness_counts_for_the_fixed_facts_it_depends_on() {
    compare(
        SWITCHED,
        "Door.openable",
        "Satisfied",
        "accepts if true",
        &[
            ("rejects if false", "L-steps"),
            ("accepts if Door.enabled()\n            rejects if !Door.enabled()", "L-bound"),
            // Either method will do.
            ("accepts if !self.heavy()\n            rejects if self.heavy()", "Satisfied"),
            ("accepts if !self.kind(K.A)\n            rejects if self.kind(K.A)", "L-bound"),
            ("accepts if !(self.kind(K.A) and !self.kind(K.A))\n            rejects if self.kind(K.A) and !self.kind(K.A)", "Satisfied"),
            // Some other door may have to be heavy, and perhaps none is.
            ("accepts if for some Door(d): d.heavy()\n            rejects if !(for some Door(d): d.heavy())", "L-bound"),
        ],
    );
    // What the constraints rule out needs no witness.
    let guarded =
        SWITCHED.replace("accepts if true", "accepts if Door.enabled()\n            rejects if !Door.enabled()");
    let with = |rule: &str| guarded.replace("closes entity", &format!("{rule}\ncloses entity"));
    let o = check(&with("ensures on := Door.enabled()"));
    assert_eq!(verdict(&o, "Door.openable"), "Satisfied");
    assert!(claim(&o, "Door.openable").supports.iter().any(|s| s == "on"), "{:?}", claim(&o, "Door.openable").supports);
    assert_eq!(verdict(&check(&with("ensures ~each := for all Door(d): d.heavy()")), "Door.openable"), "Satisfied");
    assert_eq!(
        verdict(
            &check(&with("ensures ~one := for all Door(d): (for all Door(e): d = e if d.heavy() and e.heavy())")),
            "Door.openable"
        ),
        "L-bound"
    );
    let o = check(&guarded);
    let why = &claim(&o, "Door.openable").limitation.as_ref().unwrap().text;
    assert!(
        why.contains("Door.enabled()")
            && why.contains("Door.heavy(door1)")
            && (why.contains("Door.push on door1") || why.contains("Door.kick on door1")),
        "{why}"
    );
}

#[test]
fn every_participant_and_value_needs_a_witness() {
    let text = "
closed enum K: A, B
finite entity Node:
    pass
finite entity Special(Node):
    pass
model M:
    attribute ~up(n: Node) := opaque \"Up\"
    attribute ~on(k: K) := opaque \"On\"
    ensures ~s := (for all Node(n): !~up(n)) if first
    ensures ~t := (for all K(k): !~on(k)) if first
    requires canUp := for all Node(n): reachable ~up(n)
    requires canOn := for all K(k): reachable ~on(k)
    closed action *:
        action raise(n: Node):
            accepts if true
            changes only self.~up(n)
            ensures ~up(n)
        action flip(k: K):
            accepts if true
            changes only self.~on(k)
            ensures ~on(k)
closes entity *(Node)
closes entity *(Special)
";
    compare(
        text,
        "M.canUp",
        "Satisfied",
        "            accepts if true\n            changes only self.~up(n)\n",
        &[("            accepts if !(for some Special(x): x = n)\n            rejects if for some Special(x): x = n\n            changes only self.~up(n)\n", "L-bound")],
    );
    compare(
        text,
        "M.canOn",
        "Satisfied",
        "            accepts if true\n            changes only self.~on(k)\n",
        &[(
            "            accepts if k != K.B\n            rejects if k = K.B\n            changes only self.~on(k)\n",
            "L-bound",
        )],
    );
    // Somebody may have declared another participant.
    compare(text, "M.canUp", "Satisfied", "closes entity *(Node)\n", &[("", "L-bound")]);
    let all = text.replace("        action flip", "        action gate():\n            accepts if for all Node(n): ~up(n)\n            rejects if for some Node(n): !~up(n)\n            changes only self.~on(K.A)\n            ensures ~on(K.A)\n        action flip").replace("            accepts if true\n            changes only self.~on(k)\n", "            accepts if k != K.A\n            rejects if k = K.A\n            changes only self.~on(k)\n");
    compare(&all, "M.canOn", "Satisfied", "closes entity *(Node)\n", &[("", "L-bound")]);
}

#[test]
fn observed_objects_are_not_interchangeable() {
    let text = "
entity Door:
    attribute stiff(self) := opaque \"Stiff\"
    attribute ~shut(self) := opaque \"Shut\"
    closed action *:
        action push():
            accepts if !self.stiff()
            rejects if self.stiff()
            changes only self.~shut()
            ensures self.~shut()
    requires canShut := reachable self.~shut()
closes entity *(Door)
blocks * creates Door
";
    let m = model(text);
    let ask = |shut: &str, stiff: &str, coverage: &str| {
        let json = format!(
            "{{\"entities\":{{\"Door\":{{\"instances\":[\"d1\",\"d2\"],\"coverage\":\"complete\"}}}},\"relations\":{{\"Door.shut\":{{\"true\":[{shut}],\"coverage\":\"complete\"}},\"Door.stiff\":{{\"true\":[{stiff}],\"coverage\":\"{coverage}\"}}}}}}"
        );
        let o = run(&m, Options { start: Some(common::observed(&m, &json)), ..Options::default() });
        verdict(&o, "Door.canShut")
    };
    assert_eq!(ask("", "", "complete"), "Satisfied");
    assert_eq!(ask("[\"d1\"]", "[\"d1\"]", "complete"), "Satisfied");
    assert_eq!(ask("[\"d1\"]", "[\"d2\"]", "complete"), "L-bound");
    assert_eq!(ask("[\"d2\"]", "[\"d1\"]", "complete"), "L-bound");
    // Whether d2 is stiff was not observed.
    assert_eq!(ask("[\"d1\"]", "", "partial"), "L-bound");
}

#[test]
fn what_a_method_cannot_do_proves_nothing() {
    let text = "
effect Ping()
entity Lamp:
    attribute ~on(self) := opaque \"On\"
    attribute ~hot(self) := opaque \"Hot\"
    ensures ~dark := !self.~on() if (first or new(self))
    ensures ~cold := !self.~hot() if (first or new(self))
    requires ~safe := !self.~on()
    requires ~cool := !self.~hot()
    requires quiet := never generated Ping()
    closed action *:
        action light(h: Helper):
            accepts if true
            changes only self.~on()
            ensures self.~on()
            invokes h.help()
        action look(h: Helper):
            accepts if true
            changes nothing
            requires !self.~on()
final entity Helper:
    private action help():
        accepts if true
closes entity *(Lamp)
blocks * generates Ping
";
    let o = check(text);
    assert_eq!(verdict(&o, "Lamp.light"), "Conflicted");
    assert_eq!(verdict(&o, "Lamp.safe"), "L-conflict");
    assert_eq!(claim(&o, "Lamp.safe").unestablished, ["Lamp.light"]);
    // A goal of another method may rest on it too.
    assert_eq!(verdict(&o, "Lamp.look#requires[1]"), "L-induction");
    // What light may do in any case is not the reason for these.
    assert_eq!(verdict(&o, "Lamp.cool"), "Satisfied");
    assert_eq!(verdict(&o, "Lamp.quiet"), "Satisfied");
}

#[test]
fn every_way_out_of_a_contradiction_counts() {
    let text = "
entity B:
    closed action *:
        action n():
            accepts if true
            changes nothing
entity A:
    attribute ~x(self) := opaque \"X\"
    ensures ~s := !self.~x() if (first or new(self))
    requires calls := A.m invokes B.n
    requires others := A.k invokes B.n
    requires ~unset := !self.~x()
    closed action *:
        action m(b: B):
            accepts if true
            invokes b.n()
            changes only self.~x()
            ensures self.~x()
            ensures !self.~x()
        action k(b: B):
            accepts if true
            changes nothing
            invokes b.n()
closes entity *(A)
";
    let o = check(text);
    assert_eq!(verdict(&o, "A.m"), "Conflicted");
    assert_eq!(verdict(&o, "A.calls"), "L-conflict");
    assert_eq!(verdict(&o, "A.unset"), "L-conflict");
    assert_eq!(verdict(&o, "A.others"), "Satisfied");
}

#[test]
fn an_abstract_contract_has_to_be_keepable() {
    let text = "
abstract entity Task:
    attribute ~done(self) := opaque \"Done\"
    abstract action run():
        accepts if true
        changes nothing
        ensures self.~done()
";
    let o = check(text);
    assert_eq!(o.feasibility.status, Status::Failed);
    assert_eq!(verdict(&o, "Task.run"), "Conflicted");
    // An implementation to come changes what it inherits (D80).
    let writes = text.replace("changes nothing", "changes only self.~done()");
    let granted = |text: &str| {
        let text =
            text.replace("changes only self.~done()", "invokes self.finish()\n        changes only self.~done()");
        text.replace("    abstract action", "    action finish():\n        accepts if true\n        changes only self.~done()\n        ensures self.~done()\n    abstract action")
    };
    for fine in [
        writes.clone(),
        granted(&writes),
        text.replace("accepts if true", "accepts if self.~done()\n        rejects if !self.~done()"),
        text.replace("        accepts if true\n", ""),
        text.replace("    abstract action", "    ensures ~ready := self.~done()\n    abstract action"),
    ] {
        assert_eq!(check(&fine).feasibility.status, Status::Passed, "{fine}");
    }
    // Nobody can run it, so no input can occur. It is not fine either.
    let sealed = format!("{text}closes entity *(Task)\n");
    let o = check(&sealed);
    assert_eq!(o.feasibility.status, Status::Inconclusive);
    assert!(
        o.feasibility
            .detail
            .as_ref()
            .is_some_and(|d| d.contains("Task.run: no implementation could keep its contract")),
        "{:?}",
        o.feasibility.detail
    );
    assert_eq!(
        check(&granted(&sealed.replace("changes nothing", "changes only self.~done()"))).feasibility.status,
        Status::Passed
    );
    // With an implementation that is where the conflict is.
    let o = check(&format!("{sealed}entity Job(Task):\n    override action run():\n        pass\n"));
    assert_eq!(verdict(&o, "Job.run"), "Conflicted");
    assert!(o.claim("Task.run").is_none());
}

#[test]
fn a_guarantee_about_steps_does_not_block_the_start() {
    let text = "
entity Door:
    attribute ~shut(self) := opaque \"Shut\"
    ensures ~keeps := old(self.~shut()) if !first and !new(self)
    requires ~never_shuts := !enters(self.~shut()) if !new(self)
closes entity *(Door)
";
    let o = check(text);
    assert_eq!(o.consistency.status, Status::Passed, "{:?}", o.consistency.detail);
    assert_eq!(verdict(&o, "Door.never_shuts"), "Satisfied");
    // Written as one condition, or with the start on the other side.
    for same in ["(first or new(self)) or old(self.~shut())", "!(!first and !new(self) and !old(self.~shut()))"] {
        let o = check(&text.replace("old(self.~shut()) if !first and !new(self)", same));
        assert_eq!(o.consistency.status, Status::Passed, "{same}");
        assert_eq!(verdict(&o, "Door.never_shuts"), "Satisfied", "{same}");
    }
    // What has no value at a start still blocks.
    let o = check(&text.replace("if !first and !new(self)", "if !new(self) or first"));
    assert_ne!(o.consistency.status, Status::Passed);
}

#[test]
fn a_start_may_lack_the_object_that_a_goal_asks_for() {
    let text = "
closed enum Side: Left, Right
entity Door:
    attribute ~shut(self, s: Side) := opaque \"Shut\"
requires ~goal := for some Door(d): (reachable d.~shut(Side.Left))
closes entity *(Door)
";
    assert_eq!(verdict(&check(text), "goal"), "L-steps");
    let either = text.replace(
        "for some Door(d): (reachable d.~shut(Side.Left))",
        "for all Door(e): for some Door(d): (reachable d.~shut(Side.Left))",
    );
    assert_eq!(verdict(&check(&either), "goal"), "L-steps");
    // Values of an enum are always there, and inside `reachable` the history provides the object.
    for (tilde, fine) in [
        ("~", "for all Door(d): for some Side(s): (reachable d.~shut(s))"),
        ("", "reachable (for some Door(d): d.~shut(Side.Left))"),
    ] {
        let line = format!("requires {tilde}goal := {fine}");
        let o = check(&text.replace("requires ~goal := for some Door(d): (reachable d.~shut(Side.Left))", &line));
        assert_eq!(verdict(&o, "goal"), "Satisfied", "{fine}");
    }
}

const LAMP: &str = "
entity Lamp:
    attribute heavy(self) := opaque \"Heavy\"
    attribute ~on(self) := opaque \"On\"
    ensures ~dark := !self.~on() if (first or new(self))
    ensures light := !self.heavy()
    requires can_light := reachable self.~on()

    action switch():
        accepts if !self.heavy()
        changes only self.~on()
        rejects if self.heavy()
        ensures self.~on()

closes entity *(Lamp)
";

fn supports(o: &Outcome, id: &str) -> Vec<String> {
    o.claims.iter().find(|c| c.id == id).unwrap_or_else(|| panic!("no {id}")).supports.clone()
}

/// One history per kind of choice is a proof only if these are all kinds, so the reasons for that
/// are premises, and each of them can be withdrawn.
#[test]
fn a_proof_by_histories_says_why_they_are_all() {
    let m = model(LAMP);
    let o = run(&m, Options::default());
    assert_eq!(verdict(&o, "Lamp.can_light"), "Satisfied");
    // The seal: no other kind of lamp. The fixed fact: no lamp is heavy, so none is without a history.
    assert_eq!(
        supports(&o, "Lamp.can_light"),
        ["Lamp#closes-descendants", "Lamp.light", "Lamp.switch#accepts[1]", "Lamp.switch#ensures[1]"]
    );
    for (id, expected) in [
        // What `switch` owes, every kind of lamp owes. That is another proof.
        ("Lamp#closes-descendants", "Satisfied"),
        ("Lamp.light", "L-bound"),
        ("Lamp.switch#accepts[1]", "L-steps"),
        ("Lamp.switch#ensures[1]", "L-steps"),
    ] {
        let o = run(&m, Options { without: vec![id.into()], ..Options::default() });
        assert_eq!(verdict(&o, "Lamp.can_light"), expected, "without {id}");
    }
}

/// For undeclared descendants there is no history to show. That one exists follows from a promise.
#[test]
fn a_history_of_somebody_undeclared_rests_on_a_promise() {
    let text = LAMP.replace("closes entity *(Lamp)\n", "").replace("        rejects if self.heavy()\n", "");
    let m = model(&text);
    let o = run(&m, Options::default());
    assert_eq!(verdict(&o, "Lamp.can_light"), "Satisfied");
    let on = supports(&o, "Lamp.can_light");
    assert!(on.contains(&"Lamp.switch#ensures[1]".to_string()), "{on:?}");
    let without = vec!["Lamp.switch#ensures[1]".to_string()];
    let o = run(&m, Options { without, ..Options::default() });
    assert_eq!(verdict(&o, "Lamp.can_light"), "L-steps");
}

/// One history shows the successes of everyone who succeeds in it, and what is shown for all methods
/// at once is what a search for each of them shows.
#[test]
fn a_history_witnesses_every_success_in_it() {
    let text = "
entity Lamp:
    attribute ~lit(self) := opaque \"Lit\"
    attribute ~broken(self) := opaque \"Broken\"
    ensures ~dark := !self.~lit() and !self.~broken() if (first or new(self))
    closes action *
    action wire():
        accepts if true
        changes only self.~lit()
        ensures self.~lit()
    action press():
        accepts if true
        invokes self.wire()
        changes only self.~lit()
    action enter():
        accepts if true
        invokes self.press()
        changes only self.~lit()
    action dim():
        accepts if self.~lit()
        rejects if !self.~lit()
        changes only self.~lit()
        ensures !self.~lit()
    action mend():
        accepts if self.~broken()
        rejects if !self.~broken()
        changes only self.~broken()
# Otherwise one operation introduces a broken lamp and mends it.
blocks * creates Lamp
";
    let m = model(text);
    let options = Options::default();
    let engine = Engine::new(&m, &options, Default::default()).expect("a solver");
    let all: Vec<_> = m.methods.iter().map(|x| x.id).collect();
    let mut together = Hunt::new(setting(&engine));
    assert_eq!(together.successes(&all).expect("a solver"), None);
    let mut alone = Hunt::new(setting(&engine));
    for x in &m.methods {
        let target = |h: &History, set: &Setting, k: usize| h.some_visit(set, k, &[x.id], None, false);
        let found = alone.find(1, &target).expect("a solver");
        assert_eq!(matches!(found, Hunted::Found(_)), together.succeeded().contains(&x.id), "{}", x.path);
        assert_eq!(!x.path.ends_with("mend"), together.succeeded().contains(&x.id), "{}", x.path);
    }
    // `enter` shows itself and the two below it.
    let outer: Vec<_> = m.methods.iter().filter(|x| x.path.ends_with("enter")).map(|x| x.id).collect();
    let mut one = Hunt::new(setting(&engine));
    one.successes(&outer).expect("a solver");
    assert!(one.succeeded().len() >= 3);
    assert_eq!(one.checks(), 1);
}

/// A success that needs more steps than one search has room for: what it lacks is brought about one
/// thing at a time, and the whole is replayed from the start.
#[test]
fn a_success_may_need_a_long_way() {
    let text = "
entity Rocket:
    attribute ~a(self) := opaque \"A\"
    attribute ~b(self) := opaque \"B\"
    attribute ~c(self) := opaque \"C\"
    attribute ~d(self) := opaque \"D\"
    attribute ~e(self) := opaque \"E\"
    ensures ~none := !self.~a() and !self.~b() and !self.~c() and !self.~d() and !self.~e() if (first or new(self))
    closes action *
    action doA():
        accepts if true
        changes only self.~a()
        ensures self.~a()
    action doB():
        accepts if self.~a()
        rejects if !self.~a()
        changes only self.~b()
        ensures self.~b()
    action doC():
        accepts if self.~b()
        rejects if !self.~b()
        changes only self.~c()
        ensures self.~c()
    action doD():
        accepts if self.~c()
        rejects if !self.~c()
        changes only self.~d()
        ensures self.~d()
    action launch():
        accepts if self.~d()
        rejects if !self.~d()
        changes nothing
    action idle():
        accepts if self.~e()
        rejects if !self.~e()
        changes nothing
";
    let m = model(text);
    let options = Options::default();
    let engine = Engine::new(&m, &options, Default::default()).expect("a solver");
    let mut hunt = Hunt::new(Setting { steps: 2, ..setting(&engine) });
    let all: Vec<_> = m.methods.iter().map(|x| x.id).collect();
    hunt.successes(&all).expect("a solver");
    for x in &m.methods {
        assert_eq!(!x.path.ends_with("idle"), hunt.succeeded().contains(&x.id), "{}", x.path);
    }
}
