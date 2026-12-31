//! Verdicts, supports and limitations for goals that one world decides.

mod common;

use common::*;
use pudding_verify::{witness_snapshot, Kind, Options, Status, Vacuity, Verdict, VerifyError};

const OWNED: &str = "
entity Principal:
    pass

entity Job:
    attribute ~ownedBy(self, p: Principal) := opaque \"Current assignment\"

    requires ~oneOwner :=
        for some unique Principal(p): self.~ownedBy(p)
";

fn plain(text: &str) -> pudding_verify::Outcome {
    run(&model(text), Options::default())
}

#[test]
fn a_counterexample_has_none_or_two_owners() {
    let o = run(&file("examples/intent.pudding"), Options::default());
    let x = claim(&o, "Job.oneOwner").counterexample().expect("a counterexample");
    let owners = x.worlds[0].facts.values().filter(|v| **v == Some(true)).count();
    assert!(owners == 0 || owners == 2, "{x:?}");
    assert_eq!(x.bindings[0].0, "self");
}

#[test]
fn examples_decided_by_one_world() {
    for (name, id, expected) in [
        ("deployment", "exposed", "Satisfied"),
        ("inventory", "Warehouse.coverage", "Violated"),
        ("support", "Package.compliant", "Satisfied"),
        ("audit", "Audit.covered", "Violated"),
        ("audit", "Audit.accounted", "Violated"),
        ("audit", "Audit.preserved", "Violated"),
        ("roles", "Job.owned", "Violated"),
        ("roles", "Job.owner#given", "Violated"),
        ("retry", "Request.atMostOne", "Violated"),
        ("startup", "Fleet.available", "Violated"),
        ("writing", "Agent.Writing#requires[1]", "Violated"),
    ] {
        let o = run(&file(&format!("examples/{name}.pudding")), Options::default());
        assert_eq!(verdict(&o, id), expected, "{name}: {id}");
    }
}

#[test]
fn support_rests_on_an_assumption() {
    let m = file("examples/support.pudding");
    let o = run(&m, Options::default());
    let c = claim(&o, "Package.compliant");
    assert_eq!(
        (&c.supports[..], &c.assumptions_relied_on[..]),
        (&["Package.inspected".to_string()][..], &["Package.inspected".to_string()][..])
    );
    assert_eq!(c.vacuity, Some(Vacuity::Applies));
    assert_eq!(o.dependency_checks[0].check.status, Status::Passed);
    for options in [
        Options { no_assumptions: true, ..Options::default() },
        Options { without: vec!["Package.inspected".into()], ..Options::default() },
    ] {
        assert_eq!(verdict(&run(&m, options), "Package.compliant"), "Violated");
    }
}

#[test]
fn a_proof_without_assumptions_is_preferred() {
    let o = plain(
        "
entity Package:
    attribute sealed(self) := opaque \"sealed\"
    ensures assumed := self.sealed()
        :: assumption \"inspected\"
    ensures known := self.sealed()
    requires compliant := self.sealed()
",
    );
    let c = claim(&o, "Package.compliant");
    assert_eq!(c.supports, ["Package.known"]);
    assert!(c.assumptions_relied_on.is_empty());
}

#[test]
fn a_dependency_check_fails_when_another_proof_remains() {
    let text = "
entity Package:
    attribute sealed(self) := opaque \"sealed\"
    ensures one := self.sealed()
    ensures two := self.sealed()
    requires compliant := self.sealed()

checks Package.compliant without Package.one
";
    let o = plain(text);
    assert_eq!(verdict(&o, "Package.compliant"), "Satisfied");
    let check = &o.dependency_checks[0].check;
    assert_eq!(check.status, Status::Failed);
    assert!(check.detail.as_ref().unwrap().contains("Package.two"), "{check:?}");
    // Not proved in the first place.
    let o =
        run(&model(text), Options { without: vec!["Package.one".into(), "Package.two".into()], ..Options::default() });
    assert_eq!(o.dependency_checks[0].check.status, Status::Failed);
}

#[test]
fn ids_that_cannot_be_withdrawn() {
    let m = file("examples/support.pudding");
    for (id, part) in [("Package.compliant", "is a goal"), ("Nope", "no constraint")] {
        let r = pudding_verify::verify(&m, &Options { without: vec![id.into()], ..Options::default() });
        assert!(matches!(&r, Err(VerifyError::Id(text)) if text.contains(part)), "{r:?}");
    }
}

#[test]
fn contradictory_constraints_prove_nothing() {
    let o = plain(
        "
entity Lamp:
    attribute ~lit(self) := opaque \"lit\"
    ensures ~on := self.~lit()
    ensures ~off := !self.~lit()

ensures ~present := for some Lamp(l): true
requires ~dark := for all Lamp(l): !l.~lit()
",
    );
    assert_eq!(o.consistency.status, Status::Failed);
    for id in ["Lamp.on", "Lamp.off", "present"] {
        assert_eq!(verdict(&o, id), "Conflicted");
    }
    assert_eq!(verdict(&o, "dark"), "L-conflict");
}

#[test]
fn a_world_too_large_for_the_search_stays_undecided() {
    let boxes: Vec<String> = (0..4).map(|i| format!("for some Item(a{i}): a{i}.kind{i}()")).collect();
    let mut text = String::from("entity Item:\n");
    for i in 0..4 {
        text += &format!("    attribute kind{i}(self) := opaque \"k\"\n");
    }
    for i in 0..4 {
        for j in i + 1..4 {
            text += &format!("    ensures not{i}{j} := !(self.kind{i}() and self.kind{j}())\n");
        }
    }
    for (i, b) in boxes.iter().enumerate() {
        text += &format!("\nensures ~has{i} := {b}\n");
    }
    // Unknown descendants could be the fourth item, so rule them out.
    text += "\ncloses entity *(Item)\n\nrequires ~lacking := !(for some Item(a): a.kind0())\n";
    let m = model(&text);
    let small = run(&m, Options::default());
    assert_eq!(small.consistency.status, Status::Inconclusive, "{small:#?}");
    assert_eq!(verdict(&small, "lacking"), "L-scope");
    let large = run(&m, Options { scope: 4, ..Options::default() });
    assert_eq!(large.consistency.status, Status::Passed);
    assert_eq!(verdict(&large, "lacking"), "Violated");
}

#[test]
fn a_goal_that_may_change_needs_steps() {
    let o = plain(
        "
entity Lamp:
    attribute ~lit(self) := opaque \"lit\"
    attribute red(self) := opaque \"red\"
    ensures ~start := !self.~lit() if (first or new(self))
    ensures allRed := self.red()
    requires ~dark := !self.~lit()
    requires colored := self.red()
",
    );
    // An undeclared method may light the lamp.
    assert_eq!(verdict(&o, "Lamp.dark"), "Violated");
    assert_eq!(claim(&o, "Lamp.dark").judgments[0].check.status, Status::Passed);
    assert_eq!(verdict(&o, "Lamp.colored"), "Satisfied");
}

#[test]
fn vacuous_goals_are_marked() {
    let o = plain(
        "
entity Lamp:
    attribute red(self) := opaque \"red\"
    attribute bright(self) := opaque \"bright\"
    ensures noneRed := !self.red()
    requires brightIfRed := self.bright() if self.red()
",
    );
    assert_eq!(verdict(&o, "Lamp.brightIfRed"), "Satisfied");
    assert_eq!(claim(&o, "Lamp.brightIfRed").vacuity, Some(Vacuity::Vacuous));
}

#[test]
fn undeclared_descendants_count_unless_sealed() {
    let text = |seal: &str| {
        format!(
            "
abstract entity Shape:
    abstract attribute round(self)

entity Disc(Shape):
    attribute round(self) := true
{seal}
requires ~allRound := for all Shape(s): s.round()
"
        )
    };
    let open = plain(&text(""));
    assert_eq!(verdict(&open, "allRound"), "Violated");
    let sealed = model(&text("\ncloses entity *(Shape)\n\ncloses entity *(Disc)\n"));
    let o = run(&sealed, Options::default());
    assert_eq!(verdict(&o, "allRound"), "Satisfied");
    assert!(!claim(&o, "allRound").supports.is_empty(), "the seal is a support");
    let o = run(&sealed, Options { open_inventories: true, ..Options::default() });
    assert_eq!(verdict(&o, "allRound"), "Violated");
}

#[test]
fn singular_bindings() {
    let at =
        |name: &str| run(&file(&format!("tests/decisions/Q17e-singular-given/{name}.pudding")), Options::default());
    let o = at("established");
    assert_eq!(claim(&o, "Job.owner#given").kind, Kind::Given);
    let c = claim(&o, "Job.ownerActive");
    assert_eq!(verdict(&o, "Job.ownerActive"), "Satisfied");
    assert_eq!(c.dependencies, ["Job.owner#given"]);
    assert_eq!(c.supports, ["Job.owned", "Job.owner#given", "Principal.allActive"]);
    let o = at("unconstrained");
    assert_eq!(verdict(&o, "Job.owner#given"), "Violated");
    assert_eq!(verdict(&o, "Job.ownerActive"), "L-binding");
    assert_eq!(claim(&o, "Job.ownerActive").unestablished, ["Job.owner#given"]);
}

#[test]
fn snapshots() {
    let m = model(OWNED);
    let at = |jobs: &str, principals: &str, rows: &str, complete: bool| {
        let coverage = if complete { "complete" } else { "partial" };
        let text = format!(
            r#"{{"entities": {{"Job": {{"instances": [{jobs}], "coverage": "{coverage}"}},
                "Principal": {{"instances": [{principals}], "coverage": "{coverage}"}}}},
                "relations": {{"Job.ownedBy": {{"true": [{rows}], "false": [], "coverage": "{coverage}"}}}},
                "observed_at": "2026-01-01T00:00:00Z", "provenance": "test"}}"#
        );
        run(&m, Options { world: Some(observed(&m, &text)), ..Options::default() })
    };
    let two = at(r#""j""#, r#""p", "q""#, r#"["j","p"],["j","q"]"#, false);
    assert_eq!(verdict(&two, "Job.oneOwner"), "Violated");
    assert_eq!(claim(&two, "Job.oneOwner").counterexample().unwrap().bindings, [("self".to_string(), "j".to_string())]);
    let one = at(r#""j""#, r#""p""#, r#"["j","p"]"#, false);
    assert_eq!(verdict(&one, "Job.oneOwner"), "L-coverage");
    assert!(claim(&one, "Job.oneOwner").limitation.as_ref().unwrap().text.contains("Job.ownedBy"));
    assert_eq!(verdict(&at(r#""j""#, r#""p""#, r#"["j","p"]"#, true), "Job.oneOwner"), "Satisfied");
    assert_eq!(verdict(&at(r#""j""#, r#""p""#, "", true), "Job.oneOwner"), "Violated");
}

#[test]
fn observations_against_a_constraint() {
    let m = model(
        "
entity Lamp:
    attribute ~lit(self) := opaque \"lit\"
    ensures ~on := self.~lit()
    requires ~shining := self.~lit()
",
    );
    let seen = r#"{"entities": {"Lamp": {"instances": ["a"], "coverage": "partial"}},
        "relations": {"Lamp.lit": {"true": [], "false": [["a"]], "coverage": "partial"}},
        "observed_at": "2026-01-01T00:00:00Z", "provenance": "test"}"#;
    let o = run(&m, Options { world: Some(observed(&m, seen)), ..Options::default() });
    assert_eq!(o.consistency.status, Status::Failed);
    assert_eq!(verdict(&o, "Lamp.on"), "Conflicted");
    // The promise is broken, so it cannot support the goal.
    assert_eq!(verdict(&o, "Lamp.shining"), "Violated");
}

#[test]
fn malformed_observations() {
    let m = model(OWNED);
    let whole = |entities: &str, relations: &str| {
        format!(
            r#"{{"entities": {{{entities}}}, "relations": {{{relations}}}, "observed_at": "2026-01-01T00:00:00Z", "provenance": "t"}}"#
        )
    };
    let job = r#""Job": {"instances": ["j"], "coverage": "partial"}"#;
    for text in [
        "{".to_string(),
        "[]".into(),
        whole(r#""Jib": {"instances": [], "coverage": "partial"}"#, ""),
        whole(r#""Job": {"instances": ["j", "j"], "coverage": "partial"}"#, ""),
        whole(r#""Job": {"instances": ["j"], "coverage": "most"}"#, ""),
        whole(job, r#""Job.nope": {"true": [], "false": [], "coverage": "partial"}"#),
        whole(job, r#""Job.ownedBy": {"true": [["j"]], "false": [], "coverage": "partial"}"#),
        whole(job, r#""Job.ownedBy": {"true": [["j", "ghost"]], "false": [], "coverage": "partial"}"#),
    ] {
        let r = pudding_verify::Observations::parse(&m, &text);
        assert!(r.as_ref().is_err_and(|e| !e.is_empty()), "{text}: {r:?}");
    }
}

#[test]
fn a_start_from_observations() {
    let m = model(OWNED);
    let seen = r#"{"entities": {"Job": {"instances": ["j"], "coverage": "complete"}, "Principal": {"instances": ["p"], "coverage": "complete"}},
        "relations": {"Job.ownedBy": {"true": [["j", "p"]], "false": [], "coverage": "complete"}},
        "observed_at": "2026-01-01T00:00:00Z", "provenance": "test"}"#;
    let o = run(&m, Options { start: Some(observed(&m, seen)), ..Options::default() });
    // The base holds, but a job that is introduced later may have two owners.
    assert_eq!(verdict(&o, "Job.oneOwner"), "Violated");
    assert_eq!(claim(&o, "Job.oneOwner").counterexample().unwrap().steps.len(), 1);
}

#[test]
fn snapshot_witnesses() {
    let m = model(OWNED);
    let w = witness_snapshot(&m, &Options::default(), "Job.oneOwner").unwrap();
    let (world, bindings) = w.found.expect("a job with one owner");
    assert_eq!(bindings[0].0, "self");
    assert_eq!(world.facts.values().filter(|v| **v == Some(true)).count(), 1);
    assert!(witness_snapshot(&m, &Options::default(), "Job.ownedBy").unwrap().found.is_some());
    assert!(witness_snapshot(&m, &Options::default(), "Job.nope").is_err());
    let never = model("entity Lamp:\n    attribute red(self) := opaque \"red\"\n    ensures none := !self.red()\n    attribute glows(self) := self.red()\n");
    let w = witness_snapshot(&never, &Options::default(), "Lamp.glows").unwrap();
    assert!(w.found.is_none() && w.note.unwrap().contains("scope 3"));
}

#[test]
fn evidence_is_attached_to_verdicts() {
    let o = run(&file("examples/deployment.pudding"), Options::default());
    let Some(Verdict::Satisfied(proof)) = &claim(&o, "exposed").verdict else { panic!() };
    assert!(proof.premises().is_empty(), "Web is declared, so no seal is needed");
}

/// The start queries of `check_semantics.py`; the others need steps.
#[test]
fn queue_starts() {
    let at = |name: &str| file(&format!("tests/oracles/check-semantics/{name}.pudding"));
    assert!(witness_snapshot(&at("01-admitted-queue"), &Options::default(), "Queue.admitted").unwrap().found.is_some());
    let o = run(&at("02-queue-base"), Options::default());
    let base = &claim(&o, "Queue.consistent").judgments[0];
    assert_eq!((base.name.as_str(), base.check.status), ("base", Status::Passed));
    assert_eq!(verdict(&run(&at("03-weak-start"), Options::default()), "Queue.consistent"), "Violated");
}

/// Later worlds may have no owner. A constraint that reads the owner says nothing about them, so
/// it must not support a goal there.
#[test]
fn a_binding_known_only_at_the_start_supports_nothing_later() {
    let o = plain(
        "
entity Principal:
    attribute ~active(self) := opaque \"active\"

entity Job:
    attribute ~ownerIs(self, p: Principal) := opaque \"Ownership\"
    given ~owner: some unique Principal(p) where self.~ownerIs(p)

    ensures ~start := (for some unique Principal(p): self.~ownerIs(p)) if (first or new(self))
    ensures ~ownerActive := self.~owner.~active()
    requires ~someActive := for some Principal(p): p.~active()
",
    );
    assert_eq!(verdict(&o, "Job.owner#given"), "L-constraint");
    assert_eq!(verdict(&o, "Job.someActive"), "L-constraint");
}

/// Without a constraint on commits, one operation from outside sets both flags (D57). With one, the
/// proof says that it rests on it.
#[test]
fn a_proof_says_which_commits_it_assumes() {
    let text = "
entity Server:
    attribute ~primary(self) := opaque \"primary\"
    attribute ~draining(self) := opaque \"draining\"
    ensures ~separate := !(enters(self.~primary()) and (enters(self.~draining()) or leaves(self.~draining())))
    requires ~one := !(enters(self.~primary()) and enters(self.~draining()))
    requires ~plain := self.~primary() or !self.~primary()
";
    let m = model(text);
    let o = run(&m, Options::default());
    assert_eq!(verdict(&o, "Server.one"), "Satisfied");
    assert_eq!(claim(&o, "Server.one").transaction_boundaries, ["Server.separate"]);
    assert!(claim(&o, "Server.plain").transaction_boundaries.is_empty());
    let o = run(&m, Options { without: vec!["Server.separate".into()], ..Options::default() });
    assert_eq!(verdict(&o, "Server.one"), "Violated");
}
