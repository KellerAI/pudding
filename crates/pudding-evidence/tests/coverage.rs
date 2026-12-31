//! Requirements, `--require-evidence` and the selected scope.
mod common;
use common::*;
use pudding_evidence::pattern::matches;
use pudding_evidence::*;
use pudding_sema::core::EvidenceCheck;
use pudding_syntax::ast::{CheckKind, ValueKind};

fn args(text: &str) -> Vec<ValueKind> {
    let one = |w: &str| match w {
        "*" => ValueKind::Any,
        "..." => ValueKind::Rest,
        w => w.parse().map_or_else(|_| ValueKind::String(w.into()), ValueKind::Number),
    };
    text.split_whitespace().map(one).collect()
}

#[test]
fn patterns() {
    let shell = |t: &str| EvidenceCheck { kind: CheckKind::Shell, args: args(t) };
    let table = [
        ("check a", "check a", true),
        ("check a", "check b", false),
        ("check a", "check a b", false),
        ("check a b", "check a", false),
        ("check *", "check a", true),
        ("check *", "check", false),
        ("check *", "check a b", false),
        ("check * b", "check a b", true),
        ("check * b", "check a c", false),
        ("check ...", "check", true),
        ("check ...", "check a b c", true),
        ("check * ...", "check", false),
        ("check * ...", "check a", true),
        ("check * ...", "check a b c", true),
        ("* a", "other a", true),
        ("...", "anything at all", true),
        ("check a", "Check a", false),
    ];
    for (pattern, supplied, wanted) in table {
        assert_eq!(matches(&shell(pattern), &shell(supplied)), wanted, "{pattern} / {supplied}");
    }
    let citation = EvidenceCheck { kind: CheckKind::Citation, args: args("f 42 x") };
    assert!(!matches(&shell("..."), &citation));
    assert!(matches(&EvidenceCheck { kind: CheckKind::Citation, args: args("f * ...") }, &citation));
    assert!(!matches(&EvidenceCheck { kind: CheckKind::Citation, args: args("f 41 ...") }, &citation));
}

/// Two abstract ancestors, each with a requirement on the same slot.
fn inherited(evidence: &str) -> Project {
    let p = Project::new(&format!(
        r#"abstract entity Base:
    abstract action put()
        :: requires evidence shell("base", *) or shell("general", ...)

abstract entity Middle(Base):
    override action put():
        changes nothing
        :: requires evidence shell("middle", ...)

entity Disk(Middle):
    override action put():
        changes nothing

{evidence}"#
    ));
    ["base", "middle", "general"].iter().for_each(|n| p.double(n, "exit 0"));
    p
}

#[test]
fn all_inherited_requirements_must_be_met() {
    let note = |checks: &[&str]| checks.iter().map(|c| format!("        :: evidence shell({c})\n")).collect::<String>();
    let cases: &[(&[&str], usize)] = &[
        (&[], 2),
        (&[r#""base", "x""#], 1),
        (&[r#""base""#, r#""middle""#], 1),
        (&[r#""middle", "a", "b""#], 1),
        (&[r#""base", "x""#, r#""middle""#], 0),
        (&[r#""general""#, r#""middle""#], 0),
    ];
    for (checks, unmet) in cases {
        let r = inherited(&note(checks)).check(&trusted());
        let count = r.requirements.iter().filter(|q| q.status == RequirementStatus::Unmet).count();
        assert_eq!(count, *unmet, "{checks:?}: {:#?}", r.requirements);
        assert_eq!(r.accepted, *unmet == 0, "{:?}", r.reasons);
        assert_eq!(r.gaps.iter().filter(|g| g.required && g.id == "Disk.put").count(), *unmet);
    }
}

#[test]
fn a_matching_check_that_fails_does_not_meet_the_requirement() {
    let p = inherited("        :: evidence shell(\"general\")\n        :: evidence shell(\"middle\")\n");
    p.double("middle", "exit 1");
    let r = p.check(&trusted());
    let states: Vec<_> = r.requirements.iter().map(|q| q.status).collect();
    assert!(states.contains(&RequirementStatus::Met) && states.contains(&RequirementStatus::Unpassed), "{states:?}");
    assert!(!r.accepted);
}

#[test]
fn an_assumption_does_not_meet_a_requirement() {
    let p = Project::new(
        r#"entity Q:
    attribute ~e(self) := opaque "E"
    ensures ~full := self.~e()
        :: assumption "Someone checks"
        :: requires evidence shell("check")
"#,
    );
    let r = p.check(&trusted());
    assert!(!r.accepted);
    assert!(r.gaps.iter().any(|g| g.required && g.id == "Q.full"));
}

const CLAIMS: &str = r#"entity Q:
    attribute ~a(self) := opaque "A"
    attribute ~b(self) := opaque "B"
    ensures ~one := self.~a()
        :: evidence shell("check-a")
    ensures ~two := self.~b()
        :: assumption "B holds"
    requires ~direct := self.~a() or self.~b()
        :: evidence shell("check-direct")
    requires ~derived := self.~a()
    requires ~assumed := self.~b()
    requires ~both := self.~a() and self.~b()
    requires ~chained := self.~a() or !self.~b()
"#;

fn supports(list: &[(&str, &[&str])]) -> SupportMap {
    list.iter().map(|(k, v)| (k.to_string(), v.iter().map(|s| s.to_string()).collect::<Vec<_>>().into())).collect()
}

#[test]
fn coverage_comes_from_evidence_and_through_supports() {
    let p = Project::new(CLAIMS);
    p.double("check-a", "exit 0");
    p.double("check-direct", "exit 0");
    let proved = supports(&[
        ("Q.derived", &["Q.one"]),
        ("Q.assumed", &["Q.two"]),
        ("Q.both", &["Q.one", "Q.two"]),
        ("Q.chained", &["Q.derived"]),
    ]);
    let r = p.check_with(&trusted(), &proved);
    assert!(r.accepted, "gaps alone do not matter: {:?}", r.reasons);
    let r = p.check_with(&EvidenceOptions { require_evidence: true, ..trusted() }, &proved);
    let gaps: Vec<_> = r.gaps.iter().map(|g| (g.id.as_str(), g.detail.as_str())).collect();
    assert_eq!(
        gaps,
        [
            ("Q.two", "an assumption supplies no evidence"),
            ("Q.assumed", "rests on Q.two without evidence"),
            ("Q.both", "rests on Q.two without evidence"),
        ]
    );
    assert!(!r.accepted);
    // A check that fails withdraws the coverage of everything built on it.
    p.double("check-a", "exit 1");
    let r = p.check_with(&EvidenceOptions { require_evidence: true, ..trusted() }, &proved);
    let gaps: Vec<_> = r.gaps.iter().map(|g| g.id.as_str()).collect();
    assert_eq!(gaps, ["Q.one", "Q.two", "Q.derived", "Q.assumed", "Q.both", "Q.chained"]);
}

#[test]
fn claims_that_support_each_other_stay_uncovered() {
    let p = Project::new(CLAIMS);
    p.double("check-a", "exit 0");
    p.double("check-direct", "exit 0");
    let circular = supports(&[("Q.derived", &["Q.chained"]), ("Q.chained", &["Q.derived"]), ("Q.one", &["Q.one"])]);
    let r = p.check_with(&EvidenceOptions { require_evidence: true, ..trusted() }, &circular);
    for id in ["Q.derived", "Q.chained"] {
        assert!(r.gaps.iter().any(|g| g.id == id));
    }
}

#[test]
fn inventories_need_exhaustive_evidence_only_when_coverage_is_required() {
    let p = Project::new(&example("queue-inventory.pudding"));
    p.double("verify-writers", EXHAUSTIVE);
    let strict = EvidenceOptions { require_evidence: true, ..trusted() };
    assert!(p.check(&strict).accepted);
    // The checker's word counts, whatever the annotation asks for.
    p.write("main.pudding", example("queue-inventory.pudding").replace("exhaustive ", ""));
    assert!(p.check(&strict).accepted);
    p.double("verify-writers", "exit 0");
    let r = p.check(&strict);
    assert!(!r.accepted && r.gaps[0].detail.contains("sampled"));
    assert!(p.check(&trusted()).accepted);
    p.write("main.pudding", example("queue-both.pudding"));
    let r = p.check(&trusted());
    assert!(r.accepted && r.gaps.iter().any(|g| g.id == "Queue#closed[1]" && !g.required));
}

/// A seal, with a check that asks for no particular coverage.
const SEALED: &str = r#"entity Box:
    closes action *
        :: evidence shell("count")
    action touch():
        changes nothing
            :: evidence shell("count")
"#;

#[test]
fn a_seal_needs_exhaustive_evidence_when_coverage_is_required() {
    let p = Project::new(SEALED);
    let strict = EvidenceOptions { require_evidence: true, ..trusted() };
    for (coverage, accepted) in [("sampled", false), ("exhaustive", true)] {
        p.double(
            "count",
            &format!(r#"echo '{{"version":2,"status":"pass","coverage":"{coverage}"}}' > "$PUDDING_RESULT""#),
        );
        assert!(p.check(&trusted()).accepted);
        let r = p.check(&strict);
        assert_eq!(r.accepted, accepted, "{coverage}: {:?}", r.reasons);
        let gaps: Vec<&str> = r.gaps.iter().map(|g| g.detail.as_str()).collect();
        let wanted: &[&str] = if accepted { &[] } else { &["sampled evidence cannot show that the list is complete"] };
        assert_eq!(gaps, wanted);
    }
}

const FINAL: &str = r#"final entity Box:
    action touch():
        changes nothing
            :: evidence shell("count")
    :: evidence shell("count")
"#;

#[test]
fn finality_is_a_premise_with_the_evidence_of_the_header() {
    let p = Project::new(FINAL);
    for (coverage, accepted) in [("sampled", false), ("exhaustive", true)] {
        p.double(
            "count",
            &format!(r#"echo '{{"version":2,"status":"pass","coverage":"{coverage}"}}' > "$PUDDING_RESULT""#),
        );
        let r = p.check(&strict());
        assert_eq!(r.accepted, accepted, "{coverage}: {:?}", r.reasons);
        assert_eq!(gap(&r, "Box#final"), (!accepted).then_some("sampled evidence cannot show that nothing extends it"));
    }
    // The header is what the check spoke about.
    p.write("main.pudding", FINAL.replace("final ", ""));
    let r = p.check(&EvidenceOptions::default());
    assert_eq!(receipt_of(&r, "Box").status, ReceiptStatus::Stale);
}

fn strict() -> EvidenceOptions {
    EvidenceOptions { require_evidence: true, ..trusted() }
}

fn gap<'a>(r: &'a EvidenceReport, id: &str) -> Option<&'a str> {
    r.gaps.iter().find(|g| g.id == id).map(|g| g.detail.as_str())
}

fn via<'a>(r: &'a EvidenceReport, id: &str) -> Option<String> {
    r.covered.iter().find(|c| c.id == id).map(Covered::text)
}

#[test]
fn a_proof_without_premises_is_not_a_missing_proof() {
    let p = Project::new(CLAIMS);
    p.double("check-a", "exit 0");
    p.double("check-direct", "exit 0");
    let r = p.check_with(&strict(), &supports(&[("Q.chained", &[]), ("Q.derived", &["Q.one"])]));
    assert_eq!(via(&r, "Q.chained").unwrap(), "proved without external premises");
    assert_eq!(via(&r, "Q.derived").unwrap(), "covered via Q.one");
    // One with a check of its own needs no proof to stand for it.
    assert_eq!((via(&r, "Q.direct"), gap(&r, "Q.direct")), (None, None));
    assert!(gap(&r, "Q.both").unwrap().contains("no proof is known"));
}

#[test]
fn one_covered_proof_is_enough() {
    let p = Project::new(CLAIMS);
    p.double("check-a", "exit 0");
    p.double("check-direct", "exit 0");
    let proofs = |list: &[&[&str]]| Proofs {
        verified: list.iter().map(|p| p.iter().map(|s| s.to_string()).collect()).collect(),
        others: Others::NotSearched,
    };
    // Two proofs, each with an uncovered premise, do not add up to a covered one.
    let mut known = SupportMap::from([
        ("Q.both".to_string(), proofs(&[&["Q.one", "Q.two"], &["Q.two"]])),
        ("Q.derived".to_string(), proofs(&[&["Q.two"], &["Q.one"]])),
    ]);
    let r = p.check_with(&strict(), &known);
    assert_eq!(via(&r, "Q.derived").unwrap(), "covered via Q.one");
    assert_eq!(gap(&r, "Q.both").unwrap(), "rests on Q.two without evidence; another proof rests on Q.two");
    // The premise that the other proof does without still wants its own evidence.
    assert_eq!(gap(&r, "Q.two").unwrap(), "an assumption supplies no evidence");
    // A cycle beside a proof is no proof, and does not spoil one.
    known.insert("Q.chained".into(), proofs(&[&["Q.chained"], &["Q.derived"]]));
    assert_eq!(via(&p.check_with(&strict(), &known), "Q.chained").unwrap(), "covered via Q.derived");
}

/// `answer` gets the premises withdrawn. Also returns what was asked.
fn searched(
    p: &Project,
    options: &EvidenceOptions,
    known: &SupportMap,
    answer: impl Fn(&[String]) -> Retry,
    goal: &str,
) -> (EvidenceReport, Vec<Vec<String>>) {
    let asked = std::cell::RefCell::new(vec![]);
    let search = |without: &[String]| {
        asked.borrow_mut().push(without.to_vec());
        std::collections::BTreeMap::from([(goal.to_string(), answer(without))])
    };
    let a = p.analysis();
    let m = a.model.as_ref().unwrap();
    let r = evaluate_searching(m, &a.sources, options, known, &p.runner(), Some(&search));
    let asked = asked.into_inner();
    (r, asked)
}

#[test]
fn another_proof_is_looked_for_when_a_premise_lacks_support() {
    let p = Project::new(CLAIMS);
    p.double("check-a", "exit 0");
    p.double("check-direct", "exit 0");
    let known = supports(&[("Q.derived", &["Q.two"])]);
    let proof = |_: &[String]| Retry::Proof(vec!["Q.one".into()]);
    // Only if coverage is required.
    assert!(searched(&p, &trusted(), &known, proof, "Q.derived").1.is_empty());

    let (r, asked) = searched(&p, &strict(), &known, proof, "Q.derived");
    assert_eq!(asked, [["Q.two"]]);
    assert_eq!(via(&r, "Q.derived").unwrap(), "covered via Q.one");
    // Q.two is in the selection for its own sake.
    assert!(!r.accepted && gap(&r, "Q.two").is_some());

    // Selected alone, the goal needs only the proof that counts, and brings its evidence.
    let alone = EvidenceOptions { scope: vec!["Q.derived".into()], ..strict() };
    let (r, _) = searched(&p, &alone, &known, proof, "Q.derived");
    assert!(r.accepted, "{:?}", r.reasons);
    assert_eq!(r.items.iter().map(|i| i.id.as_str()).collect::<Vec<_>>(), ["Q.one"]);

    // The premise of the other proof has a check, and it fails: ask again without that one too.
    p.double("check-a", "exit 1");
    let pure = |without: &[String]| Retry::Proof(if without.len() == 1 { vec!["Q.one".into()] } else { vec![] });
    let (r, asked) = searched(&p, &alone, &known, pure, "Q.derived");
    assert_eq!(asked, [vec!["Q.two"], vec!["Q.one", "Q.two"]]);
    assert_eq!(via(&r, "Q.derived").unwrap(), "proved without external premises");
    // A failed check that was supplied is never waived.
    assert_eq!(r.reasons, ["evidence for Q.one is failed"]);

    let refuted = searched(&p, &alone, &known, |_| Retry::NoProof, "Q.derived").0;
    assert!(gap(&refuted, "Q.derived").unwrap().contains("refuted once"), "{:?}", refuted.gaps);
    let open = searched(&p, &alone, &known, |_| Retry::Unresolved("timeout".into()), "Q.derived").0;
    assert!(gap(&open, "Q.derived").unwrap().ends_with("unresolved whether it can be proved without: timeout"));
    assert!(!refuted.accepted && !open.accepted);
}

#[test]
fn another_proof_waives_no_explicit_requirement() {
    let source =
        CLAIMS.replace("        :: assumption \"B holds\"\n", "        :: requires evidence shell(\"check-b\")\n");
    let p = Project::new(&source);
    p.double("check-a", "exit 0");
    let known = supports(&[("Q.derived", &["Q.two"])]);
    let alone = EvidenceOptions { scope: vec!["Q.derived".into()], ..strict() };
    let proof = |_: &[String]| Retry::Proof(vec!["Q.one".into()]);
    let (r, _) = searched(&p, &alone, &known, proof, "Q.derived");
    assert!(via(&r, "Q.derived").is_some() && !r.accepted);
    assert!(r.gaps.iter().any(|g| g.required && g.id == "Q.two"), "{:?}", r.gaps);
}

#[test]
fn a_citation_is_no_coverage() {
    let p = Project::new("entity Q:\n    attribute ~e(self) := opaque \"E\"\n    ensures ~x := self.~e()\n        :: evidence citation(\"n\", 1, \"t\")\n");
    p.write("n", "text");
    let r = p.check(&EvidenceOptions { require_evidence: true, ..trusted() });
    assert_eq!(statuses(&r), [Status::Passed]);
    assert!(!r.accepted && r.gaps[0].detail.contains("citation"));
}

/// D90: a citation meets a requirement that asks for one, and no other purpose.
#[test]
fn a_citation_meets_a_matching_requirement() {
    let source = |line: &str| {
        format!("entity Lamp:\n    attribute ~lit(self) := opaque \"Lit\"\n    ensures ~on := self.~lit()\n        :: requires evidence citation(\"lamp.py\", {line}, ...)\n        :: evidence citation(\"lamp.py\", 1, \"lit = True\")\n")
    };
    let p = Project::new(&source("*"));
    p.write("lamp.py", "# lit = True\n");
    // No trust is needed.
    let r = p.check(&EvidenceOptions::default());
    assert!(r.accepted, "{:?}", r.reasons);
    assert_eq!((r.items[0].requested, r.items[0].coverage), (None, None));
    let r = p.check(&EvidenceOptions { require_evidence: true, ..Default::default() });
    assert!(!r.accepted && r.requirements[0].status == RequirementStatus::Met);
    p.write("main.pudding", source("2"));
    let r = p.check(&EvidenceOptions::default());
    assert!(!r.accepted && r.requirements[0].status == RequirementStatus::Unmet);
}

#[test]
fn evidence_on_a_singular_given_covers_its_goal() {
    let p = Project::new(
        r#"entity Principal:
    pass

entity Job:
    attribute ~ownerIs(self, p: Principal) := opaque "Ownership"
    given ~owner: some unique Principal(p) where self.~ownerIs(p)
        :: evidence shell("check-owner", "jobs")
"#,
    );
    p.double("check-owner", "exit 0");
    let r = p.check(&EvidenceOptions { require_evidence: true, ..trusted() });
    assert!(r.accepted, "{:?}", r.reasons);
}

#[test]
fn a_selection_takes_in_what_the_claim_needs() {
    let p = Project::new(CLAIMS);
    p.double("check-a", "touch a-ran");
    p.double("check-direct", "touch direct-ran");
    let scope = |id: &str| EvidenceOptions { scope: vec![id.into()], ..trusted() };
    let r = p.check_with(&scope("Q.derived"), &supports(&[("Q.derived", &["Q.one"])]));
    let ids: Vec<_> = r.items.iter().map(|i| i.id.as_str()).collect();
    assert_eq!(ids, ["Q.one"]);
    assert!(p.exists("a-ran") && !p.exists("direct-ran"));
    assert!(r.gaps.iter().all(|g| g.id != "Q.assumed"));
    assert_eq!(p.check(&scope("Q")).items.len(), 2);
    let r = p.check(&scope("Q.missing"));
    assert!(!r.accepted && r.reasons[0].contains("Q.missing"));
}

#[test]
fn definitions_belong_to_the_selection() {
    let p = Project::new(&example("evidence.pudding"));
    let r = p.check(&EvidenceOptions { scope: vec!["Directory.listed".into()], ..Default::default() });
    let ids: Vec<_> = r.items.iter().map(|i| i.id.as_str()).collect();
    assert!(ids.contains(&"Catalog.listed") && !ids.contains(&"Catalog.lookup"), "{ids:?}");
    assert_eq!(r.requirements.len(), 1);
}

#[test]
fn require_evidence_conflicts_with_offline() {
    let p = Project::new(CLAIMS);
    let r = p.check(&EvidenceOptions { require_evidence: true, offline: true, ..trusted() });
    assert!(!r.accepted && r.reasons.iter().any(|x| x.contains("--require-evidence")));
}

const CHANGES: &str = r#"final entity Box:
    attribute ~shut(self) := opaque "Shut"
        :: evidence shell("count")
    ensures ~start := self.~shut() if (first or new(self))
        :: evidence shell("count")
    requires ~stays := self.~shut()
    closed * changes self.~shut():
        pass
        :: evidence exhaustive shell("count")
    :: evidence exhaustive shell("count")
"#;

/// The proof names who may change a fact, so that list is a premise like any other (D73, D91).
#[test]
fn a_list_of_changes_is_a_premise() {
    let p = Project::new(CHANGES);
    for (coverage, accepted) in [("sampled", false), ("exhaustive", true)] {
        p.double(
            "count",
            &format!(r#"echo '{{"version":2,"status":"pass","coverage":"{coverage}"}}' > "$PUDDING_RESULT""#),
        );
        let r = p.check(&strict());
        assert_eq!(gap(&r, "Box#closed[1]").is_none(), accepted, "{coverage}: {:?}", r.reasons);
    }
}

/// A binding is a choice of the design. It needs no evidence, and receipts belong to it (D79).
#[test]
fn a_binding_needs_no_evidence_and_receipts_belong_to_it() {
    let source = |by: &str| {
        format!(
            r#"uses {by} as Worker
abstract entity Worker:
    abstract attribute licensed(self)
entity Human(Worker):
    attribute licensed(self) := true
entity Dog(Worker):
    attribute licensed(self) := true
requires ~licensed := for all Worker(w): w.licensed()
    :: evidence shell("look")
"#
        )
    };
    let p = Project::new(&source("Human"));
    p.double("look", r#"echo '{"version":2,"status":"pass","coverage":"sampled"}' > "$PUDDING_RESULT""#);
    let r = p.check(&strict());
    assert!(r.accepted, "{:?}", r.reasons);
    p.write("main.pudding", &source("Dog"));
    let r = p.check(&EvidenceOptions::default());
    assert!(r.items.iter().all(|i| i.status != Status::Passed), "{:?}", r.items);
}
