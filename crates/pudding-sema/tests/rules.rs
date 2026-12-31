//! One rejected source per rule, and what the diagnostics say.

use pudding_sema::{analyze_in, analyze_sources, codes, Analysis, MemoryFs};
use std::path::Path;

fn one(source: &str) -> Analysis {
    analyze_sources(&[("/m/main.pudding", source)], "/m/main.pudding", None)
}

fn found(a: &Analysis) -> Vec<String> {
    a.diagnostics.iter().map(|d| format!("{}: {}", d.code, d.message)).collect()
}

/// Shared declarations, so that each case shows only what matters.
const DOOR: &str = r#"
closed enum Color: Red, Blue
entity Door:
    attribute ~open(self) := opaque "Open"
    attribute sealed(self) := opaque "Sealed"
    attribute ~near(self, d: Door) := opaque "Near"
    action shut():
        changes only self.~open()
    action peer(d: Door) returns Door:
        ensures result = d
"#;

/// Cases of the form `(code, source after the prelude)`.
const REJECTED: &[(&str, &str)] = &[
    // A rule in a method speaks for that method. `self` is the whole model, with its unlisted methods.
    ("E3002", "model N:\n    action n():\n        blocks self invokes Door"),
    // Names, activation, roles, inheritance.
    (codes::DUPLICATE_NAME, "entity A:\n    pass\nentity A:\n    pass"),
    (codes::UNRESOLVED_NAME, "requires ~p := for all Door(d): d.~wide()"),
    (codes::UNRESOLVED_NAME, "requires ~p := for all Gate(d): d.~open()"),
    (codes::WRONG_KIND, "model M:\n    pass\nrequires ~p := for all M(d): true"),
    (codes::WRONG_KIND, "model M:\n    includes Door"),
    (codes::INCLUSION_CYCLE, "model A:\n    includes B\nmodel B:\n    includes A"),
    (codes::SHADOWING, "requires ~p := for all Door(d): for all Door(d): d.~open()"),
    (codes::SHADOWING, "entity E:\n    action m(Door: Color):\n        pass"),
    (codes::ROLE_CONFLICT, "abstract entity R:\n    pass\nentity A(R):\n    pass\nentity B(R):\n    pass\nuses A as R\nuses B as R"),
    (codes::ROLE_UNRESOLVED, "abstract entity R:\n    pass\nentity A(R):\n    pass\nentity B(R):\n    pass\nrequires implementation R"),
    (codes::ROLE_UNRESOLVED, "abstract entity R:\n    pass\nrequires implementation R"),
    (codes::ROLE_INCOMPATIBLE, "abstract entity R:\n    pass\nuses Door as R"),
    (codes::ROLE_CYCLE, "abstract entity R:\n    pass\nabstract entity S(R):\n    pass\nuses S as R"),
    (codes::INHERITANCE_CYCLE, "entity A(B):\n    pass\nentity B(A):\n    pass"),
    (codes::WRONG_KIND, "entity A(Color):\n    pass"),
    (codes::INVALID_PARENT, "finite entity F(Door):\n    pass"),
    (codes::MISSING_REALIZATION, "abstract entity R:\n    abstract attribute ~a(self)\nentity A(R):\n    pass"),
    (codes::MISSING_REALIZATION, "abstract entity R:\n    abstract action m()\nentity A(R):\n    pass"),
    (codes::SLOT_MISMATCH, "abstract entity R:\n    abstract attribute ~a(self)\nentity A(R):\n    attribute a(self) := opaque \"A\""),
    (codes::SLOT_MISMATCH, "abstract entity R:\n    abstract attribute ~a(self, c: Color)\nentity A(R):\n    attribute ~a(self, d: Door) := opaque \"A\""),
    (codes::SLOT_MISMATCH, "abstract entity R:\n    abstract action m()\nentity A(R):\n    private override action m():\n        pass"),
    (codes::SLOT_MISMATCH, "abstract entity R:\n    abstract action m(c: Color)\nentity A(R):\n    override action m(d: Door):\n        pass"),
    (codes::REDEFINITION, "entity A(Door):\n    attribute ~open(self) := opaque \"Again\""),
    (codes::OVERRIDE, "entity A(Door):\n    action shut():\n        pass"),
    (codes::OVERRIDE, "entity A:\n    override action shut():\n        pass"),
    (codes::SEAL_VIOLATED, "entity A:\n    closes action *\nentity B(A):\n    action more():\n        pass"),
    (codes::SEAL_VIOLATED, "entity A:\n    closed action *:\n        action a():\n            pass\n    action b():\n        pass"),
    (codes::DEFINITION_CYCLE, "entity A:\n    attribute a(self) := self.b()\n    attribute b(self) := !self.a()"),
    (codes::DEFINITION_CYCLE, "entity A:\n    state ~S(self) where self.~g.~S():\n        pass\n    given ~g: some unique A(x) where x.~S()"),
    // Placement and form.
    (codes::MISPLACED, "state ~S(d: Door):\n    pass"),
    (codes::ABSTRACT_OWNER, "entity A:\n    abstract attribute ~a(self)"),
    (codes::ATTRIBUTE_FORM, "entity A:\n    attribute a(self)"),
    (codes::ATTRIBUTE_FORM, "abstract entity A:\n    abstract attribute a(self) := true"),
    (codes::METHOD_BODY, "entity A:\n    action m()"),
    (codes::RECEIVER_PARAMETER, "entity A:\n    attribute a(self, self) := true"),
    (codes::UNNAMED_CLAIM, "requires some Door"),
    (codes::ACCESS_MODIFIER, "entity A:\n    private given static ~g: all Door(d) where d.~open()"),
    (codes::STATIC_MODIFIER, "model M:\n    static action m():\n        pass"),
    (codes::SET_PARAMETER, "entity A:\n    attribute a(self, s: Set[Door]) := true"),
    (codes::EVIDENCE_FORM, "entity A:\n    pass\n    :: evidence shell(\"x\", *)"),
    (codes::EVIDENCE_FORM, "entity A:\n    pass\n    :: evidence exhaustive citation(\"x\", 1, \"y\")"),
    (codes::INVENTORY_ROW, "entity A:\n    attribute ~a(self) := opaque \"A\"\n    closed * changes A.~a():\n        A.m changes Door.~open()\n    action m():\n        pass"),
    // Formulas.
    (codes::TYPE_MISMATCH, "requires ~p := for all Door(d): d = Color.Red"),
    (codes::TYPE_MISMATCH, "requires ~p := for all Door(d): d.~near(Color.Red)"),
    (codes::NOT_BOOLEAN, "requires ~p := for all Door(d): d"),
    (codes::ARGUMENT_COUNT, "requires ~p := for all Door(d): d.~near()"),
    (codes::ARGUMENT_LIST, "requires ~p := for all Door(d): d.~open"),
    (codes::MARKER, "requires ~p := for all Door(d): d.open()"),
    (codes::NOT_A_VALUE, "requires ~p := for all Door(d): d.shut()"),
    (codes::NO_RECEIVER, "requires ~p := self.~open()"),
    (codes::NO_RECEIVER, "requires ~p := Door.~open()"),
    (codes::RESULT_UNAVAILABLE, "entity A:\n    action m():\n        ensures result = self"),
    (codes::BINDER, "entity A:\n    requires p := for some self: true"),
    (codes::RETURN_CLAUSE, "entity A:\n    action m():\n        returns some d: Door where d.~open()"),
    (codes::RETURN_CLAUSE, "entity A:\n    action m() returns Color:\n        returns some d: Door where d.~open()"),
    (codes::BINDING, "entity A:\n    action m(d: Door):\n        binds x: invokes d.shut()"),
    (codes::CALL_TARGET, "entity A:\n    action m(d: Door):\n        invokes Door.shut()"),
    (codes::CALL_TARGET, "entity A:\n    action m(d: Door):\n        never invokes d.~open"),
    (codes::FRAME_TARGET, "entity A:\n    action m():\n        changes only new(result)"),
    (codes::FRAME_TARGET, "entity A:\n    attribute ~both(self) := for all Door(d): d.~open()\n    action m():\n        changes only self.~both()"),
    (codes::OUTSIDE_AMONG, "entity A:\n    action m(d: Door, e: Door):\n        invokes only d.shut among e.*"),
    (codes::BINDING_CYCLE, "entity A:\n    action m(d: Door):\n        binds x: invokes d.peer(y)\n        binds y: invokes d.peer(x)"),
    (codes::CALL_CYCLE, "entity A:\n    action m():\n        invokes self.n()\n    action n():\n        invokes self.m()"),
    (codes::GIVEN_SCOPE, "entity A:\n    given ~g: some unique Door(d) where d.~open()\nentity B(A):\n    requires ~p := self.~g.~open()"),
    (codes::LATE_VALUE, "entity A:\n    action m(d: Door):\n        binds x: invokes d.peer(d)\n        never invokes x.shut"),
    // Time.
    (codes::MISSING_MARKER, "requires p := some Door"),
    (codes::EXTRA_MARKER, "requires ~p := true"),
    (codes::NO_CHANGE, "requires ~p := for all Door(d): enters(d.sealed())"),
    (codes::UNANCHORED, "effect E(d: Door)\nrequires p := for all event e of E(d): d.~open()"),
    (codes::BOUNDARY_NOT_ALLOWED, "entity A:\n    state ~S(self) where new(self):\n        pass"),
    (codes::BOUNDARY_NOT_ALLOWED, "entity A:\n    attribute ~fresh(self) := new(self)\n    state ~S(self) where self.~fresh():\n        pass"),
    (codes::BOUNDARY_NOT_ALLOWED, "entity A:\n    action m():\n        ensures some Door if first"),
    (codes::BEHAVIOR_NOT_ALLOWED, "entity A:\n    action m(d: Door):\n        rejects if reachable d.~open()"),
    (codes::BEHAVIOR_NOT_ALLOWED, "ensures p := always some Door"),
    (codes::NESTED_OBSERVATION, "requires ~p := for all Door(d): old(old(d.~open()))"),
    (codes::NESTED_OBSERVATION, "requires p := always (reachable some Door)"),
    (codes::ENTRY_READ, "entity A:\n    action m() returns Door:\n        ensures old(result.~open())"),
    (codes::ENTRY_READ, "entity A:\n    action m(d: Door):\n        binds x: invokes d.peer(d)\n        rejects if x.~open()"),
    // Policy.
    (codes::INVALID_ISSUER, "private entity A:\n    pass\npermits * creates A"),
    (codes::INVALID_ISSUER, "entity A:\n    private action m():\n        pass\nentity B:\n    permits self invokes A.m"),
    (codes::INVALID_ISSUER, "entity A:\n    private action a():\n        pass\nentity B(A):\n    permits self invokes self.a"),
    (codes::THIRD_PARTY_BLOCK, "entity A:\n    pass\nentity B:\n    blocks A invokes Door"),
    (codes::TREE_FORM, "entity A:\n    action m():\n        permits tree invokes Door"),
    (codes::TREE_FORM, "entity A:\n    blocks tree invokes Door"),
    (codes::POLICY_TARGET, "permits * creates Door.shut"),
    (codes::POLICY_TARGET, "abstract entity A:\n    abstract attribute ~a(self)\n    closed * changes A.~a():\n        pass"),
    (codes::POLICY_TARGET, "entity A:\n    attribute ~a(self) := for all Door(d): d.~open()\n    closed * changes A.~a():\n        pass"),
    (codes::GATE_KIND, "permits * invokes Door.shut at Door.~open"),
    (codes::GIVEN_POLICY, "entity A:\n    given ~g: some unique Door(d) where d.~open()\n    permits * invokes self.~g"),
    (codes::GATE_NOT_ON_PATH, "entity A:\n    pass\npermits * invokes Door.shut at A"),
    // The same rules in less obvious places.
    (codes::TYPE_MISMATCH, "abstract entity K:\n    pass\nentity K1(K):\n    pass\nentity K2(K):\n    pass\nabstract entity S:\n    abstract action put(k: K):\n        pass\nentity S1(S):\n    uses K1 as K\n    override action put(k: K):\n        pass\nentity A:\n    action m(s: S, k: K2):\n        invokes s.put(k)"),
    (codes::INVALID_ISSUER, "entity A:\n    private action m():\n        permits Door invokes self.m"),
    (codes::ROLE_CONFLICT, "abstract entity R:\n    pass\nentity C1(R):\n    pass\nentity C2(R):\n    pass\nmodel M:\n    uses C1 as R\n    model N:\n        uses C2 as R"),
    (codes::GATE_NOT_ON_PATH, "abstract entity X:\n    abstract action c():\n        pass\nentity Y(X):\n    override action c():\n        pass\npermits * invokes X.c at X"),
    (codes::BOUNDARY_NOT_ALLOWED, "entity A:\n    action m() returns Color:\n        returns some x: Color where x = Color.Red if old(some Door)"),
    (codes::ENTRY_READ, "entity A:\n    action m() returns Door:\n        ensures enters(result.~open())"),
    (codes::CALL_CYCLE, "entity A:\n    action m():\n        invokes self.n() otherwise self.m()\n    action n():\n        pass"),
    (codes::BINDING, "entity A:\n    action m(d: Door):\n        binds x: invokes d.peer(d)\n        binds x: invokes d.peer(d)"),
];

/// Sources close to the rejected ones that are fine.
const ACCEPTED: &[&str] = &[
    "entity A:\n    private action m():\n        pass\n    permits Door invokes self.m",
    "entity A:\n    attribute ~has(self, d: Door) := opaque \"H\"\n    given ~g: some unique Door(d) where self.~has(d)\n    action m():\n        ensures self.~g.~open()\n    state ~S(self) where self.~g.~open():\n        pass",
    "model M:\n    attribute ~p() := opaque \"P\"\n    action m():\n        changes only self.~p()\n        ensures ~p() and self.~p()\n    closed * changes ~p():\n        self.m changes ~p()",
    "entity A:\n    action m(d: Door):\n        invokes d.shut() while old(d.~open())\n        ensures enters(d.~open())",
    "entity A:\n    action m(d: Door):\n        binds x: invokes d.peer(d)\n        rejects if x = d",
    "entity A:\n    attribute k(self) := true\n    requires static ~p := for some self: self.k()",
    "entity A:\n    action m(s: Set[Door]) returns Set[Door]:\n        ensures result = s",
    "model M:\n    action m():\n        pass\nmodel N:\n    action n():\n        blocks tree invokes Door.*\n        blocks tree creates Door\n        blocks N.n invokes Door\n    blocks M invokes self",
    "model N:\n    permits (* except Door) invokes self",
    "model M:\n    guarded model A:\n        action a():\n            pass\n    permits * invokes M.A.* at M.A",
    "abstract entity R:\n    pass\nentity C1(R):\n    pass\nmodel M:\n    uses C1 as R\n    model N:\n        uses C1 as R",
    "requires p := for all action m in Door: m invokes Door.*",
    "requires ~p := empty if first",
    "requires ~r := some Door\nensures ~s := some Door\nchecks r without s",
    "entity A:\n    attribute ~has(self, d: Door) := opaque \"H\"\n    closed * changes self.~has(*):\n        pass",
];

#[test]
fn neighbors_of_rejected_sources_are_accepted() {
    for source in ACCEPTED {
        let a = one(&format!("{DOOR}\n{source}\n"));
        // An insider needs no grant, so naming one is valid and earns a warning (D49).
        let wanted: &[&str] = &[];
        let codes: Vec<_> = a.diagnostics.iter().map(|d| d.code).collect();
        assert!(codes == wanted && a.model.is_some(), "{source}\n{:?}", found(&a));
    }
}

#[test]
fn each_rule_rejects() {
    let base = one(DOOR);
    assert!(base.model.is_some(), "{:?}", found(&base));
    let mut problems = vec![];
    for (code, source) in REJECTED {
        let a = one(&format!("{DOOR}\n{source}\n"));
        if !a.has_errors() || a.errors().any(|d| d.code != *code) || a.model.is_some() {
            problems.push(format!("{code} expected for\n{source}\n  found {:#?}", found(&a)));
        }
    }
    assert!(problems.is_empty(), "{} problems:\n{}", problems.len(), problems.join("\n\n"));
}

#[test]
fn each_warning_is_given_and_does_not_reject() {
    let cases = [
        (codes::DORMANT_PATTERN, Some("M"), "model M:\n    permits N invokes self\nmodel N:\n    pass"),
        (codes::NEVER_NEW, None, "entity A:\n    action m():\n        requires some Door if new(self)"),
        (
            codes::PARTIAL_GRANT,
            None,
            "model M:\n    entity A:\n        private action m():\n            pass\n    permits * invokes M.*",
        ),
        (codes::ASSUMPTION_TARGET, None, "requires ~p := some Door\n    :: assumption \"No\""),
    ];
    for (code, root, source) in cases {
        let text = format!("{DOOR}\n{source}\n");
        let a = analyze_sources(&[("/m/main.pudding", &text)], "/m/main.pudding", root);
        assert!(a.diagnostics.iter().any(|d| d.code == code), "{code} for {source}: {:?}", found(&a));
        assert!(a.model.is_some(), "{source}: {:?}", found(&a));
    }
}

fn files(files: &[(&str, &str)], root: Option<&str>) -> Analysis {
    analyze_sources(files, "/m/main.pudding", root)
}

fn has(a: &Analysis, code: &str) {
    assert!(a.errors().any(|d| d.code == code), "{code} expected, found {:?}", found(a));
    assert!(a.model.is_none());
}

#[test]
fn loading_errors() {
    has(&files(&[], None), codes::ENTRY_UNREADABLE);
    has(&files(&[("/m/main.pudding", "imports gone\n")], None), codes::IMPORT_UNREADABLE);
    let two = [
        ("/m/main.pudding", "imports a as x\nimports b as x\n"),
        ("/m/a.pudding", "entity A:\n    pass\n"),
        ("/m/b.pudding", "entity B:\n    pass\n"),
    ];
    has(&files(&two, None), codes::IMPORT_COLLISION);
    has(&files(&[("/m/main.pudding", "entity A:\n    pass\n")], Some("Nope")), codes::ROOT_NOT_FOUND);
}

#[test]
fn wildcard_collisions_count_even_if_unused() {
    let same = "entity Same:\n    pass\n";
    has(
        &files(
            &[("/m/main.pudding", "imports a as *\nimports b as *\n"), ("/m/a.pudding", same), ("/m/b.pudding", same)],
            None,
        ),
        codes::IMPORT_COLLISION,
    );
}

#[test]
fn imports_may_not_leave_the_module_root() {
    let mut fs =
        MemoryFs::new([("/m/main.pudding", "imports out\n"), ("/secret/out.pudding", "entity A:\n    pass\n")]);
    fs.link("/m/out.pudding", "/secret/out.pudding");
    has(&analyze_in(&fs, Path::new("/m/main.pudding"), None), codes::PATH_ESCAPE);
}

#[test]
fn files_may_import_each_other_and_load_once() {
    let a = files(
        &[
            ("/m/main.pudding", "imports lib as l\nmodel Root:\n    includes l.Lib\n"),
            ("/m/lib.pudding", "imports main as back\nmodel Lib:\n    pass\n"),
        ],
        Some("Root"),
    );
    assert!(a.model.is_some(), "{:?}", found(&a));
    assert_eq!(a.sources.len(), 2);
}

#[test]
fn inactive_declarations_cannot_be_used_in_formulas() {
    let source = "model M:\n    requires ~p := some N.E\nmodel N:\n    entity E:\n        pass\n";
    has(&files(&[("/m/main.pudding", source)], Some("M")), codes::INACTIVE_REFERENCE);
}

#[test]
fn nothing_extends_a_final_entity() {
    let child = "entity B(A):\n    pass\n";
    for modifiers in ["final", "private final", "final finite"] {
        let finite = if modifiers.contains("finite") { "finite " } else { "" };
        let parent = format!("{modifiers} entity A:\n    pass\n");
        for source in [format!("{parent}{finite}{child}"), format!("abstract {finite}{child}{parent}")] {
            has(&files(&[("/m/main.pudding", &source)], None), codes::FINAL_PARENT);
        }
        let sealed = files(&[("/m/main.pudding", &format!("{parent}closes entity *(A)\n"))], None);
        let model = sealed.model.expect("a redundant seal is valid");
        assert_eq!(model.seals.iter().map(|s| s.id.as_str()).collect::<Vec<_>>(), ["A#final", "A#closes-descendants"]);
        assert_eq!(model.entity(model.types[0].id).unwrap().descendant_seals, [0, 1]);
    }
}

#[test]
fn every_code_is_unique_and_tested() {
    let tests = [include_str!("rules.rs"), include_str!("authority.rs"), include_str!("access.rs")].concat();
    let source = include_str!("../src/codes.rs");
    let mut seen = std::collections::HashSet::new();
    for (code, _) in codes::ALL {
        assert!(seen.insert(code), "{code} twice");
        let line = source.lines().find(|l| l.contains(&format!("\"{code}\""))).unwrap();
        let name = line.split_whitespace().next().unwrap();
        assert!(tests.contains(&format!("codes::{name}")), "no test for {name} {code}");
    }
}
