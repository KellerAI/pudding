//! At least one accepted and one rejected source per grammar production, then the restrictions
//! from "Context and disambiguation" and from decisions Q4, Q16 and Q17.
mod common;
use common::*;
use pudding_syntax::{ast::*, print};

/// `(production, accepted, rejected, code)`
type Case = (&'static str, &'static [&'static str], &'static [(&'static str, &'static str)]);

fn check(cases: &[Case], wrap: fn(&str) -> String) {
    for (production, good, bad) in cases {
        assert!(!good.is_empty() && !bad.is_empty(), "{production}");
        for src in *good {
            accept(&wrap(src));
        }
        for (src, code) in *bad {
            let found = codes(&wrap(src));
            assert_eq!(found, [*code], "{production}: {src}");
        }
    }
}

#[test]
fn declarations() {
    check(
        &[
            (
                "file",
                &["", "# only a comment\n", "pass\n"],
                &[("frob x\n", "E0116"), (":: evidence shell(\"x\")\n", "E0107")],
            ),
            (
                "import",
                &["imports a\n", "imports a.b as c\n", "imports a as *\n"],
                &[("imports a as\n", "E0101"), ("private imports a\n", "E0113")],
            ),
            (
                "model",
                &["model M:\n    pass\n", "private abstract model M:\n    model N:\n        pass\n"],
                &[("model M\n", "E0101"), ("model a.b:\n    pass\n", "E0101")],
            ),
            (
                "entity",
                &["entity E:\n    pass\n", "guarded abstract finite entity E(a.P):\n    pass\n"],
                &[
                    ("entity E()\n", "E0101"),
                    ("finite abstract entity E:\n    pass\n", "E0101"),
                    ("entity action:\n    pass\n", "E0103"),
                ],
            ),
            (
                "enum",
                &["closed enum C: Red\n", "private closed enum C: Red, Green\n"],
                &[("closed enum C:\n", "E0101"), ("closed enum C: Red,\n", "E0101"), ("enum C: Red\n", "E0116")],
            ),
            (
                "effect",
                &["effect E()\n", "private effect E(b: Blob):\n    permits S.p generates self\n"],
                &[("effect E\n", "E0101"), ("effect E(b)\n", "E0101")],
            ),
            ("access", &["private entity E:\n    pass\n"], &[("private guarded entity E:\n    pass\n", "E0116")]),
            (
                "body",
                &["model M:\n    pass\n    :: evidence shell(\"x\")\n"],
                &[
                    ("model M:\n", "E0105"),
                    ("model M: pass\n", "E0105"),
                    ("model M:\n    :: evidence shell(\"x\")\n", "E0105"),
                ],
            ),
            (
                "link",
                &["includes a.B\n", "uses a.B as C\n", "requires implementation R\n"],
                &[
                    ("includes *\n", "E0101"),
                    ("uses a.B\n", "E0101"),
                    ("requires implementation\n", "E0101"),
                    ("uses a.B as\n", "E0101"),
                ],
            ),
            (
                "closure",
                &[
                    "closes action *\n",
                    "closed entity *(P):\n    entity E(P):\n        pass\n",
                    "closed * creates J:\n    pass\n",
                ],
                &[("closes *\n", "E0101"), ("closed action *\n", "E0101"), ("private closes action *\n", "E0113")],
            ),
            ("inventory", &["closes entity *(a.P)\n"], &[("closes entity *\n", "E0101"), ("closes action\n", "E0101")]),
            (
                "entry",
                &["closed * changes E.~a():\n    E.m changes E.~a()\n"],
                &[
                    ("closed * changes E.~a():\n    E.m\n", "E0101"),
                    ("closed * changes E.~a():\n    pass\n    E.m changes E.~a()\n", "E0114"),
                ],
            ),
            (
                "fact",
                &[
                    "attribute a()\n",
                    "abstract static attribute ~a(self, x: T)\n",
                    "attribute a() := opaque \"d\"\n",
                    "attribute a() := true\n",
                    "given ~o: some unique P(p) where self.~is(p)\n",
                    "given static all-jobs: all J(j)\n",
                ],
                &[
                    ("attribute a\n", "E0101"),
                    ("static abstract attribute a()\n", "E0101"),
                    ("override attribute a()\n", "E0101"),
                    ("attribute a() := opaque\n", "E0101"),
                    ("given o: some P(p)\n", "E0101"),
                ],
            ),
            (
                "state",
                &["abstract state S(self):\n    pass\n", "state ~S(self) where first:\n    requires true\n"],
                &[("state S(self)\n", "E0101"), ("private state S(self):\n    pass\n", "E0113")],
            ),
            (
                "claim",
                &[
                    "requires x := true\n",
                    "ensures static ~x := first\n",
                    "requires true\n",
                    "requires ~x() if first\n",
                ],
                &[("requires\n", "E0102"), ("requires static true\n", "E0101"), ("requires x :=\n", "E0102")],
            ),
            (
                "method",
                &[
                    "action m()\n",
                    "abstract action m() returns Set[T]\n",
                    "private override static action m(a: T) returns Bool:\n    pass\n",
                ],
                &[
                    ("action m\n", "E0101"),
                    ("static override action m()\n", "E0101"),
                    ("abstract override action m()\n", "E0101"),
                    ("action m() returns\n", "E0101"),
                ],
            ),
            ("name", &["attribute ~a-b_1()\n"], &[("attribute ~~a()\n", "E0101"), ("attribute true()\n", "E0103")]),
            ("path", &["includes a.b.c\n"], &[("includes a..b\n", "E0101"), ("includes a.~b\n", "E0101")]),
            (
                "type",
                &["effect E(a: Bool, b: x.T, c: Set[T], d: Set[Bool])\n"],
                &[("effect E(a: Set[Set[T]])\n", "E0101"), ("effect E(a: Set)\n", "E0101")],
            ),
            (
                "params",
                &["effect E(self, a: T)\n"],
                &[("effect E(a: T,)\n", "E0101"), ("effect E(self: T)\n", "E0101")],
            ),
            ("checks", &["checks a.b without c\n"], &[("checks a.b\n", "E0101")]),
        ],
        |s| s.to_string(),
    );
}

#[test]
fn clauses() {
    check(
        &[
            (
                "clause",
                &["pass", "rejects if first", "accepts if first", "requires true", "blocks tree creates *"],
                &[
                    ("attribute a()", "E0116"),
                    ("rejects first", "E0101"),
                    ("accepts first", "E0101"),
                    ("accepts if", "E0102"),
                    ("private rejects if first", "E0113"),
                    ("private accepts if first", "E0113"),
                ],
            ),
            (
                "returns",
                &[
                    "returns some d: D",
                    "returns all T(t) where batch contains t if t.ok()",
                    "returns some b: Bool if a if c",
                    "returns all T(t) where (p if q) if r",
                ],
                &[("returns d", "E0101"), ("returns some d", "E0101")],
            ),
            (
                "changes",
                &[
                    "changes nothing",
                    "changes only self.~a(*), new T, new(result), E.~b(x, *)",
                    "changes only ~paused()",
                ],
                &[
                    ("changes", "E0101"),
                    ("changes only self.a()", "E0117"),
                    ("changes only self.~a", "E0101"),
                    ("changes only *", "E0101"),
                    ("changes only new(x)", "E0101"),
                ],
            ),
            (
                "invokes",
                &["invokes a.b()", "binds x: invokes fallible a.b(c) while first otherwise d.e(c) while true"],
                &[
                    ("invokes a.b", "E0101"),
                    ("invokes a.b(*)", "E0112"),
                    ("binds x: generates E()", "E0101"),
                    ("binds x: invokes only a", "E0103"),
                ],
            ),
            (
                "generates",
                &["generates E(self) while self.~ready()"],
                &[("generates fallible E()", "E0103"), ("generates E", "E0101")],
            ),
            (
                "only",
                &["invokes only a.b(*), c among a.*, *", "generates only E"],
                &[("invokes only", "E0101"), ("generates only E among", "E0101")],
            ),
            (
                "never",
                &["never invokes A.b, c.*", "never generates E(*)"],
                &[("never changes A", "E0101"), ("never invokes", "E0101")],
            ),
            (
                "pattern",
                &["never invokes *, a, a.~b(*), self.*, result.x(y, *)"],
                &[("never invokes *.a", "E0101"), ("never invokes a.*.b", "E0101"), ("never invokes ~a.b", "E0101")],
            ),
            (
                "ref",
                &["invokes self.a.b()", "invokes result.c()"],
                &[("invokes true.a()", "E0103"), ("invokes a.self()", "E0103")],
            ),
            (
                "policy",
                &["permits a invokes b", "blocks:\n            a generates b\n            tree creates c"],
                &[("permits:", "E0105"), ("permits a", "E0101"), ("permits", "E0101")],
            ),
            (
                "rule",
                &[
                    "permits W invokes self.use at self",
                    "permits environment invokes self.use",
                    "permits tree creates x",
                ],
                &[("permits a.b at c", "E0101"), ("blocks tree invokes a at self", "E0101")],
            ),
            (
                "selector",
                &["blocks (* except a.b, c) invokes (d.* except d.e)"],
                &[("blocks (a) invokes b", "E0101"), ("blocks (* except) invokes b", "E0101")],
            ),
        ],
        |s| format!("entity E:\n    action m():\n        {s}\n"),
    );
}

#[test]
fn formulas() {
    check(
        &[
            ("expr", &["a if b if c", "(a if b) if c"], &[("a if", "E0102"), ("if a", "E0102")]),
            ("disj", &["a or b or c"], &[("a or", "E0102")]),
            ("conj", &["a and b or c and d"], &[("and a", "E0102")]),
            (
                "relation",
                &["self.m(x) invokes b.r(self)", "m invokes *", "!(a invokes b)", "* invokes b.*", "f(* invokes b)"],
                &[
                    ("!a invokes b", "E0110"),
                    ("(a) invokes b", "E0110"),
                    ("a = b invokes c", "E0110"),
                    ("a invokes b invokes c", "E0110"),
                    ("a invokes (b)", "E0110"),
                    ("a invokes b = c", "E0111"),
                ],
            ),
            (
                "compare",
                &["a = b", "a != b", "s contains t", "(a = b) = c", "!a = b"],
                &[("a = b = c", "E0111"), ("a contains b != c", "E0111"), ("a = *", "E0112")],
            ),
            (
                "timed",
                &["a before e", "!a() after e", "a before e = b after e"],
                &[("a before e after f", "E0111"), ("a before", "E0101")],
            ),
            (
                "unary",
                &[
                    "true and false and first and empty",
                    "empty()",
                    "x.empty",
                    "new(x) and old(y) and enters(a) and leaves(b)",
                    "always a if b",
                    "never (a) and reachable b",
                    "generated a.E(x)",
                    "~a() and ~b",
                    "f(x, g(y))",
                ],
                &[
                    ("()", "E0102"),
                    ("(a", "E0009"),
                    ("new x", "E0101"),
                    ("generated E", "E0101"),
                    ("f(*)", "E0112"),
                    ("a.*", "E0112"),
                    ("a)", "E0101"),
                    ("\"text\"", "E0102"),
                    ("3", "E0102"),
                ],
            ),
            (
                "quant",
                &["for all T(x): a", "for some T(x): for some unique T(y): a", "some a.T"],
                &[
                    ("for T(x): a", "E0101"),
                    ("for all unique T(x): a", "E0103"),
                    ("some T(x)", "E0101"),
                    ("for all T(x) a", "E0101"),
                ],
            ),
            (
                "domain",
                &[
                    "for all self: a",
                    "for some action m: a",
                    "for some action m in self.x: a",
                    "for some step s of a.b(*): c",
                    "for all event e of a.E(x, y): c",
                    "for all Bool(b): b",
                ],
                &[
                    ("for all action: a", "E0101"),
                    ("for all step s: a", "E0101"),
                    ("for all event e of E: a", "E0101"),
                    ("for all event e of E(*): a", "E0101"),
                ],
            ),
        ],
        |s| format!("requires q := {s}\n"),
    );
}

#[test]
fn annotations() {
    check(
        &[
            (
                "note",
                &[
                    "assumption \"why\"",
                    "evidence exhaustive citation(\"f\", 1)",
                    "requires evidence shell(\"a\", *, ...) or citation(*)",
                ],
                &[
                    ("assumption", "E0101"),
                    ("evidence", "E0101"),
                    ("requires shell(\"a\")", "E0101"),
                    ("note \"x\"", "E0108"),
                    ("evidence shell(\"a\") or shell(\"b\")", "E0101"),
                ],
            ),
            ("check", &["evidence shell(1)"], &[("evidence shell()", "E0101"), ("evidence run(\"a\")", "E0101")]),
            (
                "value",
                &["evidence shell(\"a\", 1, *, ...)"],
                &[
                    ("evidence shell(x)", "E0101"),
                    ("evidence citation(\"f\", 0, \"t\")", "E0005"),
                    ("evidence citation(\"f\", 042, \"t\")", "E0005"),
                    ("evidence citation(\"f\", 99999999999999999999)", "E0005"),
                ],
            ),
            (
                "end",
                &["evidence shell(\"a\")\n    :: evidence shell(\"b\")"],
                &[
                    ("evidence shell(\"a\")\n        :: evidence shell(\"b\")", "E0106"),
                    ("evidence shell(\"a\")\n    pass", "E0106"),
                ],
            ),
        ],
        |s| format!("closes action *\n    :: {s}\n"),
    );
}

#[test]
fn ambiguous_return_filters_need_parentheses() {
    let method = |s: &str| format!("action m():\n    returns some u: U where {s}\n");
    for bad in [
        "for all U(u): P if Q",
        "x and for all U(u): P if Q",
        "always P if Q",
        "!never P if Q",
        "P if Q if R",
        "P if for all U(u): Q if R",
    ] {
        reject(&method(bad), "E0109");
    }
    for good in [
        "(for all U(u): P if Q)",
        "(for all U(u): P) if Q",
        "for all U(u): P",
        "(P if Q) if R",
        "P if (Q if R)",
        "f(P if Q) if new(P if Q)",
    ] {
        accept(&method(good));
    }
}

fn formula(src: &str) -> Expr {
    let file = accept(&format!("requires q := {src}\n"));
    match file.decls.into_iter().next().unwrap().kind {
        DeclKind::Claim(c) => c.formula,
        other => panic!("{other:?}"),
    }
}

#[test]
fn precedence() {
    for (short, explicit) in [
        ("a if b if c", "a if (b if c)"),
        ("a or b and c", "a or (b and c)"),
        ("a and b if c or d", "(a and b) if (c or d)"),
        ("!a before e = b", "((!a) before e) = b"),
        ("!a and b", "(!a) and b"),
        ("m invokes n and a", "(m invokes n) and a"),
        ("for all T(x): a and b if c", "for all T(x): ((a and b) if c)"),
        ("a or always b or c", "a or (always (b or c))"),
        ("!for all T(x): a or b", "!(for all T(x): (a or b))"),
        ("!!a.b.~c()", "!(!(a.b.~c()))"),
    ] {
        assert!(formula(short) == formula(explicit), "{short}");
    }
    assert!(formula("(a if b) if c") != formula("a if b if c"));
    assert!(formula("(a and b) and c") != formula("a and b and c"));
}

/// Written in the grammar but wrong in context: the checker reports these, so they must parse.
#[test]
fn context_errors_reach_the_tree() {
    let one = |src: &str| accept(src).decls.remove(0).kind;
    assert!(matches!(one("requires true\n"), DeclKind::Claim(Claim { name: None, .. })));
    assert!(matches!(one("private ensures x := true\n"), DeclKind::Claim(Claim { access: Some(_), .. })));
    assert!(matches!(one("guarded given x: all T(t)\n"), DeclKind::Given(Given { access: Some(_), .. })));
    assert!(matches!(one("action m()\n"), DeclKind::Method(Method { is_abstract: false, body: None, .. })));
    let DeclKind::Policy(policy) = one("permits tree creates *\n") else { panic!() };
    assert!(policy.kind == PolicyKind::Permits && policy.rules[0].subject == Subject::Tree);
    let ExprKind::Quantified { quantifier: Quantifier::Unique, domain, .. } = formula("for some unique self: a").kind
    else {
        panic!()
    };
    assert!(domain.kind == DomainKind::Receiver);
    let DeclKind::Attribute(a) = one("attribute a(self, self, s: Set[T])\n") else { panic!() };
    assert_eq!(a.params.iter().filter(|p| p.kind == ParamKind::Receiver).count(), 2);
    let notes = accept("closes action *\n    :: evidence exhaustive citation(\"f\", 1, *)\n").decls.remove(0).notes;
    let NoteKind::Evidence { exhaustive: true, check } = &notes[0].kind else { panic!() };
    assert!(check.kind == CheckKind::Citation && check.args[2].kind == ValueKind::Any);
}

/// Facts have no access control (D72). What used to say so is rejected with what to write instead, and is
/// neither dropped nor turned into another claim.
#[test]
fn access_to_facts_is_rejected_with_guidance() {
    for (old, code, new) in [
        ("private attribute ~a(self) := opaque \"A\"\n", "E0123", "action"),
        ("guarded attribute a(self)\n", "E0123", "action"),
        ("private static attribute ~a()\n", "E0123", "action"),
        ("permits A reads self.~a()\n", "E0122", "action"),
        ("permits A writes self.~a()\n", "E0122", "changes"),
        ("blocks A writes self.~a()\n", "E0122", "changes"),
        ("blocks tree writes *\n", "E0122", "changes"),
        ("closed * writes E.~a():\n    pass\n", "E0122", "write `changes`"),
        ("closed * reads E.~a():\n    pass\n", "E0122", "action"),
        ("permits A changes E.~a()\n", "E0122", "closed * changes"),
    ] {
        reject(old, code);
        let d = pudding_syntax::parse(old, Default::default()).diagnostics.remove(0);
        assert!(d.help.as_ref().unwrap().contains(new), "{old}: {d:?}");
    }
    // They are names again.
    accept("attribute reads(self) := opaque \"A\"\nattribute ~writes(self) := opaque \"B\"\n");
}

/// `environment` stands for a caller and for nothing else (D76).
#[test]
fn the_environment_only_calls() {
    for source in [
        "permits environment invokes self.a\n",
        "blocks environment creates A\n",
        "blocks (* except environment) invokes self.a\n",
        "blocks (* except environment, B) generates E\n",
        "permits (environment except A) invokes B\n",
        "closed * invokes A.a:\n    environment invokes A.a\n",
        "closed * creates A:\n    environment creates A\n",
        "closed * generates E:\n    environment generates E\n",
    ] {
        accept(source);
    }
    for source in [
        "permits A invokes environment\n",
        "permits A invokes (* except environment)\n",
        "permits environment.* invokes B\n",
        "closed * changes A.~a():\n    environment changes A.~a()\n",
        "closed * invokes environment:\n    pass\n",
        "requires ~p := environment.~a()\n",
        "action a(environment: A):\n    pass\n",
        "action a():\n    invokes environment.b()\n",
        "requires p := environment invokes A.a\n",
    ] {
        assert!(!codes(source).is_empty(), "accepted: {source}");
    }
    reject("closed * changes A.~a():\n    environment changes A.~a()\n", "E0124");
    reject("permits A invokes environment\n", "E0124");
}

/// The spellings before D75, D77 and D78 have a diagnostic of their own that names the present one.
#[test]
fn old_spellings_are_rejected_by_name() {
    for (old, code, new) in [
        ("method m()\n", "E0118", "action"),
        ("private abstract static method m()\n", "E0118", "action"),
        ("entity E:\n    override method m():\n        pass\n", "E0118", "action"),
        ("closes method *\n", "E0118", "action"),
        ("closed method *:\n    pass\n", "E0118", "action"),
        ("requires for all method m in E: true\n", "E0118", "action"),
        ("requires for some unique method m: true\n", "E0118", "action"),
        ("attribute static a()\n", "E0119", "`static attribute …`"),
        ("attribute abstract a()\n", "E0119", "`abstract attribute …`"),
        ("attribute abstract static ~a()\n", "E0119", "`abstract static attribute …`"),
        ("abstract attribute static a()\n", "E0119", "`abstract static attribute …`"),
        ("selects implementation a.R = b.C\n", "E0120", "`uses b.C as a.R`"),
        ("model M:\n    selects implementation R = C\n        :: evidence shell(\"x\")\n", "E0120", "`uses C as R`"),
        ("requires sometime a\n", "E0121", "reachable P"),
        ("requires x := !sometime (a) and b\n", "E0121", "(reachable P) and Q"),
        ("requires always sometime for all T(t): t.ok()\n", "E0121", "reachable P"),
    ] {
        reject(old, code);
        let d = pudding_syntax::parse(old, Default::default()).diagnostics.remove(0);
        assert!(d.help.as_ref().unwrap().contains(new), "{old}: {d:?}");
    }
    // Every use is reported, and what else is wrong too.
    let all = "entity E:\n    attribute static a()\n    method m():\n        requires sometime a\n        frob\nclosed method *\n";
    assert_eq!(codes(all), ["E0119", "E0118", "E0121", "E0116", "E0118", "E0101"]);
    assert!(codes("requires x := sometime\n    for all T(t): t.ok()\n").contains(&"E0121"));
}

#[test]
fn retired_words_are_free_as_names() {
    for word in ["method", "selects", "sometime"] {
        accept(&format!(
            "entity {word}:\n    attribute ~{word}(self, {word}: {word})\n    action {word}():\n        pass\n"
        ));
        accept(&format!("closed * invokes E.{word}:\n    {word}.run invokes E.{word}\n    {word} invokes E.{word}\n"));
        accept(&format!("requires {word} := x.{word}({word}) and y.~{word}() and {word} = {word}\n"));
        accept(&format!("requires for all {word}({word}): {word}\n"));
        accept(&format!("requires for all action {word} in {word}: {word} invokes {word}.*\n"));
        accept(&format!("uses {word} as {word}.{word}\n    :: evidence shell(\"{word}\", \"method m()\")\n"));
    }
    accept("requires method(x) and selects(x)\n");
}

#[test]
fn assumes_is_retired_but_free_as_a_name() {
    reject("assumes x := true\n", "E0104");
    reject("private assumes x := true\n", "E0104");
    reject("action m():\n    assumes true\n", "E0104");
    accept("attribute assumes(self) := opaque \"x\"\n");
    accept("closed * invokes E.m:\n    assumes.run invokes E.m\n");
}

#[test]
fn annotations_attach_to_the_right_node() {
    let file = accept(&example("evidence"));
    let command = |notes: &[Note]| -> Vec<String> {
        notes
            .iter()
            .map(|n| match &n.kind {
                NoteKind::Evidence { check, .. } => match &check.args[0].kind {
                    ValueKind::String(s) => s.clone(),
                    other => panic!("{other:?}"),
                },
                other => panic!("{other:?}"),
            })
            .collect()
    };
    let catalog = file.decls.iter().find(|d| d.name().is_some_and(|n| n.0 == "Catalog")).unwrap();
    assert_eq!(command(&catalog.notes), ["check-entity"]);
    let [listed, lookup, closes] = catalog.members() else { panic!() };
    assert_eq!(command(&listed.notes), ["verify-index", "catalog.py"]);
    assert_eq!(command(&lookup.notes), ["check-method"]);
    assert_eq!(command(&closes.notes), ["list-api"]);
    let DeclKind::Method(method) = &lookup.kind else { panic!() };
    let clauses = method.body.as_ref().unwrap();
    assert!(clauses[..2].iter().all(|c| c.notes.is_empty()));
    assert_eq!(command(&clauses[2].notes), ["check-result"]);

    let given = accept("entity Job:\n    given ~owner: some unique P(p) where self.~is(p)\n        :: evidence shell(\"check-owner\", \"jobs\")\n");
    assert_eq!(command(&given.decls[0].members()[0].notes), ["check-owner"]);

    reject("model M:\n    pass\n    :: evidence shell(\"x\")\n    :: evidence\n", "E0101");
    reject("action m():\n    first-step.x()\n", "E0116");
    reject("action m():\n    changes nothing\n    :: evidence shell(\"x\")\n    ensures first\n", "E0107");
}

#[test]
fn spans_point_at_the_source() {
    let src = "# c\nentity Job:\n    action m():\n        ensures (a = b) if first  # why\n            :: evidence shell(\"x\")\n";
    let file = accept(src);
    let text = |s: pudding_util::Span| &src[s.start as usize..s.end as usize];
    let job = &file.decls[0];
    assert_eq!(text(job.header), "entity Job:");
    assert_eq!(text(job.span), src["# c\n".len()..].trim_end());
    assert_eq!(text(job.name().unwrap().1), "Job");
    let DeclKind::Method(m) = &job.members()[0].kind else { panic!() };
    let clause = &m.body.as_ref().unwrap()[0];
    assert_eq!(text(clause.header), "ensures (a = b) if first");
    assert_eq!(text(clause.notes[0].span), ":: evidence shell(\"x\")");
    let ClauseKind::Claim(Claim { formula: Expr { kind: ExprKind::If { consequent, condition }, .. }, .. }) =
        &clause.kind
    else {
        panic!()
    };
    assert_eq!((text(consequent.span), text(condition.span)), ("(a = b)", "first"));
}

#[test]
fn independent_errors_are_all_reported() {
    let src = "entity E:\n    action a():\n        rejects\n        changes nothing\n        ensures\n    frob:\n        x\n        y\n    attribute ok()\nchecks a\n";
    assert_eq!(codes(src), ["E0101", "E0102", "E0116", "E0101"]);
}

#[test]
fn printer_keeps_comments_and_groups() {
    let src = "\n# file\nimports a # trailing\n\n\nentity E: # header\n    # first\n    attribute x() := a and # inside\n        b # end\n\n    pass-through.x\n";
    assert!(codes(src).contains(&"E0116"));
    let src = "\n# file\nimports a # trailing\n\n\nentity E: # header\n    # first\n    attribute x() := a and # inside\n        b # end\n\n    action m():\n        pass\n        # in m\n    # in E\n# after E\nmodel M:\n  pass\n";
    let expected = "# file\nimports a  # trailing\n\nentity E:  # header\n    # first\n    # inside\n    attribute x() := a and b  # end\n\n    action m():\n        pass\n        # in m\n    # in E\n# after E\nmodel M:\n    pass\n";
    assert_eq!(print(&accept(src)), expected);
}

#[test]
fn printer_breaks_long_lines() {
    let long = "self.~aRatherLongAttributeName(withArgument)";
    let src = format!(
        "requires q := for all Thing(t): ({long} and {long} or {long}) if {long} = {long}\n\
         action m():\n    ensures {long} and {long} and {long}\n    changes only {long}, {long}, {long}\n    \
         invokes a.b({long}) while {long} and {long} otherwise c.d() while {long} and {long}\n    \
         returns all T(t) where {long} and {long} if {long} or {long}\n"
    );
    let printed = print(&accept(&src));
    assert!(printed.lines().all(|l| l.len() <= 100), "{printed}");
}

#[test]
fn codes_are_unique_and_described() {
    let all = pudding_syntax::codes::ALL;
    assert!(all.windows(2).all(|w| w[0].0 < w[1].0));
    let readme = include_str!("../README.md");
    for (code, text) in all {
        assert!(code.starts_with("E0") && !text.is_empty() && readme.contains(code), "{code}");
    }
}

#[test]
fn visitor_reaches_references_and_paths() {
    use pudding_syntax::visit::{walk_file, Visitor};
    #[derive(Default)]
    struct Names(Vec<String>, Vec<String>);
    impl Visitor for Names {
        fn reference(&mut self, r: &Ref) {
            self.0.push(r.to_string());
        }
        fn path(&mut self, p: &Path) {
            self.1.push(p.to_string());
        }
    }
    let file = accept(
        "entity E(P):\n    action m(a: A) returns Set[B]:\n        changes only self.~x(q), new N\n        \
         invokes a.go(r) while s.~t()\n        requires for some step e of u.v(w): generated G(y) and k invokes l.*\n\
         \x20   permits (c.* except c.d) invokes self.m at self\n",
    );
    let mut names = Names::default();
    walk_file(&mut names, &file);
    assert_eq!(names.0, ["self.~x", "q", "a.go", "r", "s.~t", "u.v", "w", "y", "k", "l", "c", "c.d", "self.m", "self"]);
    assert_eq!(names.1, ["P", "A", "B", "N", "G"]);
}
