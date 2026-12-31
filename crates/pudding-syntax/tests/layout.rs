//! Lexer and layout edge cases.
mod common;
use common::*;
use pudding_syntax::{lex, parse, Tok};
use pudding_util::FileId;

#[test]
fn indentation() {
    reject("  entity E:\n    pass\n", "E0006");
    reject("entity E:\n    action m():\n        pass\n      pass\n", "E0007");
    reject("entity E:\n    pass\n  # fine\n  pass\n", "E0007");
    accept("entity E:\n  action m():\n         pass\n  action n():\n   pass\n");
    reject("closes action *\n    closes action *\n", "E0106");
    accept("entity E:\n    pass"); // no final newline
}

#[test]
fn continuation() {
    for src in [
        "requires x :=\n    a\n",
        "requires x :=\n  a and\n        b or\n    c if\n  d =\n   e\n",
        "requires x := !\n    a\n",
        "requires x := s contains\n    t\n",
        "requires x := f(\n    a,\n    b\n    )\n",
        "effect E(a:\n    T,\n    b: Set[\n    T\n    ])\n",
        "requires x := for all T(t):\n    for some T(u):\n        t = u\n",
        "requires x := a before\n    e\n",
        "requires x := m invokes\n    n.*\n",
        "closed * invokes a.b(for all T(t):\n    t):\n    pass\n",
        "requires x := # why\n\n# more\n    a\n",
    ] {
        accept(src);
    }
    for src in [
        "requires x :=\na\n",
        "model M:\n    requires x := a and\n    b\n",
        "model M:\n    requires x := a or\n  b\n    pass\n",
    ] {
        assert_eq!(codes(src)[0], "E0008", "{src}");
    }
    reject("requires x := f(a\nrequires y := b\n", "E0009");
    // An operator goes at the end of a line, not at the start of the next.
    reject("requires x := a\n    and b\n", "E0106");
    // Nothing follows the operator at all.
    reject("requires x := a and\n", "E0102");
}

#[test]
fn split_state_headers() {
    let body = "        requires b\n    attribute c()\n";
    for header in [
        "    state S(self) where\n        a:\n",
        "    state S(self) where for all T(t):\n        t.a():\n",
        "    state S(self) where for all T(t):\n            for some T(u):\n      t = u:\n",
        "    state S(self) where (for all T(t):\n        t.a()) and\n        b:\n",
        "    state S(self) where for all T(t): t.a():\n",
    ] {
        let file = accept(&format!("entity E:\n{header}{body}"));
        assert_eq!(file.decls[0].members().len(), 2, "{header}");
        assert_eq!(file.decls[0].members()[0].members().len(), 1, "{header}");
    }
}

#[test]
fn comments_blank_lines_and_line_ends() {
    let plain = "entity E:\n    action m():\n        pass\n\n    attribute a() := opaque \"x\"\n";
    let ast = accept(plain);
    let noisy = "# top\n\nentity E: # e\n# out\n            # deep\n    action m():\n\n        pass\n   # odd\n    attribute a() := opaque \"x\"\n        # tail";
    assert!(accept(noisy) == ast);
    assert!(accept(&plain.replace('\n', "\r\n")) == ast);
    assert!(accept(&noisy.replace('\n', "\r\n")) == ast);
    assert!(accept(&format!("\u{feff}{plain}")) == ast);
    reject("\u{feff}\u{feff}pass\n", "E0001");
    reject("pass\rpass\n", "E0001");
    reject("# hidden\rpass\n", "E0001");
}

#[test]
fn tabs() {
    accept("pass\t# no\n".replace('\t', " ").as_str());
    accept("# a\tb\nattribute a() := opaque \"x\ty\" # \t\n");
    reject("entity E:\n\tpass\n", "E0002");
    reject("requires x :=\ta\n", "E0002");
    reject("\t# comment\n", "E0002");
}

fn string_value(literal: &str) -> Result<String, &'static str> {
    let lexed = lex(literal, FileId(0));
    match (lexed.diagnostics.first(), &lexed.tokens[0].kind) {
        (Some(d), _) => Err(d.code),
        (None, Tok::Str(s)) => Ok(s.clone()),
        (None, other) => panic!("{other:?}"),
    }
}

#[test]
fn strings() {
    assert_eq!(
        string_value(r#""a # \"b\" \\ \/ \n\t\b\f\r \u00e9 \ud83d\ude00 é""#).unwrap(),
        "a # \"b\" \\ / \n\t\u{8}\u{c}\r é 😀 é"
    );
    for bad in [r#""\x""#, r#""\u12""#, r#""\u+123""#, r#""\ud83d""#, r#""\ud83d\u0041""#, r#""\ude00""#, "\"\u{1}\""] {
        assert_eq!(string_value(bad), Err("E0004"), "{bad}");
    }
    for bad in ["\"abc", "\"abc\\\"", "\"a\nb\"", "\"abc\\"] {
        assert!(lex(bad, FileId(0)).diagnostics.iter().any(|d| d.code == "E0003"), "{bad}");
    }
}

#[test]
fn names() {
    let names = |src: &str| -> Vec<String> {
        lex(src, FileId(0))
            .tokens
            .into_iter()
            .filter_map(|t| match t.kind {
                Tok::Ident(s) => Some(s),
                _ => None,
            })
            .collect()
    };
    assert_eq!(names("a-b _x a1_-x"), ["a-b", "_x", "a1_", "x"]);
    assert_eq!(names("not-for empty assumes"), ["not-for", "empty", "assumes"]);
    for bad in ["a-1", "a1-b", "a- b", "é", "a_-b", "a;b"] {
        assert_eq!(lex(bad, FileId(0)).diagnostics[0].code, "E0001", "{bad}");
    }
}

#[test]
fn depth_is_bounded() {
    let deep = 100_000;
    for src in [
        format!("requires x := {}a{}\n", "(".repeat(deep), ")".repeat(deep)),
        format!("requires x := {}a\n", "!".repeat(deep)),
        format!("requires x := {}a\n", "a if ".repeat(deep)),
        format!("requires x := {}a{}\n", "f(".repeat(deep), ")".repeat(deep)),
        format!("requires x := {}a\n", "always ".repeat(deep)),
        format!("requires x := {}a\n", "for all T(t): ".repeat(deep)),
        (0..1000).map(|i| format!("{}model M:\n", " ".repeat(i))).collect::<String>() + &" ".repeat(1000) + "pass\n",
    ] {
        assert_eq!(codes(&src), ["E0115"]);
    }
    // Long is fine, and so is moderately deep.
    let ast = accept(&format!("requires x := {}a\n", "a and ".repeat(20_000)));
    drop(ast);
    accept(&format!("requires x := {}a{}\n", "(".repeat(90), ")".repeat(90)));
    assert!(parse(&"model M:\n    pass\n".repeat(5_000), FileId(0)).ast.is_some());
}
