//! The published examples, their migration, and the mutations of the reference `validate.py`.
mod common;
use common::*;

include!("common/frozen.rs");

/// A line of a published source in the present spelling. The sources use the old words in these places
/// only; `tools/migrate_syntax.py` is the general rule.
/// An inventory of who writes a fact lists who changes it (D73). A policy, about `self` in all of them, does not.
fn respelled(line: &str) -> String {
    let (indent, text) = line.split_at(line.len() - line.trim_start().len());
    let mut text = text.to_string();
    for (old, new) in [
        ("method ", "action "),
        ("abstract method ", "abstract action "),
        ("override method ", "override action "),
        ("static method ", "static action "),
        ("private method ", "private action "),
        ("guarded method ", "guarded action "),
        ("closes method *", "closes action *"),
        ("closed method *", "closed action *"),
        ("attribute abstract static ", "abstract static attribute "),
        ("attribute abstract ", "abstract attribute "),
        ("attribute static ", "static attribute "),
        ("private attribute static ", "private static attribute "),
        ("selects implementation Job = StoredJob", "uses StoredJob as Job"),
    ] {
        if let Some(rest) = text.strip_prefix(old) {
            text = format!("{new}{rest}");
            break;
        }
    }
    if !text.contains(" writes self.") {
        text = text.replace(" writes ", " changes ");
    }
    format!("{indent}{}", text.replace("sometime ", "reachable ").replace("some method ", "some action "))
}

/// The examples that spoke of access to facts, and what they say since D72 and D73. Each needed a decision,
/// so none of it is a matter of spelling: `(example, [(before, now)])`, in the spelling of today.
const RESTATED: [(&str, &[(&str, &str)]); 4] = [
    (
        "permissions",
        &[("    private attribute holds", "    attribute holds"), ("    permits Key.use reads self.holds(*)\n", "")],
    ),
    (
        "switches",
        &[
            ("    private attribute ~paused", "    attribute ~paused"),
            (
                "    permits:\n        self.maintenance writes self.~paused()\n        self.schedule reads self.~paused()\n",
                "    closed * changes Operations.~paused():\n        Operations.maintenance changes Operations.~paused()\n",
            ),
        ],
    ),
    (
        "queue-policy",
        &[
            ("    private attribute ~empty", "    attribute ~empty"),
            (
                "    permits Queue.push writes self.~empty()\n    permits Queue.pop writes self.~empty()\n",
                "    blocks Client invokes self.reset\n",
            ),
            ("    action reset():\n        pass\n", "    action reset():\n        pass\n\nentity Client:\n    pass\n"),
        ],
    ),
    (
        "queue-both",
        &[
            ("    private attribute ~empty", "    attribute ~empty"),
            (
                "    permits:\n        Queue.push writes self.~empty()\n        Queue.pop writes self.~empty()\n        Queue.reset writes self.~empty()\n",
                "    blocks Client invokes self.reset\n",
            ),
            (
                "    action reset():\n        pass\n",
                "    action reset():\n        changes nothing\n\nentity Client:\n    pass\n",
            ),
        ],
    ),
];

#[test]
fn migrated_examples_parse_and_round_trip() {
    for (_, src) in migrated() {
        accept(&src);
    }
}

#[test]
fn published_examples_are_rejected_for_their_old_spelling_only() {
    for (name, src) in published() {
        let mut found = std::collections::BTreeMap::new();
        for d in pudding_syntax::parse(&src, Default::default()).diagnostics {
            *found.entry(d.code).or_insert(0) += 1;
            let help = d.help.unwrap();
            let named: &[&str] = match d.code {
                "E0104" => &["ensures", ":: assumption"],
                "E0118" => &["action"],
                "E0119" => &["static attribute", "abstract attribute"],
                "E0120" => &["uses StoredJob as Job"],
                "E0122" | "E0123" => &["action"],
                _ => &["reachable P"],
            };
            assert!(named.iter().any(|n| help.contains(n)), "{name}: {help}");
        }
        let wanted = FROZEN.iter().find(|f| f.0 == name).unwrap().1;
        assert_eq!(found.into_iter().collect::<Vec<_>>(), wanted, "{name}");
    }
}

#[test]
fn migration_only_rewrites_assumes_and_the_old_spelling() {
    for ((name, old), (_, new)) in published().into_iter().zip(migrated()) {
        let new = without_acceptance(&new);
        // Those have their own test.
        if RESTATED.iter().any(|r| r.0 == name) {
            continue;
        }
        let mut added = 0;
        let mut new_lines = new.split('\n').peekable();
        for old_line in old.split('\n') {
            let expected = match old_line.trim_start().strip_prefix("assumes ") {
                Some(rest) => format!("{}ensures {rest}", &old_line[..old_line.len() - old_line.trim_start().len()]),
                None => respelled(old_line),
            };
            if new_lines.peek().is_some_and(|l| **l != expected && l.trim_start().starts_with(":: assumption \"")) {
                new_lines.next();
                added += 1;
            }
            assert_eq!(new_lines.next(), Some(expected.as_str()), "{name}");
        }
        assert_eq!(new_lines.next(), None, "{name}");
        let clauses = old.lines().filter(|l| l.trim_start().starts_with("assumes ")).count();
        assert_eq!(added, if name == "support" { 0 } else { clauses }, "{name}");
    }
}

#[test]
fn four_examples_restate_access_to_facts() {
    for (name, changes) in RESTATED {
        let old = published().into_iter().find(|x| x.0 == name).unwrap().1;
        let mut now: String = old.split_inclusive('\n').map(respelled).collect();
        for (before, after) in changes {
            assert_eq!(now.matches(before).count(), 1, "{name}: {before}");
            now = now.replacen(before, after, 1);
        }
        assert_eq!(now, without_acceptance(&example(name)), "{name}");
    }
}

/// The published sources rely on a success that nothing states. The clauses that state it are those of the
/// specification (D82), and nothing else was added there.
fn without_acceptance(src: &str) -> String {
    src.split_inclusive('\n').filter(|l| !l.trim_start().starts_with("accepts if ")).collect()
}

/// `(example, replace, with, code)`, first occurrence, in the order of `validate.py`.
/// The `startup` case names `ensures`, since the sources here are the migrated ones.
const MALFORMED: &[(&str, &str, &str, &str)] = &[
    ("queue", "attribute ~empty", "defines ~empty", "E0116"),
    ("queue", "action push():", "action push()", "E0106"),
    ("writing", "where self.", "when self.", "E0101"),
    ("writing", "where self.~hasOpenWriter(f)", "where self.~hasOpenWriter(f) where true", "E0101"),
    ("lookup", "binds item:", "let item:", "E0116"),
    ("lookup", "invokes fallible", "invokes otherwise", "E0103"),
    ("registration", "changes only new(result)", "changes only", "E0101"),
    ("registration", "action register", "constructor register", "E0116"),
    ("quarantine", "leaves(self.~Quarantined())", "leaves()", "E0102"),
    ("scoped", "among auth.*", "among", "E0101"),
    ("intent", "attribute ~ownedBy", "attribute ~ownedBy,", "E0101"),
    ("evidence", ":: evidence citation", ":: receipt citation", "E0108"),
    ("deployment", "closes entity *(Server)", "closes entity Server", "E0101"),
    ("batch", "Set[Ticket]", "Set[Ticket", "E0009"),
    ("intent", "        for some unique", "    for some unique", "E0008"),
    ("support", "checks Package.compliant without Package.inspected", "checks possible ok := true", "E0101"),
    ("evidence", "42, \"job_id\"", "0, \"job_id\"", "E0005"),
    ("inventory", "static attribute", "static global", "E0101"),
    ("startup", "    ensures", "   ensures", "E0007"),
    ("queue-policy", "\"No elements\"", "\"No elements\":\n        permits Queue.push invokes self", "E0101"),
    ("switches", "\"Fleet pause\"", "\"Fleet pause\":\n        blocks * invokes self", "E0101"),
    ("queue-policy", "blocks Client invokes self.reset", "only Queue.push changes Queue.~empty()", "E0116"),
    ("queue-both", "closed * changes Queue.~empty():", "closed changes Queue.~empty():", "E0101"),
    ("queue-both", "Queue.push changes Queue.~empty()", "permits Queue.push changes Queue.~empty()", "E0116"),
];

#[test]
fn validate_py_negatives() {
    assert_eq!(MALFORMED.len(), 24);
    for (name, from, to, code) in MALFORMED {
        let src = example(name);
        assert!(src.contains(from), "{name}: {from}");
        let found = codes(&src.replacen(from, to, 1));
        assert_eq!(found.first(), Some(code), "{name}: {from} -> {to}: {found:?}");
    }
}

#[test]
fn validate_py_positives() {
    accept(&example("intent").replace(":=\n", ":= # continued goal\n\n"));
    accept(&example("writing").replace("where self.~hasOpenWriter(f):", "where\n        self.~hasOpenWriter(f):"));
    accept(&example("queue-policy").replace("\"No elements\"", "\"No elements\"\n        :: evidence shell(\"flag\")"));
}

#[test]
fn validate_py_action_inventories() {
    for (verb, target) in
        [("changes", "Flag.~value()"), ("creates", "Job"), ("invokes", "Ledger.commit"), ("generates", "Audit(*)")]
    {
        let header = format!("closed * {verb} {target}:\n");
        let entry = format!("Service.run {verb} {target}\n");
        accept(&format!(
            "{header}    {entry}        :: evidence citation(\"app\", 1, \"run\")\n    :: evidence exhaustive shell(\"verify\")\n"
        ));
        accept(&format!("{header}    pass\n"));
        reject(&entry, "E0116");
    }
}
