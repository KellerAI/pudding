//! The examples of the specification, trust, `--offline` and how programs are run.
mod common;
use common::*;
use pudding_evidence::*;
use pudding_util::Json;
use std::time::{Duration, Instant};

const PROGRAMS: [&str; 5] = ["verify-index", "check-result", "check-method", "list-api", "check-entity"];

fn evidence_example(double: &str) -> Project {
    let p = Project::new(&example("evidence.pudding"));
    PROGRAMS.iter().for_each(|n| p.double(n, double));
    let mut cited = "\n".repeat(41);
    cited.push_str("    return job_id in self.catalog\n");
    p.write("catalog.py", cited);
    p
}

#[test]
fn evidence_example_passes_with_doubles() {
    let p = evidence_example(EXHAUSTIVE);
    let r = p.check(&trusted());
    assert_eq!(r.items.len(), 6);
    assert!(r.accepted, "{:#?}", r.reasons);
    assert_eq!(statuses(&r), [Status::Passed; 6]);
    // The requirement on the abstract slot falls on the provider and is met by its check.
    let [q] = r.requirements.as_slice() else { panic!("{:?}", r.requirements) };
    assert_eq!((q.id.as_str(), q.provider.as_deref()), ("Directory.listed", Some("Catalog.listed")));
    assert_eq!(q.status, RequirementStatus::Met);
    assert!(q.detail.contains("verify-index"));
    let ids: Vec<&str> = r.items.iter().map(|i| i.id.as_str()).collect();
    for id in ["Catalog.listed", "Catalog.lookup", "Catalog.lookup#ensures[1]", "Catalog#closes-actions", "Catalog"] {
        assert!(ids.contains(&id), "{id} in {ids:?}");
    }
    assert_eq!(p.stored().len(), 6);
}

#[test]
fn queue_inventory_binds_its_rows() {
    let p = Project::new(&example("queue-inventory.pudding"));
    p.double("verify-writers", &format!("cp \"$PUDDING_CONTEXT\" context.json\n{EXHAUSTIVE}"));
    let r = p.check(&trusted());
    assert!(r.accepted, "{:?}", r.reasons);
    assert_eq!(r.items[0].coverage, Some(Coverage::Exhaustive));
    let context = Json::parse(&p.read("context.json")).unwrap();
    let rows = context.get("inventory_rows").and_then(Json::as_array).unwrap();
    let actors: Vec<_> = rows.iter().map(|r| r.get("actor").unwrap().as_str().unwrap()).collect();
    assert_eq!(actors, ["Queue.push", "Queue.pop"]);
    assert_eq!(context.get("version").unwrap().as_i64(), Some(2));
    assert_eq!(context.get("claim_id").unwrap().as_str(), Some("Queue#closed[1]"));
    let argv = context.get("annotation").unwrap().get("argv").unwrap().to_compact();
    assert_eq!(argv, r#"["verify-writers","Queue","empty"]"#);
    assert_eq!(context.get("review").unwrap().to_compact(), r#"{"depth":"all","mode":"graph"}"#);
    // Another row set is another claim.
    let source = p.read("main.pudding").replace("        Queue.pop changes Queue.~empty()\n", "");
    p.write("main.pudding", source);
    let r = p.check(&EvidenceOptions::default());
    assert_eq!(receipt_of(&r, "Queue#closed[1]").status, ReceiptStatus::Missing);
    assert_eq!(receipt_of(&r, "Queue#closed").status, ReceiptStatus::Stale);
}

#[test]
fn without_doubles_programs_are_unavailable() {
    let p = Project::new(&example("queue-inventory.pudding"));
    let r = p.check(&trusted());
    assert_eq!(statuses(&r), [Status::Unavailable]);
    assert!(!r.accepted);
    p.write("tool", "not executable");
    p.write("main.pudding", example("queue-inventory.pudding").replace("\"verify-writers\"", "\"./tool\""));
    let r = p.check(&trusted());
    assert_eq!(statuses(&r), [Status::Unavailable]);
    assert!(r.items[0].detail.as_ref().unwrap().contains("not executable"));
}

#[test]
fn without_trust_commands_are_blocked_and_citations_run() {
    let p = evidence_example("touch ran");
    let r = p.check(&EvidenceOptions::default());
    assert!(!r.accepted && !p.exists("ran"));
    assert_eq!(statuses(&r).iter().filter(|s| **s == Status::Blocked).count(), 5);
    let citation = r.items.iter().find(|i| i.annotation.contains("citation")).unwrap();
    assert_eq!(citation.status, Status::Passed);
    let blocked = r.items.iter().find(|i| i.status == Status::Blocked).unwrap();
    let help = blocked.detail.as_ref().unwrap();
    assert!(help.contains("--trust-evidence") && !help.contains("PUDDING_TRUST"), "{help}");
}

#[test]
fn offline_runs_nothing() {
    let p = evidence_example("touch ran");
    let r = p.check(&EvidenceOptions { offline: true, ..trusted() });
    assert!(statuses(&r).iter().all(|s| *s == Status::SkippedOffline));
    assert!(!r.accepted && !p.exists("ran") && p.stored().is_empty());
    // Looking at receipts runs nothing either.
    let a = p.analysis();
    inspect_receipts(a.model.as_ref().unwrap(), &a.sources, &trusted(), &SupportMap::new(), &p.runner());
    assert!(!p.exists("ran"));
}

#[test]
fn a_malformed_result_is_inconclusive() {
    let p = Project::new(&example("queue-inventory.pudding"));
    p.double("verify-writers", "echo '{' > \"$PUDDING_RESULT\"");
    let r = p.check(&trusted());
    assert_eq!(statuses(&r), [Status::Inconclusive]);
    assert!(r.items[0].detail.as_ref().unwrap().starts_with("malformed result"));
    assert_eq!(r.items[0].annotation, r#":: evidence exhaustive shell("verify-writers", "Queue", "empty")"#);
}

// ---- Execution ----

fn one(program_and_args: &str) -> Project {
    let note = format!("        :: evidence shell({program_and_args})\n");
    Project::new(&format!(
        "entity Q:\n    attribute ~e(self) := opaque \"E\"\n    requires ~safe := self.~e() or !self.~e()\n{note}"
    ))
}

#[test]
fn arguments_are_literal() {
    let p = one(r#""show", "a b", "it's \"q\"", "$HOME", "; touch oops", "*", "`id`", "", "--x=\\n""#);
    p.double("show", "for a in \"$@\"; do printf '<%s>\\n' \"$a\"; done > args");
    assert!(p.check(&trusted()).accepted);
    assert_eq!(p.read("args"), "<a b>\n<it's \"q\">\n<$HOME>\n<; touch oops>\n<*>\n<`id`>\n<>\n<--x=\\n>\n");
    assert!(!p.exists("oops"));
}

#[test]
fn a_timeout_ends_the_whole_process_group() {
    let p = one(r#""slow""#);
    // The grandchild would keep the pipes open and write the marker.
    p.double("slow", "(sleep 2; touch survived) &\nsleep 30");
    let start = Instant::now();
    let r = p.check(&EvidenceOptions { timeout: Duration::from_millis(200), ..trusted() });
    assert!(start.elapsed() < Duration::from_secs(2), "{:?}", start.elapsed());
    assert_eq!(statuses(&r), [Status::Inconclusive]);
    std::thread::sleep(Duration::from_millis(2300));
    assert!(!p.exists("survived"));
}

#[test]
fn large_output_does_not_block() {
    let p = one(r#""loud""#);
    p.double("loud", "head -c 20000000 /dev/zero\nhead -c 20000000 /dev/zero >&2\necho the reason >&2\nexit 3");
    let r = p.check(&trusted());
    assert_eq!(statuses(&r), [Status::Failed]);
    assert_eq!(r.items[0].detail.as_deref(), Some("exit status 3: the reason"));
}

#[test]
fn checks_run_beside_the_declaring_file() {
    let p = Project::new("imports parts.store as store\n\nmodel Main:\n    includes store.Disk\n");
    p.write("parts/store.pudding", "model Disk:\n    entity B:\n        attribute ~e(self) := opaque \"E\"\n            :: evidence shell(\"./here\")\n");
    script(&p.dir().join("parts/here"), "pwd -P > where");
    let r = p.check(&trusted());
    assert!(r.accepted && r.items.len() == 1, "{:?}", r.reasons);
    assert_eq!(p.read("parts/where").trim(), p.dir().join("parts").display().to_string());
}

#[test]
fn a_fake_runner_can_be_injected() {
    struct Fake;
    impl Runner for Fake {
        fn run(&self, i: &Invocation) -> Outcome {
            assert_eq!(i.argv, ["anything", "x"]);
            Outcome { end: runner::End::Exited(1), result: None, stdout: b"no".to_vec(), stderr: vec![] }
        }
    }
    let p = one(r#""anything", "x""#);
    let a = p.analysis();
    let r = evaluate_with(a.model.as_ref().unwrap(), &a.sources, &trusted(), &SupportMap::new(), &Fake);
    assert_eq!(statuses(&r), [Status::Failed]);
}

#[test]
fn citations() {
    let source = |args: &str| {
        format!("entity Q:\n    attribute ~e(self) := opaque \"E\"\n        :: evidence citation({args})\n")
    };
    let p = Project::new("");
    p.write("notes.txt", "first\nthe  Second line\r\nlast");
    p.write("binary", [b'a', 0xff, b'\n']);
    let cases = [
        (r#""notes.txt", 2, "Second", "the  ""#, Status::Passed),
        (r#""notes.txt", 3, "last""#, Status::Passed),
        (r#""notes.txt", 1, "Second""#, Status::Failed),
        (r#""notes.txt", 2, "second""#, Status::Failed),
        (r#""notes.txt", 2, "the Second""#, Status::Failed),
        (r#""notes.txt", 2, "Second", "absent""#, Status::Failed),
        (r#""notes.txt", 4, "last""#, Status::Failed),
        (r#""missing.txt", 1, "x""#, Status::Unavailable),
        (r#""binary", 1, "a""#, Status::Failed),
    ];
    for (args, wanted) in cases {
        p.write("main.pudding", source(args));
        let r = p.check(&EvidenceOptions::default());
        assert_eq!(statuses(&r), [wanted], "{args}: {:?}", r.items[0].detail);
        assert_eq!(r.accepted, wanted == Status::Passed);
    }
}

/// D90: what counts is where the file lies, not how the path looks.
#[test]
fn citations_stay_inside_the_project() {
    let p = Project::new("imports design.parts as parts\n\nmodel Main:\n    includes parts.Disk\n");
    let cite = |file: &str| {
        let model = "model Disk:\n    entity B:\n        attribute ~e(self) := opaque \"E\"\n";
        p.write("design/parts.pudding", format!("{model}            :: evidence citation(\"{file}\", 1, \"x\")\n"));
    };
    let outside = p.dir().parent().unwrap().join("secret");
    std::fs::write(&outside, "x").unwrap();
    p.write("lib/code.py", "x");
    cite("near");
    std::os::unix::fs::symlink(&outside, p.dir().join("design/link")).unwrap();
    std::os::unix::fs::symlink(outside.parent().unwrap(), p.dir().join("design/up")).unwrap();
    std::os::unix::fs::symlink("../lib/code.py", p.dir().join("design/near")).unwrap();
    let blocked = Status::Blocked;
    for (file, wanted) in [
        ("../lib/code.py", Status::Passed),
        ("near", Status::Passed),
        ("up/src/lib/code.py", Status::Passed),
        ("../../secret", blocked),
        ("link", blocked),
        ("up/secret", blocked),
        // Nothing is said about files out there.
        ("../../absent", blocked),
        ("../absent", Status::Unavailable),
        ("..", Status::Unavailable),
    ] {
        cite(file);
        // Trust in commands does not widen it.
        for options in [EvidenceOptions::default(), trusted()] {
            let r = p.check(&options);
            assert_eq!(statuses(&r), [wanted], "{file}: {:?}", r.items[0].detail);
            assert_eq!(r.accepted, wanted == Status::Passed);
        }
    }
    // A receipt does not lead out of the project either.
    cite("near");
    assert!(p.check(&trusted()).accepted);
    std::fs::remove_file(p.dir().join("design/near")).unwrap();
    std::os::unix::fs::symlink(&outside, p.dir().join("design/near")).unwrap();
    let r = p.check(&trusted());
    assert_eq!((statuses(&r), r.receipts[0].status), (vec![blocked], ReceiptStatus::Stale));
    assert_eq!(r.receipts[0].detail, "input near cannot be read");
}

/// Every annotation and claim in the repository can be identified by content.
#[test]
fn subjects_of_the_whole_corpus() {
    fn collect(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        for e in std::fs::read_dir(dir).unwrap() {
            let path = e.unwrap().path();
            if path.is_dir() {
                collect(&path, out);
            } else if path.extension().is_some_and(|e| e == "pudding") {
                out.push(path);
            }
        }
    }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut files = vec![];
    ["examples", "tests"].iter().for_each(|d| collect(&root.join(d), &mut files));
    let mut count = 0;
    for f in files {
        let a = pudding_sema::analyze(&f, None);
        let Some(m) = &a.model else { continue };
        let clauses = m.methods.iter().flat_map(|m| &m.contract.ensures).map(|c| (c.id.clone(), None));
        let claims = m.claims.iter().map(|c| (c.id.clone(), None)).chain(clauses);
        for (id, span) in claims.chain(m.annotations.iter().map(|a| (a.target.clone(), Some(a.span)))) {
            let s = subject::describe(m, &a.sources, &id, span);
            assert!(!s.text.is_empty() && !s.text.starts_with("unidentified"), "{}: {s:?}", f.display());
            let options = EvidenceOptions { scope: vec![id.clone()], offline: true, ..Default::default() };
            let r = evaluate(m, &a.sources, &options, &SupportMap::new());
            assert!(!r.reasons.iter().any(|x| x.contains("is named")), "{}: {id}: {:?}", f.display(), r.reasons);
            count += 1;
        }
    }
    assert!(count > 200, "{count}");
}

#[test]
fn annotations_outside_core_are_identified_by_their_source() {
    let source = "abstract entity Store:\n    pass\nentity Disk(Store):\n    pass\nentity Tape(Store):\n    pass\n\nmodel M:\n    uses Disk as Store\n        :: evidence shell(\"bound\")\n";
    let p = Project::new(source);
    p.double("bound", "exit 0");
    let r = p.check(&trusted());
    assert!(r.accepted, "{:?}", r.reasons);
    p.write("main.pudding", source.replace("uses Disk", "uses Tape"));
    let r = p.check(&EvidenceOptions::default());
    assert_eq!(r.receipts.iter().find(|x| x.annotation.is_some()).unwrap().status, ReceiptStatus::Missing);
}
