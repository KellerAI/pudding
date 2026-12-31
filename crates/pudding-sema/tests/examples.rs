//! The examples of the specification.

use pudding_sema::{analyze, analyze_sources, core::Model, Analysis};
use std::path::PathBuf;

fn examples() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

fn shown(a: &Analysis) -> String {
    let lines = a.diagnostics.iter().map(|d| {
        let source = a.sources.get(d.span.file.0 as usize);
        source.map_or(d.message.clone(), |s| pudding_util::span::render(d, &s.name, &s.text))
    });
    lines.collect::<Vec<_>>().join("\n")
}

fn model(a: Analysis) -> Model {
    let text = shown(&a);
    a.model.unwrap_or_else(|| panic!("{text}"))
}

fn example(name: &str, root: Option<&str>) -> Model {
    model(analyze(examples().join(name), root))
}

#[test]
fn every_example_is_well_formed() {
    let mut count = 0;
    let mut problems = String::new();
    let mut names: Vec<_> = std::fs::read_dir(examples()).unwrap().map(|e| e.unwrap().path()).collect();
    names.retain(|p| p.extension().is_some_and(|e| e == "pudding"));
    names.sort();
    for path in names {
        let a = analyze(&path, None);
        count += 1;
        match &a.model {
            None => problems += &format!("{}\n{}\n", path.display(), shown(&a)),
            // Rendering must not fail on any of them, and is deterministic.
            Some(m) => {
                assert!(m.scope_text().starts_with("root: file"));
                assert_eq!(m.to_json().to_compact(), analyze(&path, None).model.unwrap().to_json().to_compact());
            }
        }
    }
    assert!(problems.is_empty(), "{problems}");
    assert_eq!(count, 29);
}

#[test]
fn production_selects_operations_and_reports() {
    let m = example("production.pudding", Some("Production"));
    assert_eq!(m.root_name, "Production");
    let active: Vec<_> = m.owners.iter().filter(|o| o.active).map(|o| o.path.as_str()).collect();
    assert!(active.contains(&"services.Operations.Billing"), "{active:?}");
    assert!(active.contains(&"services.Reports"), "{active:?}");
    assert!(!active.contains(&"services.Preview"), "{active:?}");
    assert_eq!(m.policies.len(), 2);
}

fn design(alias: &str, included: &[&str], root: Option<&str>) -> Model {
    let services = std::fs::read_to_string(examples().join("services.pudding")).unwrap();
    let includes: String = included.iter().map(|m| format!("    includes {alias}.{m}\n")).collect();
    let main = format!("imports services as {alias}\n\nmodel Production:\n{includes}");
    model(analyze_sources(
        &[("/p/production.pudding", &main), ("/p/services.pudding", &services)],
        "/p/production.pudding",
        root,
    ))
}

#[test]
fn an_import_alias_is_no_part_of_core() {
    let base = ["Operations", "Reports"];
    for root in [None, Some("Production")] {
        let a = design("svc", &base, root).to_json().to_pretty();
        assert_eq!(a, design("renamed", &base, root).to_json().to_pretty());
        assert!(!a.contains("svc"));
    }
}

#[test]
fn including_preview_adds_exactly_one_grant() {
    let ids = |m: &Model| m.policies.iter().map(|p| p.id.clone()).collect::<Vec<_>>();
    let before = design("svc", &["Operations", "Reports"], Some("Production"));
    let after = design("svc", &["Operations", "Reports", "Preview"], Some("Production"));
    let mut added = ids(&after);
    added.retain(|p| !ids(&before).contains(p));
    assert_eq!(added, ["services.Preview#permits[1]"]);
    assert_eq!(after.policies.len(), before.policies.len() + 1);
}

#[test]
fn roles_resolve_to_the_selected_implementations() {
    let m = example("roles.pudding", None);
    let ends = |a: &str, b: &str| a.rsplit('.').next() == Some(b);
    for (role, by) in [("Job", "StoredJob"), ("Principal", "Account")] {
        let found = m.roles.iter().any(|r| ends(&r.role, role) && ends(&r.implementation, by));
        assert!(found, "{role} = {by} in {:?}", m.role_lines());
    }
}
