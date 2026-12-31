//! What Core says about small designs.

use pudding_sema::analyze_sources;
use pudding_sema::core::*;

fn design(source: &str, root: Option<&str>) -> Model {
    let a = analyze_sources(&[("/m/main.pudding", source)], "/m/main.pudding", root);
    let messages: Vec<_> = a.diagnostics.iter().map(|d| format!("{}: {}", d.code, d.message)).collect();
    a.model.unwrap_or_else(|| panic!("{messages:#?}"))
}

fn method<'a>(m: &'a Model, path: &str) -> &'a Method {
    m.methods.iter().find(|x| x.path == path).unwrap_or_else(|| panic!("no action {path}"))
}

fn lines<T>(list: &[Clause<T>]) -> Vec<String> {
    list.iter().map(|c| format!("{} {}", c.id, c.text)).collect()
}

/// Two stores that bind the role `Key` differently.
const STORES: &str = r#"
abstract entity Key:
    abstract attribute live(self)
entity RedKey(Key):
    attribute live(self) := opaque "Live"
entity BlueKey(Key):
    attribute live(self) := true

abstract entity Store:
    abstract attribute ~has(self, k: Key)
    requires ~full := for all Key(k): self.~has(k)
    requires ~plain := !self.~shut()
    attribute ~shut(self) := opaque "Closed"
    abstract action put(k: Key) returns Key:
        rejects if self.~has(k)
        ensures done := result = k

entity RedStore(Store):
    uses RedKey as Key
    attribute ~has(self, k: Key) := opaque "Red"
    override action put(item: Key) returns Key:
        changes only self.~has(item)
        rejects if !item.live()

entity BlueStore(Store):
    uses BlueKey as Key
    attribute ~has(self, k: Key) := for some Key(j): j = k and j.live()
    override action put(k: Key) returns Key:
        changes nothing

entity User:
    action go(s: Store):
        never invokes s.*
"#;

#[test]
fn heirs_with_different_roles_get_their_own_copies() {
    let m = design(STORES, None);
    let full: Vec<_> = m.claims_named("Store.full").map(|c| (c.id.as_str(), c.text.as_str())).collect();
    assert!(full.contains(&("Store.full@RedStore", "requires for all RedKey(k): self.~has(k)")), "{full:?}");
    assert!(full.contains(&("Store.full@BlueStore", "requires for all BlueKey(k): self.~has(k)")), "{full:?}");
    // Text without the role is shared by all heirs.
    let plain: Vec<_> = m.claims_named("Store.plain").collect();
    assert_eq!(plain.len(), 1);
    assert_eq!(plain[0].covers.concrete.len(), 2);
    assert!(plain[0].covers.unknown);
}

#[test]
fn copies_cover_every_receiver_once() {
    let m = design(STORES, None);
    let copies: Vec<_> = m.claims_named("Store.full").collect();
    let mut concrete: Vec<_> = copies.iter().flat_map(|c| c.covers.concrete.clone()).collect();
    concrete.sort();
    let store = m.types.iter().find(|t| t.path == "Store").unwrap();
    let mut all = m.entity(store.id).unwrap().concrete.clone();
    all.sort();
    assert_eq!(concrete, all);
    assert!(copies.iter().any(|c| c.covers.unknown), "unknown descendants of Store need the clause too");
}

#[test]
fn an_override_conjoins_clauses_over_shared_variables() {
    let m = design(STORES, None);
    let red = method(&m, "RedStore.put");
    // The parent calls the parameter `k`, the child `item`.
    assert_eq!(
        lines(&red.contract.rejects),
        ["Store.put#rejects[1] rejects if self.~has(item)", "RedStore.put#rejects[1] rejects if !item.live()"]
    );
    assert_eq!(lines(&red.contract.ensures), ["Store.put.done ensures result = item"]);
    assert_eq!(lines(&red.contract.frames), ["RedStore.put#changes[1] changes only self.~has(item)"]);
    let parent = red.parent_contract.as_ref().unwrap();
    assert_eq!(parent.rejects.len(), 1);
    assert!(parent.frames.is_empty());
    assert_eq!(m.ty_text(&m.var(red.params[0]).ty), "RedKey");
    assert_eq!(m.slot(red.slot).implementations.len(), 3);
}

#[test]
fn abstract_relations_point_to_their_realizations() {
    let m = design(STORES, None);
    let has = m.relations.iter().find(|r| r.path == "Store.has").unwrap();
    assert!(matches!(has.definition, Definition::Abstract));
    for (ty, by) in [("RedStore", "RedStore.has"), ("BlueStore", "BlueStore.has")] {
        let ty = m.types.iter().find(|t| t.path == ty).unwrap().id;
        assert_eq!(m.relation(m.realization(has.id, ty)).path, by);
    }
}

#[test]
fn an_inherited_method_keeps_its_declaring_owner() {
    let source = "entity Account:\n    attribute ~off(self) := opaque \"Off\"\n    action suspend():\n        changes only self.~off()\nentity Premium(Account):\n    action extra():\n        pass\n";
    let m = design(source, None);
    let inherited = method(&m, "Premium.suspend");
    assert_eq!(m.owner(inherited.declared_by).path, "Account");
    assert_eq!(m.owner(inherited.owner).path, "Premium");
    assert_eq!(inherited.contract.frames[0].id, "Account.suspend#changes[1]");
    assert!(inherited.parent_contract.is_none());
    let extra = method(&m, "Premium.extra");
    assert_eq!(m.owner(extra.declared_by).path, "Premium");
}

#[test]
fn claims_are_timed_by_their_guards() {
    let source = r#"
entity Job:
    attribute fixed(self) := opaque "Fixed"
    attribute ~on(self) := opaque "On"
    requires stable := self.fixed()
    requires ~world := self.~on()
    requires ~start := self.~on() if first
    requires ~arrival := self.~on() if self.fixed() and new(self)
    requires ~either := self.~on() if (first or new(self))
    requires ~pair := self.~on() if old(self.~on())
    requires ~mixed := new(self) if first
    requires reach := reachable self.~on()
effect Ping(j: Job):
    requires j.~on()
"#;
    let m = design(source, None);
    let of = |id: &str| m.claims_named(id).next().unwrap_or_else(|| panic!("no claim {id}")).timing;
    let wanted = [
        ("Job.stable", Timing::Stable),
        ("Job.world", Timing::World),
        ("Job.start", Timing::Start),
        ("Job.arrival", Timing::Arrival),
        ("Job.either", Timing::StartOrArrival),
        ("Job.pair", Timing::Step),
        ("Job.mixed", Timing::Step),
        ("Job.reach", Timing::Behavior),
        ("Ping#requires[1]", Timing::Attempt),
    ];
    for (id, timing) in wanted {
        assert_eq!(of(id), timing, "{id}");
    }
}

#[test]
fn a_given_owes_its_unique_match() {
    let source = "entity Job:\n    attribute ~has(self, j: Job) := opaque \"H\"\n    given ~peer: some unique Job(j) where self.~has(j)\n    given ~all: all Job(j) where self.~has(j)\n    requires ~p := self.~all contains self.~peer\n";
    let source = source.replace("~all", "~peers");
    let m = design(&source, None);
    let goals: Vec<_> = m.claims.iter().filter(|c| c.id.ends_with("#given")).map(|c| c.text.as_str()).collect();
    assert_eq!(goals, ["requires for some unique Job(j): self.~has(j)"]);
    assert!(m.relations.iter().any(|r| r.path == "Job.peers" && r.kind == RelationKind::View));
}

#[test]
fn clause_ids_count_within_each_kind() {
    let source = "blocks * creates Job\nentity Job:\n    action go():\n        ensures true\n        requires true\n        ensures named := true\n        ensures false\n        blocks:\n            tree invokes Job\n            Job.go creates Job\n";
    let m = design(source, None);
    assert_eq!(m.policies[0].id, "root#blocks[1]");
    let go = &method(&m, "Job.go").contract;
    let ids: Vec<_> = go.ensures.iter().map(|c| c.id.as_str()).collect();
    assert_eq!(ids, ["Job.go#ensures[1]", "Job.go.named", "Job.go#ensures[3]"]);
    let ids: Vec<_> = go.policies.iter().map(|p| p.id.as_str()).collect();
    assert_eq!(ids, ["Job.go#blocks[1]", "Job.go#blocks[2]"]);
}

/// Issue 16: naming the first of two requirements renumbers nothing, whatever stands between them.
#[test]
fn naming_a_requirement_leaves_the_number_of_the_next() {
    for first in ["true", "named := true"] {
        let source = format!(
            "entity Queue:\n    action submit():\n        requires {first}\n        ensures true\n        requires true\n"
        );
        let m = design(&source, None);
        let submit = &method(&m, "Queue.submit").contract;
        assert_eq!(submit.requires[1].id, "Queue.submit#requires[2]", "{first}");
        assert_eq!(submit.ensures[0].id, "Queue.submit#ensures[1]", "{first}");
    }
}

/// `--model` finds a model by its path in the entry file, and by the ID that reports show for it.
#[test]
fn a_model_is_selected_by_its_canonical_id_too() {
    let dir = std::env::temp_dir().join(format!("pudding-sema-canonical-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("services.pudding"), "model Operations:\n    entity Job:\n        pass\n").unwrap();
    std::fs::write(dir.join("main.pudding"), "imports services as svc\n").unwrap();
    let root = |name: &str| pudding_sema::analyze(&dir.join("main.pudding"), Some(name)).model.map(|m| m.root_name);
    assert_eq!(root("svc.Operations").as_deref(), Some("services.Operations"));
    assert_eq!(root("services.Operations").as_deref(), Some("services.Operations"));
    for none in ["Operations", "services.Operations.Job", "services"] {
        assert_eq!(root(none), None, "{none}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn layout_and_parentheses_do_not_change_core() {
    let a = "entity Job:\n    attribute ~on(self) := opaque \"On\"\n    requires ~p := self.~on() and self.~on() if first\n";
    let b = "# Note\n\nentity Job:\n  attribute ~on(self) := opaque \"On\"\n\n  requires ~p := ((self.~on()) and (self.~on())) if (first)\n";
    assert_eq!(design(a, None).to_json().to_pretty(), design(b, None).to_json().to_pretty());
}

#[test]
fn a_selected_model_keeps_the_gates_and_policies_around_it() {
    let source = r#"
guarded model Outer:
    permits * invokes self at self
    model Inner:
        action go():
            pass
    model Sibling:
        permits * invokes Inner
model Main:
    includes Outer.Inner
"#;
    let m = design(source, Some("Main"));
    let outer = m.owners.iter().find(|o| o.path == "Outer").unwrap();
    assert!(!outer.active);
    assert_eq!(outer.access, Access::Guarded);
    let ids: Vec<_> = m.policies.iter().map(|p| p.id.as_str()).collect();
    assert_eq!(ids, ["Outer#permits[1]"]);
    assert!(m.owners.iter().all(|o| o.path != "Outer.Sibling"));
}
