//! Who may do what, in the examples, the shared corpus and small designs.

use pudding_sema::analyze;
use pudding_sema::analyze_sources;
use pudding_sema::authority::*;
use pudding_sema::codes;
use pudding_sema::core::*;
use pudding_util::{toml_lite, Json};
use std::path::PathBuf;

const CHANGES: Verb = Verb::Changes;
const CREATES: Verb = Verb::Creates;
const INVOKES: Verb = Verb::Invokes;
const GENERATES: Verb = Verb::Generates;

fn repository(path: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..").join(path)
}

fn load(path: &str, root: Option<&str>) -> Model {
    let a = analyze(repository(path), root);
    let messages: Vec<_> = a.errors().map(|d| d.message.clone()).collect();
    a.model.unwrap_or_else(|| panic!("{path}: {messages:#?}"))
}

fn design(source: &str) -> Model {
    let a = analyze_sources(&[("/m/main.pudding", source)], "/m/main.pudding", None);
    let messages: Vec<_> = a.errors().map(|d| format!("{}: {}", d.code, d.message)).collect();
    a.model.unwrap_or_else(|| panic!("{messages:#?}\n{source}"))
}

/// Without the entities that stand for undeclared heirs elsewhere (D94).
fn declared(m: &Model) -> Authority<'_> {
    Authority::with(m, Options { declared: true, ..Options::default() })
}

/// `*` external actors, `Owner.?` its unknown methods, otherwise a method.
fn actor(m: &Model, name: &str) -> Actor {
    if name == "*" {
        return Actor::External;
    }
    if let Some(owner) = name.strip_suffix(".?") {
        return Actor::Unknown(
            m.owners
                .iter()
                .find(|o| o.path == owner && o.kind != OwnerKind::File)
                .unwrap_or_else(|| panic!("no owner {owner}"))
                .id,
        );
    }
    Actor::Method(m.methods.iter().find(|x| x.path == name).unwrap_or_else(|| panic!("no action {name}")).id)
}

fn relation(m: &Model, name: &str) -> RelId {
    m.relations.iter().find(|r| r.path == name).unwrap_or_else(|| panic!("no attribute {name}")).id
}

fn target(m: &Model, verb: Verb, name: &str) -> Target {
    fn found<T>(item: Option<T>, name: &str) -> T {
        item.unwrap_or_else(|| panic!("no target {name}"))
    }
    match verb {
        Verb::Changes => Target::Relation(relation(m, name)),
        Verb::Creates => Target::New(found(m.types.iter().find(|t| t.path == name), name).id),
        Verb::Generates => Target::Effect(found(m.effects.iter().find(|e| e.path == name), name).id),
        Verb::Invokes => match actor(m, name) {
            Actor::Method(id) => Target::Method(id),
            Actor::Unknown(o) => Target::Unknown(o),
            Actor::External => panic!("external actors are not called"),
        },
    }
}

fn admitted(a: &Authority, who: &str, verb: Verb, what: &str) -> String {
    let m = a.model();
    a.admitted(actor(m, who), verb, target(m, verb, what)).text(m)
}

fn listed(a: &Authority, who: &str, verb: Verb, what: &str) -> String {
    let m = a.model();
    a.listed(actor(m, who), verb, target(m, verb, what)).text(m)
}

fn who(a: &Authority, verb: Verb, what: &str, inventories: bool) -> Vec<String> {
    let all = a.direct_actors(verb, target(a.model(), verb, what)).into_iter();
    all.filter(|d| !inventories || !d.inventory.is_never()).map(|d| a.actor_path(d.actor)).collect()
}

fn places(a: &Authority, list: &[Place]) -> Vec<String> {
    list.iter().map(|p| p.text(a.model())).collect()
}

fn opened() -> Options {
    Options { open_inventories: true, ..Options::default() }
}

fn without(ids: &[&str]) -> Options {
    Options { without: ids.iter().map(|s| s.to_string()).collect(), ..Options::default() }
}

// ---- Examples ----

#[test]
fn preview_needs_both_gates() {
    let run = "Operations.Billing.Ledger.summary";
    // The published models declare no methods of their own, so ask for their unknown ones.
    let m = load("examples/services.pudding", None);
    let a = Authority::new(&m);
    assert_eq!(admitted(&a, "Reports.?", INVOKES, run), "always");
    assert_eq!(admitted(&a, "Preview.?", INVOKES, run), "never");
    let x = a.admission(actor(&m, "Preview.?"), INVOKES, target(&m, INVOKES, run));
    let gates: Vec<_> = x
        .gates
        .iter()
        .map(|g| (m.item_path(g.item), g.grants.iter().map(|r| r.id.as_str()).collect::<Vec<_>>()))
        .collect();
    assert_eq!(gates, [("Operations", vec![]), ("Operations.Billing", vec!["Preview#permits[1]"])]);
    let json = a.admission_json(actor(&m, "Preview.?"), INVOKES, target(&m, INVOKES, run));
    assert_eq!(json.get("admitted").and_then(Json::as_str), Some("never"));
    assert_eq!(json.get("gates").and_then(Json::as_array).map(<[Json]>::len), Some(2));
    // Neither passes the gate of the private method.
    assert_eq!(admitted(&a, "Reports.?", INVOKES, "Operations.Billing.Ledger.erase"), "never");

    let m = load("examples/production.pudding", Some("Production"));
    let a = Authority::new(&m);
    assert_eq!(admitted(&a, "services.Reports.?", INVOKES, &format!("services.{run}")), "always");
    assert!(m.owners.iter().all(|o| !o.path.ends_with("Preview")));
    assert!(!a.to_json().to_compact().contains("Preview"));
}

#[test]
fn vault_creates_and_worker_uses() {
    let m = load("examples/permissions.pudding", None);
    let a = declared(&m);
    assert_eq!(who(&a, CREATES, "Key", false), ["Key.use", "unknown actions of Vault", "unknown actions of Key"]);
    assert_eq!(admitted(&a, "Worker.?", CREATES, "Key"), "never");
    assert_eq!(admitted(&a, "Worker.?", INVOKES, "Key.use"), "always");
    assert_eq!(admitted(&a, "Vault.?", INVOKES, "Key.use"), "never");
    assert_eq!(admitted(&a, "*", INVOKES, "Key.use"), "never");
    // The grant names `use` only.
    assert_eq!(admitted(&a, "Worker.?", INVOKES, "Key.?"), "never");
    // The relationship is stable, so nothing changes it, and mentioning it takes no authority (D72).
    assert!(!a.targets(CHANGES).contains(&target(&m, CHANGES, "Key.holds")));
}

#[test]
fn a_switch_has_one_source_of_change() {
    let m = load("examples/switches.pudding", None);
    let a = Authority::new(&m);
    assert_eq!(who(&a, CHANGES, "Operations.paused", true), ["Operations.maintenance"]);
    let all = ["Operations.maintenance", "Operations.schedule", "unknown actions of Operations"];
    assert_eq!(who(&a, CHANGES, "Operations.paused", false), all);
    assert_eq!(who(&Authority::with(&m, opened()), CHANGES, "Operations.paused", true), all);
    assert!(a.findings().is_empty());
}

#[test]
fn three_queue_designs() {
    let table = |file: &str| {
        let m = load(file, None);
        let a = Authority::new(&m);
        let open = Authority::with(&m, opened());
        let changes = |a: &Authority| who(a, CHANGES, "Queue.empty", true);
        (changes(&a), changes(&open), admitted(&a, "Client.?", INVOKES, "Queue.reset"))
    };
    let two = ["Queue.push", "Queue.pop"].map(String::from).to_vec();
    let all = ["Queue.push", "Queue.pop", "Queue.reset", "unknown actions of Queue"].map(String::from).to_vec();
    assert_eq!(table("examples/queue-policy.pudding"), (all.clone(), all.clone(), "never".into()));
    assert_eq!(table("examples/queue-both.pudding"), (two.clone(), all.clone(), "never".into()));
    let m = load("examples/queue-inventory.pudding", None);
    assert_eq!(who(&Authority::new(&m), CHANGES, "Queue.empty", true), two);
    assert_eq!(who(&Authority::with(&m, opened()), CHANGES, "Queue.empty", true), all);
}

#[test]
fn quarantine_blocks_only_quarantined_agents() {
    let m = load("examples/quarantine.pudding", None);
    let a = Authority::new(&m);
    // An undeclared method may be static, and then it acts for no agent (answer 10).
    let condition = "not {self.~Quarantined() where self = actor}";
    let undeclared = "not {actor is a Agent and self.~Quarantined() where self = actor}";
    for (who, condition) in [("Agent.flag", condition), ("Agent.release", condition), ("Agent.?", undeclared)] {
        for what in ["Network.send", "Network.?"] {
            assert_eq!(admitted(&a, who, INVOKES, what), condition, "{who} {what}");
        }
    }
    assert_eq!(admitted(&a, "*", INVOKES, "Network.send"), "always");
    assert_eq!(who(&a, CHANGES, "Agent.Quarantined", true), ["Agent.flag", "Agent.release"]);
    assert_eq!(who(&a, CHANGES, "Agent.flagged", true), ["Agent.flag", "Agent.clearFlag"]);
    // The condition in a form that the verifier can take apart.
    let d = a.admitted(actor(&m, "Agent.flag"), INVOKES, target(&m, INVOKES, "Network.send"));
    let dnf = d.dnf();
    let [clause] = dnf.as_slice() else { panic!("{dnf:?}") };
    let [(false, x)] = clause.as_slice() else { panic!("{clause:?}") };
    assert_eq!(x.source, "Agent.Quarantined#blocks[1]");
    assert!(matches!(x.bindings[..], [(_, Part::Actor)]) && x.free.is_empty());
    assert!(matches!(&x.tests[..], [Test::Holds(e)] if matches!(e.kind, ExprKind::Read(..))));
    let open = Authority::with(&m, without(&["Agent.Quarantined#blocks[1]"]));
    assert_eq!(admitted(&open, "Agent.flag", INVOKES, "Network.send"), "always");
}

#[test]
fn only_the_sink_stores() {
    let m = load("examples/storage.pudding", None);
    let a = Authority::new(&m);
    assert_eq!(who(&a, GENERATES, "DatabaseStorage", false), ["Sink.persist"]);
    // The assistant causes it through the sink, for its own blob only.
    let reply = actor(&m, "Assistant.reply");
    assert!(a.emits(reply).is_empty());
    assert_eq!(places(&a, &a.effects(reply)), ["DatabaseStorage(b)"]);
    let storage = target(&m, GENERATES, "DatabaseStorage");
    let found = a.routes(GENERATES, storage, 1, 100);
    assert!(!found.truncated);
    let names = |r: &Route| r.actors.iter().map(|x| a.actor_path(*x)).collect::<Vec<_>>();
    assert_eq!(names(&found.routes[0]), ["Sink.persist"]);
    assert_eq!(found.routes[0].action.required_by, ["Sink.persist#generates[1]"]);
    let required: Vec<_> = found.routes.iter().filter(|r| r.links.iter().any(|l| !l.required_by.is_empty())).collect();
    assert_eq!(required.len(), 1);
    assert_eq!(names(required[0]), ["Assistant.reply", "Sink.persist"]);
    assert_eq!(required[0].links[0].required_by, ["Assistant.reply#invokes[1]"]);
    let json = a.routes_json(&found);
    assert_eq!(json.get("routes").and_then(Json::as_array).map(<[Json]>::len), Some(found.routes.len()));
    assert!(found.routes.len() > 2, "others are authorized to call the sink");
}

#[test]
fn a_viewer_declares_its_guarded_dependency() {
    let m = load("examples/display.pudding", None);
    let a = declared(&m);
    assert_eq!(admitted(&a, "Viewer.display", INVOKES, "Authorizer.check"), "always");
    assert_eq!(admitted(&a, "Job.?", INVOKES, "Authorizer.check"), "never");
    // `invokes only` pins the receiver and the argument.
    let calls = a.calls(actor(&m, "Viewer.display"));
    assert_eq!(calls.len(), 1);
    assert_eq!(calls[0].args.iter().map(|p| p.text(&m)).collect::<Vec<_>>(), ["auth", "job"]);
    assert!(a.findings().is_empty() && a.diagnostics().is_empty());
}

#[test]
fn a_sealed_private_entity_has_no_unknown_methods() {
    let m = load("examples/evidence.pudding", None);
    let a = Authority::new(&m);
    let catalog = m.owners.iter().find(|o| o.path == "Catalog").unwrap().id;
    assert!(a.has_sealed_methods(catalog) && !a.actors().contains(&Actor::Unknown(catalog)));
    assert_eq!(admitted(&a, "Directory.?", INVOKES, "Catalog.lookup"), "never");
    let open = Authority::with(&m, without(&["Catalog#closes-actions"]));
    assert!(open.actors().contains(&Actor::Unknown(catalog)));
    assert!(Authority::with(&m, opened()).actors().contains(&Actor::Unknown(catalog)));
}

#[test]
fn examples_ask_for_nothing_forbidden() {
    let mut seen = 0;
    for f in std::fs::read_dir(repository("examples")).unwrap() {
        let path = f.unwrap().path();
        if path.extension().is_none_or(|e| e != "pudding") {
            continue;
        }
        let Some(m) = analyze(&path, None).model else { continue };
        let a = Authority::new(&m);
        assert!(a.findings().is_empty(), "{}: {:?}", path.display(), a.findings());
        assert_eq!(a.to_json().to_pretty(), Authority::new(&m).to_json().to_pretty());
        seen += 1;
    }
    assert!(seen >= 25, "only {seen} examples");
}

// ---- Decisions ----

/// D80: an heir changes an inherited fact through what it inherits and through what it adds.
#[test]
fn inherited_facts_change_through_every_action_of_an_heir() {
    let suspended = "Account.suspended";
    let m = load("tests/decisions/Q17a-inherited-writes/undelegated.pudding", None);
    let a = Authority::new(&m);
    let may = |who: &str| a.may_change(actor(&m, who), relation(&m, suspended));
    assert!(may("Account.suspend") && may("PremiumAccount.suspend"));
    assert!(may("PremiumAccount.reactivate") && may("PremiumAccount.?") && !may("*"));
    // The detour over an action of Account is no longer needed, nor is a grant for it.
    let m = load("tests/decisions/Q17a-inherited-writes/delegated.pudding", None);
    let a = Authority::new(&m);
    assert_eq!(admitted(&a, "PremiumAccount.reactivate", INVOKES, "Account.lift"), "always");
    assert!(a.may_change(actor(&m, "PremiumAccount.reactivate"), relation(&m, suspended)));
}

#[test]
fn private_methods_open_from_their_owner() {
    let m = load("tests/decisions/Q17b-private-method-grants/declared-in-owner.pudding", None);
    let a = Authority::new(&m);
    assert_eq!(admitted(&a, "Administrator.lock", INVOKES, "Account.suspend"), "always");
    // Whatever Account declares is inside, listed or not (D43). Everybody else needs a grant.
    assert_eq!(admitted(&a, "Account.?", INVOKES, "Account.suspend"), "always");
    assert_eq!(admitted(&a, "*", INVOKES, "Account.suspend"), "never");
    assert!(a.findings().is_empty());
}

#[test]
fn a_forbidden_required_call_is_a_finding() {
    let m = load("tests/decisions/Q17d-forbidden-calls/no-permission.pudding", None);
    let a = declared(&m);
    let all = a.findings();
    let [f @ Finding::ForbiddenRequiredAction { method, clause, obstacle, .. }] = all.as_slice() else {
        panic!("{all:?}")
    };
    assert_eq!(m.method(*method).path, "Administrator.lock");
    assert_eq!(clause, "Administrator.lock#invokes[1]");
    assert_eq!(*obstacle, Obstacle::Authority);
    assert!(f.is_certain());
}

#[test]
fn opening_inventories_keeps_policies() {
    let m = load("tests/decisions/Q14-open-inventories/baseline.pudding", None);
    let (a, open) = (Authority::new(&m), Authority::with(&m, opened()));
    let all = ["Vault.secure", "unknown actions of Vault"];
    assert_eq!(who(&a, CHANGES, "Vault.logged", true), ["Vault.secure"]);
    assert_eq!(who(&open, CHANGES, "Vault.logged", true), all);
    // No inventory bounds the other fact.
    assert_eq!(who(&a, CHANGES, "Vault.open", true), all);
    let m = load("examples/queue-both.pudding", None);
    assert_eq!(admitted(&Authority::with(&m, opened()), "Client.?", INVOKES, "Queue.reset"), "never");
}

// ---- Conformance rows 1 to 3 ----

#[test]
fn an_alias_changes_nothing_and_an_inclusion_does() {
    let of = |case: &str| load(&format!("tests/conformance/01-rename-and-include/{case}.pudding"), Some("Production"));
    let (before, renamed) = (of("before"), of("renamed"));
    let json = |m: &Model| Authority::new(m).to_json().to_pretty();
    assert_eq!(json(&before), json(&renamed));
    // The included model composes both ends of its grant, else it had no say over them (D41).
    let (before, included) = (of("composed/before"), of("composed/included"));
    assert_ne!(json(&before), json(&included));
    for (m, wanted) in [(&before, "never"), (&included, "always")] {
        let a = Authority::new(m);
        assert_eq!(admitted(&a, "services.Reports.run", INVOKES, "services.Store.save"), wanted);
        assert_eq!(a.findings().len(), usize::from(wanted == "never"));
    }
}

#[test]
fn an_inventory_takes_no_authority_away() {
    let m = load("tests/conformance/02-private-grant-issuer/before.pudding", None);
    assert_eq!(
        who(&declared(&m), CHANGES, "Safe.open", false),
        ["Safe.unlock", "Safe.inspect", "unknown actions of Safe"]
    );
    let m = load("tests/conformance/03-unlisted-writer/after.pudding", None);
    let a = declared(&m);
    assert!(a.may_change(actor(&m, "Queue.reset"), relation(&m, "Queue.empty")));
    assert_eq!(listed(&a, "Queue.reset", CHANGES, "Queue.empty"), "never");
    assert_eq!(listed(&Authority::with(&m, opened()), "Queue.reset", CHANGES, "Queue.empty"), "always");
    assert_eq!(
        listed(&Authority::with(&m, without(&["Queue#closed[1]"])), "Queue.reset", CHANGES, "Queue.empty"),
        "always"
    );
    // `never invokes *` leaves only what reset does itself, which the inventory excludes.
    let reset = actor(&m, "Queue.reset");
    assert!(a.calls(reset).is_empty());
    assert_eq!(places(&a, &a.reach(reset)), ["new Queue"]);
}

// ---- The 288 two-gate cases ----

#[test]
fn two_gate_cases() {
    let (mut counts, mut wrong) = ([0; 3], vec![]);
    let mut cases: Vec<PathBuf> =
        std::fs::read_dir(repository("tests/oracles/permissions/cases")).unwrap().map(|e| e.unwrap().path()).collect();
    cases.retain(|p| p.extension().is_some_and(|e| e == "toml"));
    cases.sort();
    for case in &cases {
        let spec = toml_lite::parse(&std::fs::read_to_string(case).unwrap()).unwrap();
        let wanted = match spec.get("exit").and_then(Json::as_i64) {
            Some(0) => 0,
            Some(1) => 1,
            _ => 2,
        };
        let analysis = analyze(case.with_extension("pudding"), None);
        let found = match &analysis.model {
            None => {
                assert!(analysis.errors().all(|d| d.code == codes::INVALID_ISSUER), "{}", case.display());
                2
            }
            Some(m) => {
                let a = Authority::new(m);
                let d = a.admitted(actor(m, "Client.go"), INVOKES, target(m, INVOKES, "Outer.Inner.run"));
                assert_eq!(a.findings().iter().any(Finding::is_certain), d.is_never(), "{}", case.display());
                match d {
                    Decision::Always => 0,
                    Decision::Never => 1,
                    Decision::When(_) => panic!("{}: conditional", case.display()),
                }
            }
        };
        counts[found] += 1;
        if found != wanted {
            wrong.push(case.display().to_string());
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
    assert_eq!(counts, [64, 136, 88]);
}

// ---- Rules one by one ----

#[test]
fn a_grant_at_one_gate_does_not_open_the_next() {
    let source = r#"
guarded model Outer:
    guarded entity Box:
        guarded action open():
            pass
model A:
    permits self invokes Outer
    action go():
        pass
model B:
    permits self invokes Outer.Box.open
    action go():
        pass
model C:
    permits self invokes Outer
    permits self invokes Outer.Box.open at Outer.Box
    permits self invokes Outer.Box.*
    action go():
        pass
"#;
    let m = design(source);
    let a = Authority::new(&m);
    let open = "Outer.Box.open";
    assert_eq!(["A.go", "B.go", "C.go"].map(|x| admitted(&a, x, INVOKES, open)), ["never", "never", "always"]);
    // Each gate lets those pass who are declared behind it, and nobody else (D43). Box is a gate to Outer.
    assert_eq!(admitted(&a, "Outer.?", INVOKES, open), "never");
    assert_eq!(admitted(&a, "Outer.Box.?", INVOKES, open), "always");
    assert_eq!(admitted(&a, "Outer.Box.?", CREATES, "Outer.Box"), "always");
    assert_eq!(admitted(&a, "C.?", CREATES, "Outer.Box"), "never");
}

#[test]
fn nobody_outside_changes_a_fact_and_nobody_changes_a_stable_one() {
    let source = r#"
entity Cell:
    attribute ~full(self) := opaque "Full"
    attribute sealed(self) := opaque "Sealed"
    attribute ~empty(self) := !self.~full()
    action go():
        pass
"#;
    let m = design(source);
    let a = Authority::new(&m);
    assert_eq!(who(&a, CHANGES, "Cell.full", false), ["Cell.go", "unknown actions of Cell"]);
    for what in ["Cell.sealed", "Cell.empty"] {
        assert!(!a.may_change(actor(&m, "Cell.go"), relation(&m, what)), "{what}");
        assert!(!a.targets(CHANGES).contains(&target(&m, CHANGES, what)));
    }
}

#[test]
fn blocks_win_and_exceptions_subtract() {
    let source = r#"
blocks (* except Job.transfer) invokes Job.hold
entity Job:
    permits * invokes self.hold
    private action hold():
        pass
    action transfer():
        pass
    action other():
        pass
"#;
    let m = design(source);
    let a = declared(&m);
    assert_eq!(who(&a, INVOKES, "Job.hold", false), ["Job.transfer"]);
    let open = Authority::with(&m, Options { declared: true, ..without(&["root#blocks[1]"]) });
    assert_eq!(who(&open, INVOKES, "Job.hold", false).len(), 5);
}

#[test]
fn an_exception_with_arguments_subtracts_only_those() {
    let source = r#"
entity Job:
    blocks self invokes (Job.* except self.hold(self))
    action hold(j: Job):
        pass
    action go():
        pass
"#;
    let m = design(source);
    let d = admitted(&Authority::new(&m), "Job.go", INVOKES, "Job.hold");
    assert_eq!(d, "not {!(arg[0] = self and arg[1] = self) where self = actor}");
}

#[test]
fn grants_can_tie_the_receiver_to_the_target() {
    let source = r#"
entity Cell:
    guarded action poke():
        pass
    permits self invokes self.poke
    action local(c: Cell):
        invokes c.poke()
    action go(c: Sub):
        invokes c.poke()
entity Sub(Cell):
    guarded override action poke():
        pass
"#;
    let m = design(source);
    let a = declared(&m);
    // The methods of Cell need no grant for its own gate (D43). An override has another one, which the
    // grant opens for the cell itself.
    assert_eq!(admitted(&a, "Cell.local", INVOKES, "Cell.poke"), "always");
    assert_eq!(admitted(&a, "Sub.go", INVOKES, "Sub.poke"), "arg[0] = self where self = actor");
    // Whether a call on some cell is fine depends on which it is.
    let all = a.findings();
    assert!(!all.is_empty());
    for f in &all {
        let Finding::ForbiddenRequiredAction { method, decision: Decision::When(_), .. } = f else { panic!("{f:?}") };
        assert!(["Sub.local", "Sub.go", "Cell.local", "Cell.go"].contains(&m.method(*method).path.as_str()), "{f:?}");
        assert!(!f.is_certain());
    }
}

#[test]
fn state_grants_hold_for_members_only() {
    let source = r#"
entity Door:
    private action open():
        pass
    state ~Trusted(self, r: Robot):
        permits r.* invokes self.open
    state ~Locked(self):
        blocks * creates self
entity Robot:
    action go():
        pass
"#;
    let m = design(source);
    let a = Authority::new(&m);
    assert_eq!(admitted(&a, "Robot.go", INVOKES, "Door.open"), "self.~Trusted(r) where r = actor, self = arg[0]");
    // A newcomer is in no state yet, whatever other doors are.
    assert_eq!(admitted(&a, "Robot.go", CREATES, "Door"), "not {self.~Locked() where self = arg[0]}");
}

#[test]
fn unknown_methods_match_groups_but_no_names() {
    let source = r#"
entity Cell:
    permits User.go invokes self.a
    permits User.* invokes self.b
    private action a():
        pass
    private action b():
        pass
entity User:
    action go():
        pass
entity Sub(User):
    pass
"#;
    let m = design(source);
    let a = Authority::new(&m);
    assert_eq!(admitted(&a, "User.?", INVOKES, "Cell.a"), "never");
    assert_eq!(admitted(&a, "User.?", INVOKES, "Cell.b"), "always");
    // The owner's own need no name in a grant (D43).
    assert_eq!(admitted(&a, "Cell.?", INVOKES, "Cell.a"), "always");
    // The owner's grant names the family, so it covers new methods of heirs too.
    assert_eq!(admitted(&a, "Sub.?", INVOKES, "Cell.b"), "always");
    assert_eq!(admitted(&a, "Sub.go", INVOKES, "Cell.a"), "always");
}

#[test]
fn an_override_of_a_private_method_has_its_own_gate() {
    let source = |sub: &str| {
        format!(
            r#"
entity Base:
    permits User invokes self.run
    private action run():
        pass
entity Sub(Base):
{sub}
    private override action run():
        pass
entity User:
    action go(b: Base):
        invokes b.run()
"#
        )
    };
    let m = design(&source(""));
    let a = Authority::new(&m);
    assert_eq!(admitted(&a, "User.go", INVOKES, "Base.run"), "always");
    assert_eq!(admitted(&a, "User.go", INVOKES, "Sub.run"), "never");
    let all = a.findings();
    let [Finding::ForbiddenRequiredAction { target: Target::Method(t), every_target: false, .. }] = all.as_slice()
    else {
        panic!("{all:?}")
    };
    assert_eq!(m.method(*t).path, "Sub.run");
    // By name or by wildcard, the heir can open its own declaration, and sema agrees.
    for grant in ["    permits User invokes self.run", "    permits User invokes Sub.*"] {
        let text = source(grant);
        let analysis = analyze_sources(&[("/m/main.pudding", &text)], "/m/main.pudding", None);
        assert!(!analysis.has_errors(), "{:?}", analysis.diagnostics);
        // The grant in Base opens Base.run alone, and the warning names what stays shut (answers 6 and 7).
        let [w] = analysis.diagnostics.as_slice() else { panic!("{:?}", analysis.diagnostics) };
        assert!(w.code == "W3001" && w.message.contains("does not open private `Sub.run`"), "{w:?}");
        let m = analysis.model.unwrap();
        assert_eq!(admitted(&Authority::new(&m), "User.go", INVOKES, "Sub.run"), "always", "{grant}");
    }
}

#[test]
fn tree_blocks_bound_everything_below() {
    let source = r#"
effect Ping(j: Job)
entity Job:
    attribute ~on(self) := opaque "On"
    action set():
        pass
    action calm():
        blocks tree invokes Job.set
        blocks tree generates Ping
        blocks tree invokes Other.*
    action quiet():
        never generates *
    action framed():
        changes only self.~on()
        changes only self.~on(), new Job
entity Other:
    action help():
        pass
"#;
    let m = design(source);
    let a = Authority::new(&m);
    let (calm, quiet, framed) = (actor(&m, "Job.calm"), actor(&m, "Job.quiet"), actor(&m, "Job.framed"));
    assert!(a.calls(calm).iter().all(|c| a.target_path(c.callee) != "Job.set"));
    assert!(a.effects(calm).is_empty() && a.effects(quiet).is_empty());
    assert_eq!(places(&a, &a.effects(framed)), ["Ping(*)"]);
    assert_eq!(places(&a, &a.reach(quiet)), ["Job.on(*)", "new Job", "new Other"]);
    assert_eq!(places(&a, &a.reach(framed)), ["Job.on(self)"]);
    assert!(a.calls(calm).iter().all(|c| !a.target_path(c.callee).contains("Other")));
    assert_eq!(admitted(&a, "Job.calm", INVOKES, "Other.help"), "never");
    let open = Authority::with(&m, without(&["Job.calm#blocks[1]"]));
    assert!(open.calls(calm).iter().any(|c| open.target_path(c.callee) == "Job.set"));
}

#[test]
fn reach_follows_pinned_calls() {
    let source = r#"
entity Job:
    attribute ~on(self) := opaque "On"
    action set():
        changes only self.~on()
    action both(j: Job):
        invokes only self.set(), j.set()
        blocks Job.both creates Job
    action one(j: Job):
        invokes only j.set()
    blocks Job.one creates Job
    closed * changes Job.~on():
        Job.set changes Job.~on()
"#;
    let m = design(source);
    let a = Authority::new(&m);
    assert_eq!(places(&a, &a.reach(actor(&m, "Job.one"))), ["Job.on(j)"]);
    assert_eq!(places(&a, &a.reach(actor(&m, "Job.both"))), ["Job.on(*)"]);
}

#[test]
fn descendant_seals_decide_about_unknown_kinds() {
    let source = r#"
abstract entity Shape:
    abstract attribute ~big(self)
    abstract action grow()
entity Disc(Shape):
    attribute ~big(self) := opaque "Big"
    override action grow():
        pass
closes entity *(Shape)
entity User:
    action go(s: Shape):
        invokes s.grow()
"#;
    let m = design(source);
    let shape = m.types.iter().find(|t| t.path == "Shape").unwrap().id;
    let call = &m.methods.iter().find(|x| x.path == "User.go").unwrap().contract.calls[0].body.primary;
    let reached = |a: &Authority| a.dispatch(call).into_iter().map(|x| m.method(x).path.clone()).collect::<Vec<_>>();
    let a = Authority::new(&m);
    assert!(!a.has_unknown_descendants(shape));
    assert_eq!(reached(&a), ["Disc.grow"]);
    assert!(!a.actors().contains(&actor(&m, "Shape.grow")));
    for options in [opened(), without(&["Shape#closes-descendants"])] {
        let a = Authority::with(&m, options);
        assert!(a.has_unknown_descendants(shape));
        assert_eq!(reached(&a).len(), 2);
        assert!(a.targets(CHANGES).contains(&target(&m, CHANGES, "Shape.big")));
        assert!(a.actors().contains(&actor(&m, "Shape.grow")));
    }
}

#[test]
fn a_backup_and_a_delivery_need_authority_too() {
    let source = r#"
private effect Ping(j: Job)
entity Job:
    action ok():
        pass
    private action hidden():
        pass
entity User:
    action go(j: Job):
        invokes j.ok() otherwise j.hidden()
        generates Ping(j)
    action banned(j: Job):
        never invokes j.ok
        invokes j.ok()
"#;
    let m = design(source);
    let found: Vec<_> = declared(&m)
        .findings()
        .into_iter()
        .map(|f| match f {
            Finding::ForbiddenRequiredAction { clause, arm, obstacle, decision, .. } => {
                (clause, arm, obstacle, decision.is_never())
            }
        })
        .collect();
    let row = |c: &str, a, o| (c.to_string(), a, o, true);
    assert_eq!(
        found,
        [
            row("User.go#invokes[1]", Arm::Backup, Obstacle::Authority),
            row("User.go#generates[1]", Arm::Primary, Obstacle::Authority),
            row("User.banned#invokes[1]", Arm::Primary, Obstacle::OwnBound),
        ]
    );
}

#[test]
fn unusable_entries_are_warned_about() {
    let source = r#"
entity Safe:
    attribute ~open(self) := opaque "Open"
    private action hidden():
        pass
entity Clerk:
    action go(s: Safe):
        changes only s.~open()
        invokes only s.hidden()
"#;
    let m = design(source);
    let codes: Vec<_> = Authority::new(&m).diagnostics().iter().map(|d| (d.code, d.is_error())).collect();
    assert_eq!(codes, [(codes::UNUSABLE_FRAME, false), (codes::UNUSABLE_BOUND, false)]);
}

#[test]
fn rules_in_a_method_know_its_parameters_only_while_it_runs() {
    let source = r#"
entity Job:
    action set():
        pass
    action go(j: Job):
        blocks Job.go invokes j.set
    action other(j: Job):
        pass
"#;
    let m = design(source);
    let a = Authority::new(&m);
    assert_eq!(admitted(&a, "Job.go", INVOKES, "Job.set"), "not {arg[0] = j where j = actor.arg[0]}");
    assert_eq!(admitted(&a, "Job.other", INVOKES, "Job.set"), "always");
    // It speaks for this method only (answer 12). `self` stands for all of Job.
    let general = source.replace("blocks Job.go", "blocks self");
    let codes = |a: &pudding_sema::Analysis| a.errors().map(|d| d.code).collect::<Vec<_>>();
    assert_eq!(codes(&analyze_sources(&[("/m/main.pudding", &general)], "/m/main.pudding", None)), ["E3002"]);
}

#[test]
fn an_inventory_on_self_speaks_for_each_object() {
    let source = r#"
entity Cell:
    attribute ~full(self) := opaque "Full"
    closed * changes self.~full():
        self.fill changes self.~full()
    action fill():
        pass
    action spill():
        pass
"#;
    let m = design(source);
    let a = Authority::new(&m);
    assert_eq!(listed(&a, "Cell.fill", CHANGES, "Cell.full"), "actor = self where self = arg[0]");
    assert_eq!(listed(&a, "Cell.spill", CHANGES, "Cell.full"), "never");
    assert_eq!(listed(&a, "Cell.fill", INVOKES, "Cell.spill"), "always");
    assert_eq!(
        places(&a, &a.changes(actor(&m, "Cell.fill")).into_iter().map(|d| d.place).collect::<Vec<_>>()),
        ["Cell.full(self)"]
    );
}

#[test]
fn overlapping_inventories_intersect() {
    let source = r#"
entity Cell:
    attribute ~full(self) := opaque "Full"
    closed * changes Cell.~full():
        Cell.a changes Cell.~full()
        Cell.b changes Cell.~full()
    closed * changes Cell.~full():
        Cell.b changes Cell.~full()
        Cell.c changes Cell.~full()
    closed * creates Cell:
        pass
    action a():
        pass
    action b():
        pass
    action c():
        pass
"#;
    let m = design(source);
    let a = Authority::new(&m);
    assert_eq!(who(&a, CHANGES, "Cell.full", true), ["Cell.b"]);
    assert_eq!(who(&a, CHANGES, "Cell.full", false).len(), 4);
    assert!(who(&a, CREATES, "Cell", true).is_empty());
}

#[test]
fn self_names_static_methods_of_the_entity_but_not_of_a_state() {
    let source = r#"
entity Door:
    pass
entity Robot:
    blocks self creates Door
    state ~Tired(self):
        blocks self creates Robot
    static action make():
        pass
    action go():
        pass
"#;
    let m = design(source);
    let a = Authority::new(&m);
    assert_eq!(admitted(&a, "Robot.make", CREATES, "Door"), "never");
    assert_eq!(admitted(&a, "Robot.make", CREATES, "Robot"), "always");
    assert_eq!(admitted(&a, "Robot.go", CREATES, "Robot"), "not {self.~Tired() where self = actor}");
}

#[test]
fn larger_designs_stay_fast() {
    let mut source = String::new();
    for i in 0..40 {
        source += &format!("entity E{i}:\n    attribute ~a(self) := opaque \"A\"\n    action go(o: E{i}):\n        blocks tree invokes E{i}.stop\n    action stop():\n        pass\n");
    }
    let m = design(&source);
    let a = Authority::new(&m);
    assert_eq!(a.reach(Actor::External).len(), 80);
}

#[test]
fn what_a_method_lets_others_do_beneath_it() {
    let m = design(
        "
entity Blob:
    pass

effect Stored(b: Blob)

entity Sink:
    action persist(b: Blob):
        generates Stored(b)

entity Assistant:
    action quiet(sink: Sink):
        never generates Stored

    action exact(b: Blob):
        generates only Stored(b)

    action free(b: Blob):
        pass
",
    );
    let a = Authority::new(&m);
    let method = |path: &str| m.methods.iter().find(|x| x.path == path).unwrap().id;
    let stored = target(&m, Verb::Generates, "Stored");
    let beneath = |by: &str| a.beneath(method(by), actor(&m, "Sink.persist"), Verb::Generates, stored);
    assert!(beneath("Assistant.quiet").is_never());
    assert!(beneath("Assistant.free").is_always());
    // It depends on the payload, and is told in terms of the bounding method.
    let exact = beneath("Assistant.exact");
    assert!(!exact.is_never() && !exact.is_always(), "{}", exact.text(&m));
}

#[test]
fn a_pattern_selects_invocations() {
    let m = design(
        "
entity Peer:
    action receive(sender: Service):
        pass

entity Service:
    requires ~protocol := for all Peer(b): (self.heartbeat(b) invokes b.receive(self))

    action heartbeat(b: Peer):
        invokes b.receive(self)
",
    );
    let a = Authority::new(&m);
    let claim = m.claims.iter().find(|c| c.id == "Service.protocol").unwrap();
    let mut found = None;
    claim.formula.walk(&mut |e| {
        if let ExprKind::Invokes(above, below) = &e.kind {
            found = Some((above.clone(), below.clone()));
        }
    });
    let (above, below) = found.unwrap();
    let on = |path: &str| target(&m, Verb::Invokes, path);
    // Receiver and argument are both constrained.
    assert_eq!(
        a.selection(&above, on("Service.heartbeat"), false)
            .unwrap()
            .iter()
            .filter(|t| matches!(t, Test::Is(..)))
            .count(),
        2
    );
    assert!(a.selection(&above, on("Peer.receive"), false).is_none());
    assert_eq!(
        a.selection(&below, on("Peer.receive"), false).unwrap().iter().filter(|t| matches!(t, Test::Is(..))).count(),
        2
    );
}
