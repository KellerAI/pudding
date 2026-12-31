//! Access to actions, creation and effects, and who may change a fact. The numbers are those of the
//! answers that make up decision D61. What it said about reading and writing attributes is superseded by D72
//! to D76; `docs/semantics.md`, A4, has the present rules.

use pudding_sema::authority::*;
use pudding_sema::core::*;
use pudding_sema::{analyze_sources, codes, Analysis};

const CREATES: Verb = Verb::Creates;
const INVOKES: Verb = Verb::Invokes;
const GENERATES: Verb = Verb::Generates;

/// A line `NOTHING` is left out, for sources that are put together.
fn analyzed(source: &str, root: Option<&str>) -> Analysis {
    let kept: Vec<&str> = source.lines().filter(|l| l.trim() != "NOTHING").collect();
    analyze_sources(&[("/m/main.pudding", &(kept.join("\n") + "\n"))], "/m/main.pudding", root)
}

fn model(source: &str) -> Model {
    let a = analyzed(source, None);
    let messages: Vec<_> = a.errors().map(|d| format!("{}: {}", d.code, d.message)).collect();
    a.model.unwrap_or_else(|| panic!("{messages:#?}\n{source}"))
}

/// `*` external actors, `Owner.?` its unknown methods, otherwise a method.
fn actor(m: &Model, name: &str) -> Actor {
    if name == "*" {
        return Actor::External;
    }
    if let Some(owner) = name.strip_suffix(".?") {
        let found = m.owners.iter().find(|o| o.path == owner && o.kind != OwnerKind::File);
        return Actor::Unknown(found.unwrap_or_else(|| panic!("no owner {owner}")).id);
    }
    Actor::Method(m.methods.iter().find(|x| x.path == name).unwrap_or_else(|| panic!("no action {name}")).id)
}

fn fact(m: &Model, name: &str) -> RelId {
    m.relations.iter().find(|r| r.path == name).unwrap_or_else(|| panic!("no attribute {name}")).id
}

fn target(m: &Model, verb: Verb, name: &str) -> Target {
    fn found<T>(item: Option<T>, name: &str) -> T {
        item.unwrap_or_else(|| panic!("no target {name}"))
    }
    match verb {
        Verb::Changes => Target::Relation(fact(m, name)),
        Verb::Creates => Target::New(found(m.types.iter().find(|t| t.path == name), name).id),
        Verb::Generates => Target::Effect(found(m.effects.iter().find(|e| e.path == name), name).id),
        Verb::Invokes => match actor(m, name) {
            Actor::Method(id) => Target::Method(id),
            Actor::Unknown(o) => Target::Unknown(o),
            Actor::External => panic!("external actors are not called"),
        },
    }
}

fn admitted(m: &Model, who: &str, verb: Verb, what: &str) -> String {
    Authority::new(m).admitted(actor(m, who), verb, target(m, verb, what)).text(m)
}

/// Every row is an actor and a target, with the answer.
fn table(source: &str, rows: &[(&str, Verb, &str, &str)]) {
    let m = model(source);
    for (who, verb, what, expected) in rows {
        assert_eq!(admitted(&m, who, *verb, what), *expected, "{who} {} {what}\n{source}", verb.keyword());
    }
}

fn codes_of(a: &Analysis, errors: bool) -> Vec<&'static str> {
    a.diagnostics.iter().filter(|d| d.is_error() == errors).map(|d| d.code).collect()
}

fn errors(source: &str, root: Option<&str>) -> Vec<&'static str> {
    codes_of(&analyzed(source, root), true)
}

/// Messages of one code.
fn said(source: &str, code: &str) -> Vec<String> {
    let a = analyzed(source, None);
    a.diagnostics.iter().filter(|d| d.code == code).map(|d| d.message.clone()).collect()
}

/// Codes of all errors, then of all warnings of access.
fn found(source: &str) -> (Vec<&'static str>, Vec<&'static str>) {
    let a = analyzed(source, None);
    let warnings = codes_of(&a, false).into_iter().filter(|c| c.starts_with("W3")).collect();
    (codes_of(&a, true), warnings)
}

fn opens(m: &Model, id: &str) -> Vec<String> {
    let p = m.policies.iter().find(|p| p.id == id).unwrap_or_else(|| panic!("no policy {id}"));
    p.contribution.as_ref().expect("recorded for grants").opens.clone()
}

fn exhibit(name: &str) -> String {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/access-migration/exhibits");
    let mut all = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path());
    let file = all.find(|p| {
        let file = p.file_name().unwrap().to_str().unwrap();
        file.starts_with(&format!("{name}-")) && file.ends_with(".pudding")
    });
    std::fs::read_to_string(file.unwrap_or_else(|| panic!("no exhibit {name}"))).unwrap()
}

fn indented(rules: &str) -> String {
    rules.lines().map(|l| format!("    {l}\n")).collect()
}

// ---- Facts (D72 to D74) ----

/// Only actions of the declaring scope change a fact: declared or not, on whatever object.
#[test]
fn a_fact_changes_through_actions_of_its_owner() {
    let m = model(
        "model Bank:
    attribute ~shut() := opaque \"shut\"
    attribute fixed() := opaque \"fixed\"
    entity Account:
        attribute ~held(self) := opaque \"held\"
        attribute ~free(self) := !self.~held()
        state ~Closed(self):
            pass
        action hold():
            pass
        static action sweep():
            pass
    action run():
        pass
entity Premium(Bank.Account):
    action lift():
        pass
",
    );
    let auth = Authority::new(&m);
    let may = |who: &str, what: &str| auth.may_change(actor(&m, who), fact(&m, what));
    for who in ["Bank.Account.hold", "Bank.Account.sweep", "Bank.Account.?", "Premium.hold"] {
        assert!(may(who, "Bank.Account.held") && may(who, "Bank.Account.Closed"), "{who}");
        assert!(!may(who, "Bank.shut"), "{who}");
    }
    // An heir has what it inherits as its own (D80). The scope around it has not, nor has anybody outside.
    for who in ["Premium.lift", "Premium.?"] {
        assert!(may(who, "Bank.Account.held") && !may(who, "Bank.shut"), "{who}");
    }
    for who in ["Bank.run", "Bank.?", "*"] {
        assert!(!may(who, "Bank.Account.held"), "{who}");
    }
    assert!(may("Bank.run", "Bank.shut"));
    // What is derived or stable changes through nobody.
    for r in ["Bank.Account.free", "Bank.fixed"] {
        assert!(auth.actors().iter().all(|a| !auth.may_change(*a, fact(&m, r))), "{r}");
    }
}

/// An inventory bounds what an action may change. It gives nobody anything (P03, D13).
#[test]
fn an_inventory_lists_direct_sources() {
    let source = "entity Queue:
    attribute ~empty(self) := opaque \"empty\"
    closed * changes Queue.~empty():
        Queue.push changes Queue.~empty()
        Client.go changes Queue.~empty()
    action push():
        never invokes *
    action reset():
        pass
entity Client:
    action go():
        pass
";
    let m = model(source);
    let a = Authority::new(&m);
    let empty = target(&m, Verb::Changes, "Queue.empty");
    for (who, listed, possible) in [
        ("Queue.push", "always", true),
        ("Queue.reset", "never", false),
        ("Queue.?", "never", false),
        ("*", "never", false),
        // Listed, and still no action of the owner.
        ("Client.go", "always", false),
    ] {
        assert_eq!(a.listed(actor(&m, who), Verb::Changes, empty).text(&m), listed, "{who}");
        assert_eq!(!a.possible(actor(&m, who), Verb::Changes, empty).is_never(), possible, "{who}");
    }
    assert!(a.bounded(actor(&m, "Queue.push"), INVOKES, target(&m, INVOKES, "Queue.reset")).is_never());
    // Withdrawn, the others can again.
    let open = Authority::with(&m, Options { open_inventories: true, ..Options::default() });
    assert!(open.possible(actor(&m, "Queue.reset"), Verb::Changes, empty).is_always());
    assert!(open.possible(actor(&m, "Client.go"), Verb::Changes, empty).is_never());
}

/// Nobody changes an abstract attribute, which has no rows. What realizes it does.
#[test]
fn an_abstract_attribute_has_no_source_of_change() {
    let m = model(
        "abstract entity Lock:
    abstract attribute ~shut(self)
    abstract attribute ~seen(self)
    action close():
        pass
entity Latch(Lock):
    attribute ~bolt(self) := opaque \"Bolt\"
    attribute ~shut(self) := opaque \"Shut\"
    attribute ~seen(self) := self.~bolt()
    action turn():
        pass
",
    );
    let auth = Authority::new(&m);
    for who in ["*", "Lock.close", "Lock.?", "Latch.turn", "Latch.?"] {
        for what in ["Lock.shut", "Lock.seen", "Latch.seen"] {
            assert!(!auth.may_change(actor(&m, who), fact(&m, what)), "{who} {what}");
        }
    }
    for (who, want) in [("Latch.turn", true), ("Latch.?", true), ("Lock.close", true), ("Lock.?", true)] {
        assert_eq!(auth.may_change(actor(&m, who), fact(&m, "Latch.shut")), want, "{who}");
    }
    // Whether an answer depends on a heir to come can be asked.
    let futures = Authority::with(&m, Options { futures: true, ..Options::default() });
    assert!(futures.may_change(actor(&m, "Lock.?"), fact(&m, "Lock.shut")));
}

/// D93, 30: a fact has no gate, and that is said before anything about paths.
#[test]
fn a_fact_is_no_gate() {
    for at in ["Door.~open", "self.~open", "Other.~x"] {
        let source = format!(
            "entity Door:\n    attribute ~open(self) := opaque \"O\"\n    permits Clerk invokes self.shut at {at}\n    guarded action shut():\n        pass\n\
             entity Other:\n    attribute ~x(self) := opaque \"X\"\nentity Clerk:\n    pass\n"
        );
        assert_eq!(errors(&source, None), [codes::GATE_KIND], "{at}");
    }
}

// ---- External actors (D76) ----

const SERVER: &str = "entity Server:
    RULE
    private action powerLoss():
        pass
    action inspect():
        pass
entity Operator:
    action go():
        pass
";

#[test]
fn the_environment_is_every_caller_outside() {
    let of = |rule: &str, who: &str, what: &str| admitted(&model(&SERVER.replace("RULE", rule)), who, INVOKES, what);
    let grant = "permits environment invokes self.powerLoss";
    assert_eq!(of("NOTHING", "*", "Server.powerLoss"), "never");
    assert_eq!(of(grant, "*", "Server.powerLoss"), "always");
    assert_eq!(of(grant, "Operator.go", "Server.powerLoss"), "never");
    assert_eq!(of(grant, "Operator.?", "Server.powerLoss"), "never");
    // It is part of `*`, and can be left out of it.
    let block = "blocks (* except environment) invokes self.inspect";
    assert_eq!(of(block, "*", "Server.inspect"), "always");
    assert_eq!(of(block, "Operator.go", "Server.inspect"), "never");
    assert_eq!(of("blocks environment invokes self.inspect", "*", "Server.inspect"), "never");
    assert_eq!(of("blocks environment invokes self.inspect", "Operator.go", "Server.inspect"), "always");
    assert_eq!(of("blocks * invokes self.inspect", "*", "Server.inspect"), "never");
    // No collection has it as a member.
    assert_eq!(of("blocks Operator.* invokes self.inspect", "*", "Server.inspect"), "always");
}

#[test]
fn the_environment_can_be_listed_as_a_caller() {
    let m = model(
        &(SERVER.replace("RULE", "NOTHING")
            + "closed * invokes Server.inspect:\n    environment invokes Server.inspect\n"),
    );
    let a = Authority::new(&m);
    let inspect = target(&m, INVOKES, "Server.inspect");
    assert!(a.possible(Actor::External, INVOKES, inspect).is_always());
    assert!(a.possible(actor(&m, "Operator.go"), INVOKES, inspect).is_never());
}

// ---- D43: local admission ----

/// Everything that can be protected, in both ways, with an actor in every place.
#[test]
fn local_actors_pass_every_kind_of_gate() {
    for access in ["private", "guarded"] {
        let source = format!(
            "model Bank:
    {access} model Ledger:
        {access} entity Entry:
            {access} action post():
                pass
        {access} effect Audited()
        {access} action total():
            pass
        action open():
            pass
    model Audit:
        model Reader:
            action look():
                pass
    action run():
        pass
model Other:
    action run():
        pass
"
        );
        table(
            &source,
            &[
                // The gate of Ledger trusts Bank, and nothing further in does.
                ("Bank.run", INVOKES, "Bank.Ledger.open", "always"),
                ("Bank.Audit.Reader.look", INVOKES, "Bank.Ledger.open", "always"),
                ("Bank.Audit.Reader.?", INVOKES, "Bank.Ledger.open", "always"),
                ("Bank.Audit.Reader.look", INVOKES, "Bank.Ledger.total", "never"),
                ("Bank.run", INVOKES, "Bank.Ledger.total", "never"),
                ("Bank.run", GENERATES, "Bank.Ledger.Audited", "never"),
                ("Bank.run", CREATES, "Bank.Ledger.Entry", "never"),
                // Members of Ledger, for every verb, named or not, nested or not.
                ("Bank.Ledger.open", INVOKES, "Bank.Ledger.total", "always"),
                ("Bank.Ledger.open", GENERATES, "Bank.Ledger.Audited", "always"),
                ("Bank.Ledger.open", CREATES, "Bank.Ledger.Entry", "always"),
                ("Bank.Ledger.?", CREATES, "Bank.Ledger.Entry", "always"),
                ("Bank.Ledger.Entry.post", INVOKES, "Bank.Ledger.total", "always"),
                ("Bank.Ledger.Entry.?", INVOKES, "Bank.Ledger.total", "always"),
                // One gate further in.
                ("Bank.Ledger.open", INVOKES, "Bank.Ledger.Entry.post", "never"),
                ("Bank.Ledger.Entry.?", INVOKES, "Bank.Ledger.Entry.post", "always"),
                // Nobody outside, whatever file.
                ("Other.run", INVOKES, "Bank.Ledger.open", "never"),
                ("Other.?", INVOKES, "Bank.Ledger.open", "never"),
                ("*", INVOKES, "Bank.Ledger.open", "never"),
            ],
        );
    }
}

#[test]
fn a_file_is_no_local_scope() {
    table(
        "private effect Seen()
private model Vault:
    action inside():
        pass
    model Deep:
        action deeper():
            pass
model Sibling:
    action go():
        pass
",
        &[
            ("Sibling.go", INVOKES, "Vault.inside", "never"),
            ("Vault.Deep.deeper", INVOKES, "Vault.inside", "always"),
            // An effect of the file has no local callers.
            ("Sibling.go", GENERATES, "Seen", "never"),
            ("Vault.inside", GENERATES, "Seen", "never"),
        ],
    );
}

/// An inclusion brings no home, whichever way it is reached.
#[test]
fn an_inclusion_is_no_home() {
    table(
        "model Core:
    private action secret():
        pass
    action own():
        pass
model Helper:
    includes Core
    action go():
        pass
model All:
    includes Helper
    action go():
        pass
",
        &[
            ("Core.own", INVOKES, "Core.secret", "always"),
            ("Helper.go", INVOKES, "Core.secret", "never"),
            ("All.go", INVOKES, "Core.secret", "never"),
        ],
    );
}

#[test]
fn inherited_bodies_keep_their_home_and_new_ones_have_their_own() {
    table(
        "entity Base:
    private action flag():
        pass
    action keep():
        pass
    action change():
        pass
entity Sub(Base):
    private action extra():
        pass
    override action change():
        pass
    action fresh():
        pass
",
        &[
            ("Base.keep", INVOKES, "Base.flag", "always"),
            // The inherited body on an object of Sub.
            ("Sub.keep", INVOKES, "Base.flag", "always"),
            ("Sub.keep", INVOKES, "Sub.extra", "never"),
            // The override and the new action have what they inherit as their own (D80).
            ("Sub.change", INVOKES, "Base.flag", "always"),
            ("Sub.fresh", INVOKES, "Base.flag", "always"),
            ("Sub.?", INVOKES, "Base.flag", "always"),
            ("Sub.change", INVOKES, "Sub.extra", "always"),
            ("Sub.fresh", INVOKES, "Sub.extra", "always"),
        ],
    );
}

/// The gate of an overridden method is where the override is declared.
#[test]
fn an_override_admits_its_own_entity() {
    table(
        "entity Base:
    private action act():
        pass
    action go():
        pass
entity Sub(Base):
    private override action act():
        pass
    action run():
        pass
",
        &[
            ("Base.go", INVOKES, "Base.act", "always"),
            ("Base.go", INVOKES, "Sub.act", "never"),
            ("Sub.run", INVOKES, "Sub.act", "always"),
            // It extends Base, so the member that it overrides is its own on other objects (D80).
            ("Sub.run", INVOKES, "Base.act", "always"),
        ],
    );
}

/// Locality says nothing about which object: a grant that ties the receiver limits foreign actors only.
#[test]
fn receiver_grants_limit_only_foreign_actors() {
    let m = model(
        "entity Cell:
    private action poke():
        pass
    permits:
        self invokes self.poke
        Robot invokes self.poke
    action go(other: Cell):
        invokes other.poke()
entity Robot:
    action go():
        pass
",
    );
    assert_eq!(admitted(&m, "Cell.go", INVOKES, "Cell.poke"), "always");
    assert_eq!(admitted(&m, "Robot.go", INVOKES, "Cell.poke"), "always");
    assert_eq!(Authority::new(&m).findings().len(), 0);
    // The same restriction for everybody is a block.
    let m = model(
        "entity Cell:
    private action poke():
        pass
    blocks (* except self) invokes self.poke
    action go():
        pass
",
    );
    assert_eq!(admitted(&m, "Cell.go", INVOKES, "Cell.poke"), "not {!(actor = self) where self = arg[0]}");
}

/// A foreign actor stays tied to the receiver that the grant names.
#[test]
fn a_foreign_receiver_stays_tied() {
    let source = "entity Robot:
    action go(d: Door):
        pass
    state ~Working(self):
        permits self invokes Door.ring
guarded entity Door:
    guarded action ring():
        pass
    permits Robot invokes self at self
";
    table(source, &[("Robot.go", INVOKES, "Door.ring", "self.~Working() where self = actor")]);
}

#[test]
fn blocks_win_over_locality() {
    let armed = "not {self.~Armed() where self = arg[0]}";
    table(
        "entity Safe:
    private action open():
        pass
    private action show():
        pass
    blocks (* except Safe.unlock) invokes self.open
    state ~Armed(self):
        blocks * invokes self.show
    action unlock():
        pass
    action other():
        pass
",
        &[
            ("Safe.unlock", INVOKES, "Safe.open", "always"),
            ("Safe.other", INVOKES, "Safe.open", "never"),
            ("Safe.?", INVOKES, "Safe.open", "never"),
            ("Safe.other", INVOKES, "Safe.show", armed),
        ],
    );
}

/// A local method may use the gate and still open it for nobody.
#[test]
fn passing_a_gate_is_no_right_to_open_it() {
    let inside = "entity Account:
    private action held():
        pass
    action go():
        permits Client invokes self.held
entity Client:
    pass
";
    let nested = "model Bank:
    private action secret():
        pass
    model Teller:
        permits Client invokes Bank.secret
model Client:
    pass
";
    for source in [inside, nested] {
        assert_eq!(errors(source, None), [codes::INVALID_ISSUER]);
    }
}

// ---- D50: what a grant covers ----

/// The table of the specification: what Regulator may invoke under each form of the inner grant.
#[test]
fn one_grant_opens_every_gate_of_its_issuer() {
    let banking = |outer: &str, inner: &str| {
        format!(
            "private model Banking:
    {outer}
    private entity Account:
        private action freeze():
            pass
        private action hide():
            pass
        action plain():
            pass
        {inner}
    private entity Loan:
        private action due():
            pass
model Regulator:
    action go():
        pass
"
        )
    };
    let actions = ["freeze", "hide", "plain"];
    for (inner, expected) in [
        ("NOTHING", [false; 3]),
        ("permits Regulator invokes self.freeze", [true, false, false]),
        ("permits Regulator invokes self", [true; 3]),
        ("permits Regulator invokes self.*", [true; 3]),
        ("permits Regulator invokes Account", [true; 3]),
        ("permits Regulator invokes (self except self.hide)", [true, false, true]),
        ("permits Regulator invokes self.* at self", [false, false, true]),
        ("permits Regulator invokes self.freeze at self", [false; 3]),
        ("permits Regulator invokes self.freeze at self.freeze", [false; 3]),
        ("permits Regulator creates self", [false; 3]),
    ] {
        for outer in ["permits Regulator invokes self", "permits Regulator invokes self.*"] {
            let m = model(&banking(outer, inner));
            for (action, expected) in actions.iter().zip(expected) {
                for who in ["Regulator.go", "Regulator.?"] {
                    let found = admitted(&m, who, INVOKES, &format!("Banking.Account.{action}"));
                    assert_eq!(found == "always", expected, "{inner}: {who} {action}: {found}");
                }
            }
            assert_eq!(admitted(&m, "Regulator.go", INVOKES, "Banking.Loan.due"), "never");
        }
        // Without the grant at the outer boundary nothing gets through.
        let m = model(&banking("NOTHING", inner));
        for action in actions {
            assert_eq!(admitted(&m, "Regulator.go", INVOKES, &format!("Banking.Account.{action}")), "never");
        }
    }
}

/// Decision 1: being allowed to grant access to a target gives no control over the gates between.
#[test]
fn a_guarded_gate_between_stays_closed() {
    let source = |inner: &str, client: &str| {
        format!(
            "model Outer:
    permits Client invokes self
    guarded model Inner:
        {inner}
        action run():
            changes nothing
        guarded action stop():
            changes nothing
    guarded action near():
        changes nothing
model Client:
    {client}
    action go():
        pass
"
        )
    };
    table(
        &source("NOTHING", "NOTHING"),
        &[
            ("Client.go", INVOKES, "Outer.Inner.run", "never"),
            ("Client.go", INVOKES, "Outer.Inner.stop", "never"),
            ("Client.go", INVOKES, "Outer.near", "always"),
        ],
    );
    for (inner, client) in [("permits Client invokes self", "NOTHING"), ("NOTHING", "permits self invokes Outer.Inner")]
    {
        table(
            &source(inner, client),
            &[
                ("Client.go", INVOKES, "Outer.Inner.run", "always"),
                // The destination's own gate, which the expansion of either grant reaches.
                ("Client.go", INVOKES, "Outer.Inner.stop", "always"),
            ],
        );
    }
    // `at` keeps a grant to the one gate.
    let m = model(&source("permits Client invokes self at self", "NOTHING"));
    assert_eq!(opens(&m, "Outer.Inner#permits[1]"), ["Outer.Inner"]);
}

/// A member grant by the container covers the gate of the container too. One rule, several gates.
#[test]
fn a_member_grant_covers_the_container_of_its_issuer() {
    let m = model(
        "private entity Key:
    permits Worker invokes self.use
    private action use():
        pass
model Worker:
    action go():
        pass
",
    );
    let id = "Key#permits[1]";
    let x = Authority::new(&m).admission(actor(&m, "Worker.go"), INVOKES, target(&m, INVOKES, "Key.use"));
    assert_eq!(x.decision.text(&m), "always");
    let by: Vec<_> = x.gates.iter().map(|g| g.grants.iter().map(|r| r.id.as_str()).collect::<Vec<_>>()).collect();
    assert_eq!(by, [[id], [id]]);
    // Withdrawing it closes both.
    let without = Options { without: [id.to_string()].into(), ..Options::default() };
    let without = Authority::with(&m, without);
    assert!(without.admitted(actor(&m, "Worker.go"), INVOKES, target(&m, INVOKES, "Key.use")).is_never());
}

#[test]
fn a_target_that_the_verb_can_act_on_keeps_its_meaning() {
    table(
        "guarded entity Key:
    permits Maker creates self
    guarded action hold():
        pass
guarded effect Sent():
    permits Maker generates self
model Maker:
    action go():
        pass
",
        &[
            ("Maker.go", CREATES, "Key", "always"),
            ("Maker.go", GENERATES, "Sent", "always"),
            ("Maker.go", INVOKES, "Key.hold", "never"),
        ],
    );
}

/// An override declares a gate of its own. `at` names one gate, and a warning names the closed one.
#[test]
fn overrides_have_gates_of_their_own() {
    let source = |access: &str, rule: &str| {
        format!(
            "entity Box:
    {rule}
    {access} action act():
        pass
entity Sub(Box):
    {access} override action act():
        pass
model Knock:
    action go():
        pass
"
        )
    };
    let m = model(&source("guarded", "permits Knock invokes self.act"));
    assert_eq!(["Box.act", "Sub.act"].map(|x| admitted(&m, "Knock.go", INVOKES, x)), ["always"; 2]);
    // `at` the gate of the parent does not lie on the way to the override.
    assert_eq!(
        errors(&source("guarded", "permits Knock invokes self.act at self.act"), None),
        [codes::GATE_NOT_ON_PATH]
    );
    let a = analyzed(&source("private", "permits Knock invokes self"), None);
    assert_eq!(codes_of(&a, false), [codes::PARTIAL_GRANT]);
    assert_eq!(a.model.unwrap().policies[0].unreachable, ["Sub.act"]);
}

/// Private gates that only the expansion leads to are left out with a warning; named ones are errors.
#[test]
fn a_partial_grant_warns_and_a_named_private_gate_fails() {
    let source = |client: &str| {
        format!(
            "model Shop:
    permits Client invokes self
    private model Vault:
        action open():
            pass
    private entity Till:
        private action count():
            pass
    action sell():
        pass
model Client:
    {client}
    action go():
        pass
"
        )
    };
    let a = analyzed(&source("NOTHING"), None);
    assert_eq!(codes_of(&a, false), [codes::PARTIAL_GRANT]);
    let m = a.model.unwrap();
    let mut closed: Vec<_> = m.policies[0].unreachable.iter().map(String::as_str).collect();
    closed.sort();
    assert_eq!(closed, ["Shop.Till", "Shop.Till.count", "Shop.Vault"]);
    assert_eq!(admitted(&m, "Client.go", INVOKES, "Shop.Vault.open"), "never");
    for named in ["Shop.Vault", "Shop.Vault.*", "Shop.Till.count", "Shop.Till"] {
        assert_eq!(errors(&source(&format!("permits self invokes {named}")), None), [codes::INVALID_ISSUER], "{named}");
    }
    // The gate has nothing to do with some of the targets. That comes first (D97).
    for named in ["Shop.sell at Shop.Vault", "Shop.* at Shop.Vault"] {
        assert_eq!(
            errors(&source(&format!("permits self invokes {named}")), None),
            [codes::GATE_NOT_ON_PATH],
            "{named}"
        );
    }
}

/// Decision 8, the example and its neighbours. There need be no key for `issue` to be called.
#[test]
fn whole_entity_groups_have_static_members_and_values_do_not() {
    let key = |rule: &str, state: &str| {
        format!(
            "entity Worker:
    static action hire():
        pass
    action go():
        pass
entity Key:
    {rule}
    state ~Loose(self, k: Key):
        {state}
    guarded action use():
        pass
    guarded static action issue():
        pass
"
        )
    };
    let says = |rule: &str, state: &str, what: &str| admitted(&model(&key(rule, state)), "Worker.go", INVOKES, what);
    for whole in ["self", "self.*", "Key", "Key.*"] {
        assert_eq!(says(&format!("permits Worker invokes {whole}"), "pass", "Key.issue"), "always", "{whole}");
        let open = key(&format!("blocks * invokes {whole}"), "pass").replace("guarded static", "static");
        assert_eq!(admitted(&model(&open), "*", INVOKES, "Key.issue"), "never", "{whole}");
    }
    // Exclusions are read alike.
    assert_eq!(says("permits Worker invokes (Key.* except self.*)", "pass", "Key.issue"), "never");
    // A value: only its own instance members, in every spelling.
    for value in ["self.*", "self", "k.*"] {
        let state = format!("permits Worker invokes {value}");
        assert_eq!(says("NOTHING", &state, "Key.issue"), "never", "{value}");
        assert_ne!(says("NOTHING", &state, "Key.use"), "never", "{value}");
    }
    // Actors.
    let actors = "entity Worker:
    permits self.* invokes Key.use
    static action hire():
        pass
entity Key:
    guarded action use():
        pass
";
    table(actors, &[("Worker.hire", INVOKES, "Key.use", "always")]);
}

/// The shorthand is for policies. An inventory on `self.*` speaks about one object.
#[test]
fn inventories_keep_their_reading_of_groups() {
    let m = model(
        "entity Key:
    closed * invokes self.*:
        pass
    action use():
        pass
    static action issue():
        pass
",
    );
    let listed = |what| Authority::new(&m).listed(actor(&m, "*"), INVOKES, target(&m, INVOKES, what)).text(&m);
    assert_eq!([listed("Key.issue"), listed("Key.use")], ["always", "never"]);
}

/// A group in a rule of a model takes in what its objects can do, not actions that merely take such an object.
#[test]
fn an_argument_is_no_receiver() {
    let m = model(
        "model Store:
    permits Reader invokes self.*
    guarded action name():
        pass
    entity Box:
        action size():
            pass
model Reader:
    action size(b: Store.Box):
        pass
",
    );
    let review = m.policies[0].review.clone().unwrap();
    assert!(!review.covers.iter().any(|c| c.contains("Reader")), "{review:?}");
    assert_eq!(admitted(&m, "Reader.size", INVOKES, "Store.name"), "always");
}

/// Decision 7: what a grant opens does not depend on what blocks it.
#[test]
fn contributions_do_not_depend_on_what_hides_them() {
    let of = |rule: &str| {
        let m = model(&format!(
            "private entity Account:
    private action freeze():
        pass
    action plain():
        pass
    {rule}
    blocks Auditor invokes self
model Auditor:
    pass
"
        ));
        opens(&m, "Account#permits[1]")
    };
    assert_eq!(of("permits Auditor invokes self"), ["Account", "Account.freeze"]);
    assert_eq!(of("permits Auditor invokes self.* at self"), ["Account"]);
}

// ---- Grants that change nothing (decision 9) ----

#[test]
fn a_grant_that_only_names_insiders_warns() {
    let source = |rules: &str| {
        format!(
            "entity Queue:\n    private action drain():\n        pass\n    action size():\n        pass\n\
             {}    state ~Open(self):\n        pass\n    action push():\n        pass\n    action reset():\n        pass\n\
             model Client:\n    action go():\n        pass\n",
            indented(rules)
        )
    };
    let warned = |rules: &str| {
        assert_eq!(errors(&source(rules), None), [""; 0], "{rules}");
        said(&source(rules), codes::REDUNDANT_GRANT)
    };
    let all = warned("permits Queue.push invokes self.drain");
    assert_eq!(all.len(), 1);
    assert!(all[0].contains("Queue.reset") && all[0].contains("unknown actions of Queue"), "{all:?}");
    // A block or another grant has nothing to do with it, and neither has a condition.
    for (rules, count) in [
        ("permits Queue.push invokes self.drain\nblocks Queue.push invokes self.drain", 1),
        ("permits Queue.push invokes self.drain\npermits Client invokes self.drain", 1),
        // It opens a gate to somebody.
        ("permits Client invokes self.drain", 0),
        ("permits (* except Client) invokes self.drain", 0),
        ("permits * invokes self.drain", 0),
        ("permits environment invokes self.drain", 0),
        // Nobody is covered, or there is nothing to open.
        ("permits (Queue.push except Queue.push) invokes self.drain", 0),
        ("permits Client invokes self.size", 0),
    ] {
        assert_eq!(warned(rules).len(), count, "{rules}");
    }
}

// ---- Who may issue a rule (D41) ----

const PARTS: &str = "\
model Analytics:
    action run():
        pass
model Payments:
    guarded action summary():
        pass
    action erase():
        pass
";

/// Issue 7: the composing model is heard, whether the file or the model is selected. Without the
/// composition it is not, and the active participants make no difference.
#[test]
fn a_model_speaks_for_what_it_composes() {
    let rules = "    permits Analytics invokes Payments.summary\n    blocks Analytics invokes Payments.erase\n";
    let direct = format!("{PARTS}model Production:\n    includes Analytics\n    includes Payments\n{rules}");
    let transitive = format!(
        "{PARTS}model Middle:\n    includes Payments\nmodel Production:\n    includes Analytics\n    includes Middle\n{rules}"
    );
    let nested = format!("model Production:\n{}{rules}", indented(PARTS));
    for source in [&direct, &transitive, &nested] {
        for root in [None, Some("Production")] {
            assert_eq!(errors(source, root), [""; 0], "{root:?}\n{source}");
        }
    }
    table(
        &direct,
        &[
            ("Analytics.run", INVOKES, "Payments.summary", "always"),
            ("Analytics.run", INVOKES, "Payments.erase", "never"),
        ],
    );

    let unrelated = format!("{PARTS}model Observer:\n    includes Analytics\n{rules}");
    assert_eq!(errors(&unrelated, None), [codes::INVALID_ISSUER, codes::THIRD_PARTY_BLOCK]);
    // Selecting it changes only what is active. Then the names are dormant, not invalid.
    let whole = format!("{unrelated}model All:\n    includes Observer\n    includes Payments\n");
    assert_eq!(errors(&whole, Some("All")), [codes::INVALID_ISSUER, codes::THIRD_PARTY_BLOCK]);
}

/// Decision 4: every active pair counts, and an unrelated one is an error before private gates matter.
#[test]
fn every_active_pair_needs_a_related_issuer() {
    let source = |rule: &str| format!("{PARTS}model Production:\n    includes Payments\n    {rule}\n");
    // `*` also covers external actors, whom no model composes. Named, they are no different.
    for rule in [
        "blocks * invokes Payments.erase",
        "permits * invokes Payments.erase",
        "blocks environment invokes Payments.erase",
        "permits environment invokes Payments.erase",
    ] {
        assert_eq!(errors(&source(rule), None).len(), 1, "{rule}");
    }
    // From the resource owner or the file the same rule is fine.
    for who in ["*", "environment"] {
        let own = PARTS.replace("    action erase", &format!("    blocks {who} invokes self.erase\n    action erase"));
        assert_eq!(errors(&own, None), [""; 0]);
        assert_eq!(errors(&format!("{PARTS}blocks {who} invokes Payments.erase\n"), None), [""; 0]);
    }
    // A wildcard with a private member: a warning for those with a say, an error for the others.
    let hidden = "model Store:\n    private action secret():\n        pass\n    action open():\n        pass\n\
                  model Reader:\n    action look():\n        pass\n";
    let related =
        format!("{hidden}model Both:\n    includes Store\n    includes Reader\n    permits Reader invokes Store.*\n");
    assert_eq!(found(&related), (vec![], vec![codes::PARTIAL_GRANT]));
    let foreign = format!("{hidden}model Other:\n    permits Reader invokes Store.*\n");
    assert_eq!(found(&foreign), (vec![codes::INVALID_ISSUER], vec![]));
    // Named, the private gate is an error of its own even for a related issuer.
    assert_eq!(errors(&related.replace("Store.*", "Store.secret"), None), [codes::INVALID_ISSUER]);
}

/// Decision 5: what is not active is dormant, and judged once it is.
#[test]
fn dormant_rules_are_judged_when_they_wake_up() {
    let source = format!(
        "{PARTS}model Observer:\n    permits Analytics invokes Payments.erase\n\
         model Preview:\n    includes Observer\n    includes Analytics\n\
         model Production:\n    includes Observer\n    includes Analytics\n    includes Payments\n"
    );
    let preview = analyzed(&source, Some("Preview"));
    assert_eq!(codes_of(&preview, true), [""; 0]);
    assert!(preview.model.unwrap().policies.iter().any(|p| p.dormant));
    for root in [Some("Production"), None] {
        assert_eq!(errors(&source, root), [codes::INVALID_ISSUER], "{root:?}");
    }
}

/// An entity speaks for its descendants, not for its ancestors.
#[test]
fn an_entity_speaks_for_its_heirs() {
    let source = |a: &str, b: &str| {
        format!(
            "entity Base:\n    action go():\n        pass\n{a}entity Heir(Base):\n    action run():\n        pass\n{b}\
             model Other:\n    action act():\n        pass\n"
        )
    };
    assert_eq!(errors(&source("    blocks Other invokes Heir.run\n", ""), None), [""; 0]);
    assert_eq!(errors(&source("", "    blocks Other invokes Base\n"), None), [codes::THIRD_PARTY_BLOCK]);
}

// ---- The answers of the review ----

/// 4: the named gate is on every selected path, otherwise the culprit is named.
#[test]
fn a_named_gate_is_on_every_path() {
    let wide = "entity Auditor:\n    pass\nprivate entity Account:\n    permits Auditor invokes self at self\n    action balance():\n        pass\n\
                entity Premium(Account):\n    action debt():\n        pass\n";
    let all = said(wide, codes::GATE_NOT_ON_PATH);
    assert!(all.len() == 1 && all[0].contains("Premium.debt"), "{all:?}");
    // The narrower target is fine.
    assert_eq!(errors(&wide.replace("invokes self at", "invokes self.balance at"), None), [""; 0]);
    // A gate is not moved to an override.
    let family = "entity Clerk:\n    pass\nentity E0:\n    action go():\n        pass\n    permits Clerk invokes self.go at self.go\n\
                  entity E1(E0):\n    override action go():\n        pass\n";
    let all = said(family, codes::GATE_NOT_ON_PATH);
    assert!(all.len() == 1 && all[0].contains("E1.go"), "{all:?}");
    // With 8, an heir is on the way to what it inherits when used on it, but not to a static.
    let heir = |member: &str| {
        format!(
            "entity Clerk:\n    pass\nentity E0:\n    {member}:\n        pass\nentity E1(E0):\n    permits E1 invokes self at E1\n"
        )
    };
    assert_eq!(errors(&heir("action a()"), None), [""; 0]);
    // The static is also something of E0 that runs, over which E1 has no say.
    assert_eq!(errors(&heir("static action a()"), None), [codes::GATE_NOT_ON_PATH, codes::INVALID_ISSUER]);
}

/// 5 and F08: a family is created at the concrete declaration of each member.
#[test]
fn creation_is_judged_for_each_member_of_a_family() {
    table(&exhibit("F08"), &[("*", CREATES, "Key", "never"), ("*", CREATES, "SpareKey", "always")]);
    let source = |rule: &str, mark: &str| {
        format!(
            "model Shop:\n    action make():\n        pass\n\
             guarded entity Key:\n    pass\n{mark}entity Spare(Key):\n    pass\n{rule}\n"
        )
    };
    table(
        &source("permits Shop creates Key", "guarded "),
        &[
            ("Shop.make", CREATES, "Key", "always"),
            ("Shop.make", CREATES, "Spare", "always"),
            ("*", CREATES, "Spare", "never"),
        ],
    );
    table(&source("blocks * creates Key", ""), &[("*", CREATES, "Spare", "never")]);
    // External actors can be let in here too.
    table(
        &source("permits environment creates Key", "guarded "),
        &[("*", CREATES, "Spare", "always"), ("Shop.make", CREATES, "Spare", "never")],
    );
    // A private heir decides for itself: a warning in passing, an error if it is named.
    let hidden = source("permits Shop creates Key", "private ");
    assert_eq!(found(&hidden), (vec![], vec![codes::PARTIAL_GRANT]));
    assert_eq!(errors(&source("permits Shop creates Spare", "private "), None), [codes::INVALID_ISSUER]);
}

/// 11: an entity contains nothing that can be created.
#[test]
fn an_entity_has_no_members_to_create() {
    let a = analyzed("entity Key:\n    permits * creates self.*\n", None);
    let e: Vec<_> = a.errors().collect();
    assert_eq!(e.len(), 1);
    assert!(e[0].code == "E3004" && format!("{} {:?}", e[0].message, e[0]).contains("creates self"), "{:?}", e[0]);
}

/// 6: every private gate on the way is listed, each once.
#[test]
fn all_closed_gates_are_listed() {
    let one = |source: &str| {
        let mut all = said(source, codes::PARTIAL_GRANT);
        assert_eq!(all.len(), 1, "{all:?}");
        all.remove(0)
    };
    let text = one(&exhibit("F19"));
    assert!(text.contains("private `Latch.unlock`") && text.contains("still opens Door.unlock"), "{text}");
    // Container and member, and the container once for both members.
    let text = one("entity Clerk:\n    pass\nmodel Bank:\n    guarded action open():\n        pass\n    permits Clerk invokes self\n    \
         private entity Box:\n        private action a():\n            pass\n        action b():\n            pass\n");
    assert_eq!(text.matches("private `Bank.Box`").count(), 1, "{text}");
    assert!(text.contains("`Bank.Box.a`") && text.contains("still opens Bank.open"), "{text}");
}

/// 7: an override is behind its own gate, for the parent's methods and grants as well.
#[test]
fn an_override_keeps_its_own_gate() {
    let m = model(&exhibit("F19"));
    for who in ["Door.service", "Robot.go"] {
        assert_eq!(admitted(&m, who, INVOKES, "Door.unlock"), "always", "{who}");
        assert_eq!(admitted(&m, who, INVOKES, "Latch.unlock"), "never", "{who}");
    }
    // A grant of the heir repairs one of them, not the other.
    let repaired =
        exhibit("F19").replace("entity Latch(Door):", "entity Latch(Door):\n    permits Robot invokes self.unlock");
    table(
        &repaired,
        &[("Robot.go", INVOKES, "Latch.unlock", "always"), ("Door.service", INVOKES, "Latch.unlock", "never")],
    );
}

/// 8 and F09: what is inherited is behind the gates of its declaration and of the object's own type.
#[test]
fn an_inherited_member_is_behind_the_gates_of_both_places() {
    table(
        &exhibit("F09"),
        &[
            ("*", INVOKES, "Bank.Safe.open", "never"),
            ("*", INVOKES, "Bank.Till.open", "never"),
            ("*", INVOKES, "Box.open", "always"),
        ],
    );
    let source = |up: &str, down: &str, rules: &str| {
        format!(
            "model Client:\n    action go():\n        pass\n\
             {up}model Shelf:\n    {rules}\n    entity Box:\n        action open():\n            pass\n\
             \x20       static action count():\n            pass\n\
             {down}model Bank:\n    entity Safe(Shelf.Box):\n        action lock():\n            pass\n"
        )
    };
    let calls = |source: &str, what: &str| admitted(&model(source), "Client.go", INVOKES, what);
    // One protected place at a time, then both.
    for (up, down, want) in
        [("", "", "always"), ("private ", "", "never"), ("", "private ", "never"), ("private ", "private ", "never")]
    {
        assert_eq!(calls(&source(up, down, "NOTHING"), "Bank.Safe.open"), want, "{up}{down}");
    }
    // A grant at one of two gates is not enough, wherever it is.
    let shelf = "permits Client invokes self";
    let bank = |s: String| s.replace("model Bank:\n", "model Bank:\n    permits Client invokes self\n");
    assert_eq!(calls(&source("guarded ", "", shelf), "Bank.Safe.open"), "always");
    assert_eq!(calls(&source("guarded ", "guarded ", shelf), "Bank.Safe.open"), "never");
    assert_eq!(calls(&bank(source("", "guarded ", "NOTHING")), "Bank.Safe.open"), "always");
    assert_eq!(calls(&bank(source("private ", "guarded ", "NOTHING")), "Bank.Safe.open"), "never");
    assert_eq!(calls(&bank(source("guarded ", "guarded ", shelf)), "Bank.Safe.open"), "always");
    // A static member has no object, so only its declaration counts. There is one, called either way.
    assert_eq!(calls(&source("", "private ", "NOTHING"), "Bank.Safe.count"), "always");
    assert_eq!(calls(&source("private ", "", "NOTHING"), "Bank.Safe.count"), "never");
    // The same holds for methods that are not listed, depending on the object.
    let text = calls(&source("", "private ", "NOTHING"), "Shelf.Box.?");
    assert!(text.contains("Bank.Safe"), "{text}");
}

/// 9 and F10: a model contains what its objects inherit, and only when used on them.
#[test]
fn a_model_contains_what_its_objects_can_do() {
    table(
        &exhibit("F10"),
        &[
            ("Robot.?", INVOKES, "Bank.Safe.open", "never"),
            ("Robot.?", INVOKES, "Bank.Safe.lock", "never"),
            ("Robot.?", INVOKES, "Box.open", "always"),
        ],
    );
    let source = |rule: &str| {
        format!(
            "entity Box:\n    action open():\n        pass\n    static action count():\n        pass\n\
             model Bank:\n    {rule}\n    entity Safe(Box):\n        action lock():\n            pass\n\
             entity Robot:\n    action go():\n        pass\n"
        )
    };
    // A static of a type elsewhere is not in the model.
    table(&source("blocks Robot invokes self"), &[("Robot.go", INVOKES, "Bank.Safe.count", "always")]);
    // As subject: the inherited method on a safe acts for the bank.
    table(
        &source("blocks self invokes Robot"),
        &[
            ("Bank.Safe.open", INVOKES, "Robot.go", "never"),
            ("Box.open", INVOKES, "Robot.go", "always"),
            ("Box.count", INVOKES, "Robot.go", "always"),
        ],
    );
    // In an exclusion.
    table(
        &(source("NOTHING") + "blocks Robot invokes (* except Bank)\n"),
        &[("Robot.go", INVOKES, "Bank.Safe.open", "always"), ("Robot.go", INVOKES, "Box.open", "never")],
    );
}

/// 9: an entity contains its heirs' additions and the statics that it inherits, which stay one method.
#[test]
fn an_entity_contains_additions_and_inherited_statics() {
    let source = |rule: &str| {
        format!(
            "entity Base:\n    static action count():\n        pass\n\
             entity Mid(Base):\n    pass\n\
             entity Heir(Mid):\n    action extra():\n        pass\n\
             model Client:\n    action go():\n        pass\n{rule}\n"
        )
    };
    let m = model(&source("blocks Client invokes Mid"));
    for what in ["Heir.extra", "Base.count", "Mid.count", "Heir.count"] {
        assert_eq!(admitted(&m, "Client.go", INVOKES, what), "never", "{what}");
    }
    // Whoever issues it needs a say over the method, not only over the name used for it.
    let inside = source("NOTHING").replace("Mid(Base):\n    pass", "Mid(Base):\n    blocks Client invokes self");
    assert_eq!(errors(&inside, None), [codes::THIRD_PARTY_BLOCK]);
}

/// 10: two objects named `self` are one, and what runs on none is not bound.
#[test]
fn self_binds_objects_only() {
    let source = |rule: &str, mark: &str| {
        format!(
            "entity Door:\n    {rule} self invokes self.shut\n    {mark}action shut():\n        pass\n\
             entity Heir(Door):\n    action walk():\n        pass\n    static action sweep():\n        pass\n"
        )
    };
    let m = model(&source("blocks", ""));
    let walk = admitted(&m, "Heir.walk", INVOKES, "Door.shut");
    assert!(walk.contains("self = actor"), "{walk}");
    assert_eq!(admitted(&m, "Heir.sweep", INVOKES, "Door.shut"), "never");
    // Unlisted methods can be either, and the answer says so.
    let unlisted = admitted(&m, "Heir.?", INVOKES, "Door.shut");
    assert!(unlisted.contains("self = actor") && unlisted.contains("!(actor is a Heir)"), "{unlisted}");
    // An heir needs no grant for what it inherits (D80).
    let m = model(&source("permits", "private "));
    for who in ["Heir.walk", "Heir.sweep", "Heir.?"] {
        assert_eq!(admitted(&m, who, INVOKES, "Door.shut"), "always", "{who}");
    }
    let r = model(&exhibit("F04")).policies[0].review.clone().unwrap();
    assert!(r.tied.contains(&"Heir.walk".into()) && r.untied.contains(&"Heir.sweep".into()), "{r:?}");
    assert!(!r.tied.contains(&"Heir.sweep".into()), "{r:?}");
    // In a method and in a state `self` is a value.
    let source = "entity Door:\n    attribute ~a(self) := opaque \"A\"\n    state ~Open(self) where self.~a():\n        blocks self invokes self.shut\n\
                  \x20   action shut():\n        pass\n    static action sweep():\n        pass\n";
    table(source, &[("Door.sweep", INVOKES, "Door.shut", "always")]);
}

/// 12: a rule in a method is about that method, one in an effect about that effect.
#[test]
fn methods_and_effects_speak_for_themselves() {
    assert_eq!(errors(&exhibit("A01"), None), [codes::INVALID_ISSUER]);
    let source = |rule: &str| {
        format!(
            "entity Clerk:\n    action go():\n        pass\n\
             entity Account:\n    guarded action suspend():\n        pass\n    private action hidden():\n        pass\n\
             \x20   guarded action review():\n        {rule}\n"
        )
    };
    for (rule, want) in [
        ("permits Clerk invokes Account.review", None),
        ("blocks Account.review invokes self.suspend", None),
        ("blocks tree invokes Account.suspend", None),
        ("permits Clerk invokes self.suspend", Some(codes::INVALID_ISSUER)),
        ("permits Clerk invokes self.hidden", Some(codes::INVALID_ISSUER)),
        ("blocks Clerk invokes self.suspend", Some(codes::THIRD_PARTY_BLOCK)),
    ] {
        assert_eq!(errors(&source(rule), None), want.into_iter().collect::<Vec<_>>(), "{rule}");
    }
    let effect = |rule: &str| {
        format!(
            "model Sink:\n    action persist():\n        pass\n    guarded effect Sent():\n        {rule}\n    guarded effect Lost():\n        pass\n"
        )
    };
    table(
        &effect("permits Sink.persist generates self"),
        &[("Sink.persist", GENERATES, "Sink.Sent", "always"), ("*", GENERATES, "Sink.Sent", "never")],
    );
    assert_eq!(errors(&effect("permits Sink.persist generates Sink.Lost"), None), [codes::INVALID_ISSUER]);
}

/// 12: arguments do not take a rule out of the test (they are no receiver).
#[test]
fn a_rule_with_arguments_needs_an_issuer_too() {
    let source = "effect Ping(t: Other)\nentity Clerk:\n    action go():\n        pass\n\
                  entity Other:\n    blocks Clerk generates Ping(self)\n";
    assert_eq!(errors(source, None), [codes::THIRD_PARTY_BLOCK]);
}

/// 13: F13 to F15b stay.
#[test]
fn composition_speaks_for_the_pairs_that_it_brings_together() {
    assert_eq!(errors(&exhibit("F13"), None), [""; 0]);
    assert_eq!(errors(&exhibit("F14"), None), [codes::THIRD_PARTY_BLOCK]);
    let till = "model Bank:\n    NOTHING\n    closes action *\n    entity Till:\n        action count():\n            pass\n        blocks Robot invokes Bank\n\
                entity Robot:\n    pass\n";
    assert_eq!(errors(till, None), [""; 0]);
    // An unrelated member invalidates the rule.
    let all = said(&till.replace("NOTHING", "action pause():\n        pass"), codes::THIRD_PARTY_BLOCK);
    assert!(all[0].contains("Bank.pause") && all[0].contains("targets in `Bank.Till`"), "{all:?}");
}

/// 14: a grant that a heir to come can use is not redundant.
#[test]
fn an_heir_to_come_can_need_a_grant() {
    let source = |who: &str, seal: &str| {
        format!("entity Queue:\n    private action drain():\n        pass\n    permits {who} invokes self.drain\n    action push():\n        pass\n{seal}")
    };
    assert_eq!(found(&source("Queue", "")).1, [""; 0]);
    assert_eq!(found(&source("Queue", "closes entity *(Queue)\n")).1, [codes::REDUNDANT_GRANT]);
    // One listed method of the owner is no such heir.
    assert_eq!(found(&source("Queue.push", "")).1, [codes::REDUNDANT_GRANT]);
}

/// 15, A02 and F20: a grant without effect by construction.
#[test]
fn grants_that_do_nothing_are_reported() {
    let source = |rules: &str| {
        format!(
            "guarded effect Ping(t: Tool)\nentity Tool:\n    guarded action on():\n        pass\n    action off():\n        pass\n{}\
             entity Clerk:\n    pass\n",
            indented(rules)
        )
    };
    for rules in [
        // A second grant and a block that hides it change nothing about what a grant contributes.
        "permits Clerk invokes self.on\npermits Clerk invokes self.on",
        "permits Clerk invokes self.on\nblocks Clerk invokes self.on",
        // The payload is no receiver.
        "permits self generates Ping(self)",
        // An heir or a method to come may have a gate that it opens.
        "permits Clerk invokes self",
    ] {
        assert_eq!(found(&source(rules)).1, [""; 0], "{rules}");
    }
    // The heir's override of an open action may be guarded, unless there is no heir.
    let sealed = |rules: &str| source(rules) + "closes entity *(Tool)\n";
    for rules in
        ["permits Clerk invokes self.off", "permits Tool.on invokes self.off", "permits Clerk invokes self.on at self"]
    {
        assert_eq!(found(&sealed(rules)), (vec![], vec![codes::INEFFECTIVE_GRANT]), "{rules}");
    }
    assert_eq!(found(&sealed("permits Clerk invokes self.on")).1, [""; 0]);
}

/// 16, F16 and F17: an exception takes something out of the grant only.
#[test]
fn exceptions_that_do_nothing_are_reported() {
    let source = |rules: &str| {
        format!(
            "entity Queue:\n    private action fill():\n        pass\n    attribute ~free(self) := opaque \"Free\"\n{}\
             \x20   action push():\n        pass\n    action reset():\n        pass\nentity Clerk:\n    action go():\n        pass\n",
            indented(rules)
        )
    };
    let idle = |rules: &str| said(&source(rules), codes::INEFFECTIVE_EXCEPTION);
    let grant = "permits (* except Queue.reset) invokes self.fill";
    let all = idle(grant);
    assert!(all.len() == 1 && all[0].contains("Queue.reset still invokes Queue.fill"), "{all:?}");
    // Outsiders are really excepted, and a block without a condition does what the exception does not.
    for rules in [
        "permits (* except Clerk) invokes self.fill",
        "permits (* except environment) invokes self.fill",
        &format!("{grant}\nblocks Queue.reset invokes self.fill"),
        // Outsiders keep what is open to everybody, but not by being declared inside.
        "permits (* except Clerk) invokes self",
    ] {
        assert_eq!(idle(rules), [""; 0], "{rules}");
    }
    // What the exception takes out completely is not opened for anybody.
    let m = model(&source("permits Clerk invokes (self except self.fill)"));
    assert_eq!(opens(&m, "Queue#permits[1]"), [""; 0]);
    // A block that holds sometimes leaves the rest, and the scope has the condition (exhibit H04).
    let state = format!("{grant}\nstate ~Free(self) where self.~free():\n    blocks Queue.reset invokes self.fill");
    let all = idle(&state);
    assert!(all.len() == 1 && all[0].contains("Queue.reset still invokes Queue.fill unless"), "{all:?}");
    let m = model(&source(&state));
    let unsure: Vec<_> = m.policies.iter().filter_map(|p| p.review.as_ref()).flat_map(|r| r.unsure.clone()).collect();
    assert!(unsure.len() == 1 && unsure[0].contains("Queue.reset"), "{unsure:?}");
}

/// Access 31 to 33 under D93: when the two warnings about idle rules speak.
#[test]
fn warnings_say_only_what_is_certain() {
    let grants = |source: &str| said(source, codes::INEFFECTIVE_GRANT).len();
    // 31: a public family that is closed can gain nothing; an open one can.
    let public =
        "entity Desk:\n    permits Clerk invokes self\n    action ring():\n        pass\nentity Clerk:\n    pass\n";
    assert_eq!(grants(public), 0);
    let closed = public.replace("    action ring", "    closes action *\n    action ring");
    assert_eq!(grants(&closed), 0, "an heir may guard its override");
    assert_eq!(grants(&closed.replace("entity Desk", "final entity Desk")), 1);
    // An empty collection is no reason to warn (D97).
    let none = "final entity Desk:\n    closes action *\n    permits Clerk invokes self\nentity Clerk:\n    pass\n";
    assert_eq!(grants(none), 0);

    let idle = |source: &str| said(source, codes::INEFFECTIVE_EXCEPTION);
    // 32: Clerk may ring because everybody may. That is no default of the insiders.
    let outside = "final entity Desk:\n    closes action *\n    permits (* except Clerk) invokes self\n    action ring():\n        pass\nentity Clerk:\n    pass\n";
    assert_eq!(idle(outside), [""; 0]);
    // A protected descendant is another matter and changes nothing about that.
    let heir = outside.replace("final entity Desk", "entity Desk") + "guarded entity Counter(Desk):\n    pass\n";
    assert_eq!(idle(&heir), [""; 0]);
    // 33: the exception and what survives it belong to the same state.
    let desk = |busy: &str, rest: &str| {
        format!(
            "final entity Desk:\n    closes action *\n    attribute ~busy(self) := opaque \"Busy\"\n    \
             private action reset():\n        pass\n    action ring():\n        pass\n{rest}    \
             state ~Busy(self) where self.~busy():\n        permits (* except Desk.ring) invokes self.reset\n{busy}"
        )
    };
    let all = idle(&desk("", ""));
    assert!(all.len() == 1 && all[0].contains("Desk.ring still invokes Desk.reset"), "{all:?}");
    // A block that covers it in that state suppresses the warning. One for another state does not.
    assert_eq!(idle(&desk("        blocks Desk.ring invokes self.reset\n", "")), [""; 0]);
    let free = "    state ~Free(self) where !self.~busy():\n        blocks Desk.ring invokes self.reset\n";
    assert_eq!(idle(&desk("", free)).len(), 1);
}

/// 16: only a block that always holds takes the warning away, and only local admission causes it.
#[test]
fn exceptions_are_judged_by_what_lets_the_actor_in() {
    let h04 = exhibit("H04");
    let all = said(&h04, codes::INEFFECTIVE_EXCEPTION);
    assert!(all.len() == 1 && all[0].contains("Safe.peek still invokes Safe.open unless"), "{all:?}");
    let always = h04.replace("    state Hot(self):\n        blocks", "    blocks");
    assert_ne!(h04, always);
    assert_eq!(said(&always, codes::INEFFECTIVE_EXCEPTION), [""; 0]);
    // In the state of the grant this block always holds. Both were found by the oracle's random designs.
    let warned = |source: &str, block: &str| said(&source.replace("BLOCK", block), codes::INEFFECTIVE_EXCEPTION).len();
    let shared = "entity Safe:
    private action code():
        pass
    state ~Hot(self):
        permits self invokes (self.* except Safe.code)
        BLOCK
    action peek():
        pass
";
    assert_eq!((warned(shared, "NOTHING"), warned(shared, "blocks self invokes self.*")), (1, 0));
    // A block about one object leaves the others.
    let one = "entity Safe:
    blocks self invokes self.code
    permits Safe invokes (self except Safe.code)
    private action code():
        pass
    action peek():
        pass
";
    assert_eq!(warned(one, ""), 1);
}

/// F05 after D74: an action that a condition restrains or favours may change what it depends on.
#[test]
fn changes_to_a_condition_are_reported() {
    let source = |body: &str| {
        format!(
            "entity Agent:\n    attribute ~flag(self) := opaque \"Flag\"\n    attribute ~held(self) := !self.~flag()\n\
             \x20   state ~Held(self) where self.~held():\n        blocks self invokes Net.send\n    closes action *\n\
             \x20   action clear():\n        {body}\nmodel Net:\n    action send():\n        pass\n"
        )
    };
    let all = said(&source("changes only self.~flag()"), codes::CONDITION_WRITE);
    assert!(all.len() == 1 && all[0].contains("Agent.flag") && all[0].contains("Agent.held"), "{all:?}");
    assert_eq!(said(&source("changes nothing"), codes::CONDITION_WRITE), [""; 0]);
    // Neither is it one where the inventory lists somebody else.
    let listed = source("pass")
        .replace("    closes action *\n", "    closes action *\n    closed * changes Agent.~flag():\n        pass\n");
    assert_eq!(said(&listed, codes::CONDITION_WRITE), [""; 0]);
}

/// 10: `self` at one end only ties nothing, in an `except` as elsewhere. Found by the oracle's random designs.
#[test]
fn a_lone_self_in_an_exception_is_the_whole_entity() {
    let source = |rule: &str| {
        format!(
            "{}entity Box:\n    {rule}\n    action look():\n        pass\nentity Clerk:\n    action go():\n        pass\n",
            if rule.starts_with("permits") { "private " } else { "" }
        )
    };
    let heir = "entity Crate(Box):\n    action pack():\n        pass\n";
    table(
        &(source("permits (* except self) creates self") + heir),
        // A crate is a box, and what it adds is not declared in `Box`.
        &[("Clerk.go", CREATES, "Box", "always"), ("Crate.pack", CREATES, "Box", "never")],
    );
    table(
        &source("blocks (* except self) creates self"),
        &[("Clerk.go", CREATES, "Box", "never"), ("Box.look", CREATES, "Box", "always")],
    );
    // With two ends it is about one object.
    let text = admitted(&model(&source("blocks (* except self) invokes self.look")), "Box.look", INVOKES, "Box.look");
    assert!(text.contains("!(actor = self)"), "{text}");
}

/// 4: static methods that nobody has listed do not spoil a gate, listed ones do.
#[test]
fn unlisted_statics_leave_a_named_gate_alone() {
    let source = |member: &str| {
        format!("entity Box:\n    {member}\nmodel Bank:\n    guarded entity Safe(Box):\n        permits Clerk invokes self at Bank.Safe\nentity Clerk:\n    pass\n")
    };
    assert_eq!(errors(&source("action open():\n        pass"), None), [""; 0]);
    // That one is also out of the reach of `Bank.Safe`.
    let listed = errors(&source("static action open():\n        pass"), None);
    assert_eq!(listed, [codes::GATE_NOT_ON_PATH, codes::INVALID_ISSUER]);
}

/// 12: a rule in a method that matches nothing yet still has to be about the method.
#[test]
fn a_rule_without_matches_is_judged_by_its_names() {
    let source = |rule: &str| {
        format!("model Desk:\n    action act():\n        {rule}\nmodel Other:\n    action go():\n        pass\n")
    };
    for rule in ["permits * generates Other", "permits self generates Other", "permits Desk generates Desk"] {
        assert_eq!(errors(&source(rule), None), [codes::INVALID_ISSUER], "{rule}");
    }
    assert_eq!(errors(&source("permits Desk.act generates Other"), None), [""; 0]);
}

/// 8: conditions on the kind of object that hold for all, or for none, are no conditions.
#[test]
fn conditions_that_hold_for_every_kind_are_settled() {
    let m = model(
        "entity Box:\n    action open():\n        pass\nguarded model Bank:\n    permits Clerk invokes self\n    entity Safe(Box):\n        pass\n\
         entity Clerk:\n    action go():\n        pass\nentity Guest:\n    action go():\n        pass\n",
    );
    assert_eq!(admitted(&m, "Clerk.go", INVOKES, "Box.?"), "always");
    assert!(admitted(&m, "Guest.go", INVOKES, "Box.?").contains("Bank.Safe"));
}

/// 14, D80: an abstract method has no body, and whoever implements it inherits what is private.
#[test]
fn an_abstract_method_acts_as_an_heir_would() {
    let source = |more: &str| {
        format!(
            "abstract entity Task:
    attribute ~secret(self) := opaque \"Secret\"
    {more}
    guarded action reveal():
        pass
    guarded abstract action prepare():
        pass
    abstract action run():
        pass
    closes action *
entity Job(Task):
    guarded override action prepare():
        pass
    override action run():
        pass
"
        )
    };
    let m = model(&source("NOTHING"));
    assert_eq!(admitted(&m, "Task.run", INVOKES, "Task.reveal"), "always");
    // What an heir has to declare itself is its own.
    assert_eq!(admitted(&m, "Task.run", INVOKES, "Task.prepare"), "always");
    let auth = Authority::new(&m);
    let secret = fact(&m, "Task.secret");
    assert!(auth.may_change(actor(&m, "Task.run"), secret) && auth.may_change(actor(&m, "Task.reveal"), secret));
    // A proof has no more to allow for.
    let all = Authority::with(&m, Options::default().for_proofs());
    assert!(all.admitted(actor(&m, "Task.run"), INVOKES, target(&m, INVOKES, "Task.reveal")).is_always());
    assert!(all.may_change(actor(&m, "Task.run"), secret));
    // Restrictions reach it like any other action.
    assert_ne!(
        admitted(&model(&source("blocks self invokes self.reveal")), "Task.run", INVOKES, "Task.reveal"),
        "always"
    );
}

/// 8, 14: an implementation to come runs on an object of its own heir, and the gate of the abstract type is
/// not in front of what that object inherits from further up (exhibit H08).
#[test]
fn an_implementation_to_come_meets_its_own_object() {
    let source = "entity Task:
    private action sealed():
        pass
    action look():
        pass
guarded abstract entity Sub(Task):
    permits * invokes self
    guarded action help():
        pass
    abstract action hold():
        pass
";
    table(source, &[("Sub.hold", INVOKES, "Task.sealed", "always"), ("Sub.hold", INVOKES, "Sub.look", "always")]);
    // The declared heir has the same on its own object.
    let declared = format!("{source}guarded entity Job(Sub):\n    override action hold():\n        pass\n");
    table(&declared, &[("Job.hold", INVOKES, "Job.look", "always")]);
}

/// 4, 8, 9: a gate that only an inherited member has is on the path of that member (exhibits H01, H07).
#[test]
fn a_gate_of_an_inherited_member_can_be_named() {
    let h01 = "entity Box:
    guarded action flag():
        pass
model Bank:
    permits Robot invokes self.flagged at Box.flag
    entity Safe(Box):
        pass
entity Robot:
    action go():
        pass
"
    .replace("self.flagged", "Safe.flag");
    assert_eq!(errors(&h01, None), [""; 0]);
    let row = |source: &str| admitted(&model(source), "Robot.go", INVOKES, "Bank.Safe.flag");
    assert_eq!(row(&h01), row(&h01.replace(" at Box.flag", "")));
    // `Bank` has no say over a private one.
    assert_eq!(errors(&h01.replace("guarded action", "private action"), None), [codes::INVALID_ISSUER]);
    // A gate elsewhere stays an error.
    assert_eq!(errors(&h01.replace("at Box.flag", "at Robot.go"), None), [codes::GATE_NOT_ON_PATH]);
}

/// 14: an heir outside a model is no member of it, so it cannot need the model's grant (exhibit H03).
#[test]
fn an_open_type_in_a_model_hides_no_redundant_grant() {
    let h03 = "model Bank:
    permits self invokes self.till
    guarded action till():
        pass
    entity Safe:
        action go():
            pass
entity Vault(Bank.Safe):
    action look():
        pass
";
    assert_eq!(said(h03, codes::REDUNDANT_GRANT).len(), 1);
    assert_eq!(
        said(&h03.replace("permits self invokes", "permits Bank.Safe invokes"), codes::REDUNDANT_GRANT),
        [""; 0]
    );
}

/// An inherited member can lie behind the gate of its declaration and that of the receiver. Only an heir inside
/// the first scope, which its rules then cover too, gets through both (D80, D94, D95).
#[test]
fn an_heir_can_lie_in_the_model_of_an_ancestor() {
    let source = "guarded entity Outer(V.Inner):\n    pass\n\
                  guarded model V:\n    permits self.* invokes V.*\n    entity Inner:\n        action run():\n            pass\n";
    let m = model(source);
    for heir in ["Outer.<heir of Outer>", "V.<heir of Outer>"] {
        assert_eq!(m.types.iter().any(|t| t.path == heir), heir.starts_with('V'), "{heir}");
    }
    assert_eq!(admitted(&m, "V.<heir of Outer>.?", INVOKES, "Outer.run"), "always");
    let outside = admitted(&m, "Outer.?", INVOKES, "Outer.run");
    assert!(outside.starts_with("actor is a Outer and") && outside.contains("V.<heir of Outer>"), "{outside}");
}

/// A rule may leave room for either of two heirs and not for both.
#[test]
fn heirs_that_exclude_each_other() {
    let source = "guarded model V:\n    blocks V.B.run invokes V.C.stop\n    private entity A:\n        private action run():\n            pass\n\
                  \x20   entity B(V.A):\n        pass\n    private entity C(V.A):\n        action stop():\n            pass\n";
    let m = model(source);
    let path = |t| m.ty(t).path.as_str();
    let apart: Vec<_> = m.apart.iter().map(|(a, b)| (path(*a), path(*b))).collect();
    assert!(!apart.is_empty());
    assert!(apart.iter().all(|(a, b)| !a.starts_with("V.") && !b.starts_with("V.")), "{apart:?}");
}
