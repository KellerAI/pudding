//! Laws of the authority engine on many small random designs.

use pudding_sema::analyze_sources;
use pudding_sema::authority::*;
use pudding_sema::core::{Model, Verb};
use std::collections::BTreeMap;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 16
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len())]
    }
}

/// Access of each declaration and the policies of each scope; everything else is fixed.
#[derive(Clone)]
struct Design {
    access: Vec<&'static str>,
    policies: BTreeMap<&'static str, Vec<String>>,
    extra: &'static str,
    extra_member: &'static str,
}

const ACTORS: &[&str] = &[
    "*",
    "Safe",
    "Safe.lock",
    "Vault",
    "Robot",
    "Robot.go",
    "Rover",
    "(* except Robot)",
    "(Robot.* except Rover)",
    "Yard",
];

impl Design {
    fn random(rng: &mut Rng) -> Design {
        let access = (0..7).map(|_| rng.pick(&["", "", "guarded ", "private "])).collect();
        let mut d = Design { access, policies: BTreeMap::new(), extra: "", extra_member: "" };
        for _ in 0..rng.below(7) {
            let kind = rng.pick(&["permits", "permits", "blocks"]);
            d.add(rng, kind);
        }
        d
    }

    /// Append a rule. Its issuer may turn out not to be entitled to it.
    fn add(&mut self, rng: &mut Rng, kind: &str) {
        let scope = rng.pick(&["Yard", "Safe", "Robot", "root", "root", "Hot"]);
        let actor = if matches!(scope, "root" | "Yard") {
            rng.pick(ACTORS)
        } else {
            rng.pick(&["self", "Robot", "*", "Rover.go", "environment"])
        };
        let mut actions = vec![
            "invokes Yard.Safe.peek",
            "invokes Yard.Safe.*",
            "invokes Yard.Safe.lock",
            "invokes Yard.Safe",
            "invokes Yard",
            "invokes Robot.go",
            "creates Yard.Safe",
            "generates Yard.Ping",
            "generates Yard.Ping(*)",
            "invokes Rover.*",
        ];
        if scope == "Safe" {
            actions = vec!["invokes self.peek", "invokes self.lock", "invokes self", "creates self", "invokes self.*"];
        }
        let rule = format!("{kind} {actor} {}", rng.pick(&actions)).replace("Vault", "Yard");
        self.policies.entry(scope).or_default().push(rule);
    }

    fn text(&self) -> String {
        let a = &self.access;
        let hot = if self.policies.contains_key("Hot") { "" } else { "            pass\n" };
        let rules = |scope: &str, indent: &str| -> String {
            let list = self.policies.get(scope).into_iter().flatten();
            // Inside the yard `Safe` is in scope; elsewhere it needs its path.
            list.map(|r| format!("{indent}{}\n", r.replace(" Safe", " Yard.Safe").replace("(Safe", "(Yard.Safe")))
                .collect()
        };
        format!(
            r#"{root}{access0}model Yard:
{yard}    {access1}effect Ping(s: Safe)
    {access2}entity Safe:
        attribute ~open(self) := opaque "Open"
{safe}        state ~Hot(self):
{hot}        {access4}action lock():
            pass
        {access3}action peek():
            pass
{member}
{access5}entity Robot:
{robot}    {access6}action go():
        pass
entity Rover(Robot):
    action roll():
        pass
{extra}"#,
            root = rules("root", ""),
            yard = rules("Yard", "    "),
            safe = rules("Safe", "        "),
            hot = rules("Hot", "            ") + hot,
            robot = rules("Robot", "    "),
            member = self.extra_member,
            extra = self.extra,
            access0 = a[0],
            access1 = a[1],
            access2 = a[2],
            access3 = a[3],
            access4 = a[4],
            access5 = a[5],
            access6 = a[6],
        )
    }

    fn model(&self) -> Option<Model> {
        let text = self.text();
        let a = analyze_sources(&[("/m/main.pudding", &text)], "/m/main.pudding", None);
        // A grant by the wrong issuer or a third-party block is fine to generate; nothing else is.
        let bad: Vec<_> = a.errors().filter(|d| !d.code.starts_with("E3")).map(|d| d.message.clone()).collect();
        assert!(bad.is_empty(), "{bad:?}\n{text}");
        a.model
    }
}

type Table = BTreeMap<(String, &'static str, String), Decision>;

fn table(a: &Authority) -> Table {
    let mut out = Table::new();
    for actor in a.actors() {
        for verb in [Verb::Creates, Verb::Invokes, Verb::Generates] {
            for target in a.targets(verb) {
                out.insert(
                    (a.actor_path(actor), verb.keyword(), a.target_path(target)),
                    a.admitted(actor, verb, target),
                );
            }
        }
    }
    out
}

/// Truth under a pseudo-random reading of the conditions; equal conditions read alike.
fn holds(d: &Decision, m: &Model, world: u64) -> bool {
    fn cond(c: &Cond, m: &Model, world: u64) -> bool {
        match c {
            Cond::All(items) => items.iter().all(|c| cond(c, m, world)),
            Cond::Any(items) => items.iter().any(|c| cond(c, m, world)),
            Cond::Not(c) => !cond(c, m, world),
            Cond::Match(_) => {
                c.text(m).bytes().fold(world | 1, |h, b| (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3)) >> 20 & 1
                    == 1
            }
        }
    }
    match d {
        Decision::Always => true,
        Decision::Never => false,
        Decision::When(c) => cond(c, m, world),
    }
}

/// Every action allowed in the first is allowed in the second, in every reading.
fn assert_within(a: (&Table, &Model), b: (&Table, &Model), text: &str) {
    for (key, first) in a.0 {
        let second = &b.0[key];
        for world in 0..12 {
            let world = world * 0x9E37_79B9;
            assert!(
                !holds(first, a.1, world) || holds(second, b.1, world),
                "{key:?}: {} -> {}\n{text}",
                first.text(a.1),
                second.text(b.1)
            );
        }
    }
}

fn run(seed: u64, wanted: usize, mut check: impl FnMut(&mut Rng, &Design, &Model) -> bool) {
    let mut rng = Rng(seed);
    let mut done = 0;
    for _ in 0..wanted * 200 {
        let d = Design::random(&mut rng);
        let Some(m) = d.model() else { continue };
        done += usize::from(check(&mut rng, &d, &m));
        if done == wanted {
            return;
        }
    }
    panic!("only {done} valid designs");
}

/// The number of entities that stand for undeclared heirs depends on what the design says about places.
fn declared(m: &Model) -> Authority<'_> {
    Authority::with(m, Options { declared: true, ..Options::default() })
}

fn grown(kind: &'static str, seed: u64) {
    let mut changed = 0;
    run(seed, 300, |rng, d, m| {
        let mut next = d.clone();
        next.add(rng, kind);
        let Some(n) = next.model() else { return false };
        let (before, after) = (table(&declared(m)), table(&declared(&n)));
        let (a, b) = ((&before, m), (&after, &n));
        let (small, large) = if kind == "permits" { (a, b) } else { (b, a) };
        assert_within(small, large, &next.text());
        changed += usize::from(before.iter().any(|(k, d)| d.text(m) != after[k].text(&n)));
        true
    });
    assert!(changed > 30, "only {changed} additions mattered");
}

#[test]
fn a_grant_never_removes_admission() {
    grown("permits", 11);
}

#[test]
fn a_block_never_adds_admission() {
    grown("blocks", 12);
}

#[test]
fn unrelated_declarations_change_no_decision() {
    run(13, 200, |_, d, m| {
        let mut next = d.clone();
        next.extra = "entity Tree:\n    attribute ~tall(self) := opaque \"Tall\"\n    action grow():\n        pass\n";
        next.extra_member = "        action unrelated():\n            pass\n";
        let n = next.model().expect("still valid");
        let (before, after) = (table(&declared(m)), table(&declared(&n)));
        for (k, d) in &before {
            assert_eq!(d.text(m), after[k].text(&n), "{k:?}\n{}", next.text());
        }
        true
    });
}

#[test]
fn withdrawing_a_rule_equals_not_writing_it() {
    run(14, 200, |rng, d, m| {
        let Some(scope) = d.policies.keys().nth(rng.below(d.policies.len().max(1))).copied() else { return false };
        let mut next = d.clone();
        let rules = next.policies.get_mut(scope).unwrap();
        let last = rules.pop().unwrap();
        if rules.is_empty() {
            next.policies.remove(scope);
        }
        let n = next.model().expect("fewer rules are valid");
        let kind = last.split(' ').next().unwrap();
        let same_kind = d.policies[scope].iter().filter(|r| r.starts_with(kind)).count();
        let owner = match scope {
            "Safe" => "Yard.Safe",
            "Hot" => "Yard.Safe.Hot",
            other => other,
        };
        let options =
            Options { without: [format!("{owner}#{kind}[{same_kind}]")].into(), declared: true, ..Options::default() };
        let (withdrawn, unwritten) = (table(&Authority::with(m, options)), table(&declared(&n)));
        for (k, d) in &unwritten {
            assert_eq!(d.text(&n), withdrawn[k].text(m), "{k:?} without {last}\n{}", d.text(m));
        }
        true
    });
}

#[test]
fn an_import_alias_changes_nothing() {
    run(15, 150, |_, d, _| {
        let library = d.text();
        let of = |alias: &str| {
            let main = format!("imports lib as {alias}\nmodel Main:\n    includes {alias}.Yard\n    permits self invokes {alias}.Yard\n    permits self invokes {alias}.Yard.*\n    action go():\n        pass\n");
            let a = analyze_sources(
                &[("/m/main.pudding", &main), ("/m/lib.pudding", &library)],
                "/m/main.pudding",
                Some("Main"),
            );
            a.model.map(|m| Authority::new(&m).to_json().to_pretty())
        };
        let first = of("lib2");
        assert_eq!(first, of("other"));
        first.is_some()
    });
}

#[test]
fn reach_contains_everything_done_directly_or_through_calls() {
    run(16, 100, |_, d, m| {
        let a = Authority::new(m);
        for actor in a.actors() {
            let reach: Vec<_> = a.reach(actor).iter().map(|p| p.kind).collect();
            for direct in a.changes(actor).into_iter().chain(a.creates(actor)) {
                assert!(reach.contains(&direct.place.kind), "{}\n{}", a.actor_path(actor), d.text());
            }
            for edge in a.calls(actor) {
                let callee = match edge.callee {
                    Target::Method(id) => Actor::Method(id),
                    Target::Unknown(o) => Actor::Unknown(o),
                    _ => unreachable!(),
                };
                assert!(
                    a.reach(callee).iter().all(|p| reach.contains(&p.kind)),
                    "{}\n{}",
                    a.actor_path(actor),
                    d.text()
                );
            }
        }
        true
    });
}
