//! Three meanings of the same formula must agree: the bounded encoding, the unbounded encoding
//! confined to as many objects, and direct evaluation of the worlds that either solver returns.

mod common;

use common::model;
use pudding_sema::core::*;
use pudding_verify::bounded::Bounded;
use pudding_verify::encode::Encoding;
use pudding_verify::layout::Layout;
use pudding_verify::session::{Answer, Definitions, Kind, Session};
use pudding_verify::translate::{Binding, Env, Past, Translator};
use pudding_verify::unbounded::Unbounded;
use pudding_verify::world::{Before, Scene, WorldValue};
use std::collections::{BTreeMap, HashMap};
use std::time::Duration;

/// Formulas are added to `Box`, where its bindings are visible.
const WORLD: &str = "
closed enum Color: Red, Green

abstract entity Shape:
    attribute ~big(self) := opaque \"big\"
    attribute round(self) := opaque \"round\"
    abstract attribute nice(self)

entity Disc(Shape):
    attribute nice(self) := self.round()

entity Tile(Shape):
    attribute nice(self) := !self.round()

abstract finite entity Site:
    static attribute ~open() := opaque \"open\"
    static attribute ~near(s: Site) := opaque \"near\"

finite entity North(Site):
    pass

finite entity South(Site):
    pass

entity Box:
    attribute ~holds(self, s: Shape) := opaque \"holds\"
    attribute ~painted(self, c: Color) := opaque \"painted\"
    attribute ~full(self) := for all Shape(s): self.~holds(s)
    given ~sole: some unique Shape(s) where self.~holds(s)
    given ~content: all Shape(s) where self.~holds(s)
    given ~large: all Shape(s) where s.~big()
";

/// A small deterministic generator.
struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % n
    }
    fn pick<'a>(&mut self, of: &'a [String]) -> &'a str {
        &of[self.below(of.len())]
    }
}

#[derive(Clone, Default)]
struct Names {
    shapes: Vec<String>,
    discs: Vec<String>,
    boxes: Vec<String>,
    colors: Vec<String>,
    sites: Vec<String>,
    count: usize,
}

/// `depth` limits nesting; `steps` allows comparison with a previous world.
fn formula(r: &mut Rng, names: &Names, depth: usize, steps: bool) -> String {
    if depth == 0 || r.below(5) == 0 {
        return atom(r, names, steps);
    }
    let sub = |r: &mut Rng| formula(r, names, depth - 1, steps);
    match r.below(10) {
        0 => format!("(!{})", sub(r)),
        1 => format!("({} and {})", sub(r), sub(r)),
        2 => format!("({} or {})", sub(r), sub(r)),
        3 => format!("({} if {})", sub(r), sub(r)),
        4 => format!("({} = {})", sub(r), sub(r)),
        // Something in it must be able to change.
        5 if steps => {
            format!("{}({} = South.~open())", ["old", "enters", "leaves"][r.below(3)], formula(r, names, 1, false))
        }
        _ => {
            let mut inner = names.clone();
            inner.count += 1;
            let v = format!("v{}", inner.count);
            let (ty, list) = match r.below(7) {
                0 | 1 => ("Shape", &mut inner.shapes),
                2 => ("Disc", &mut inner.discs),
                3 | 4 => ("Box", &mut inner.boxes),
                5 => ("Color", &mut inner.colors),
                _ => ("Site", &mut inner.sites),
            };
            list.push(v.clone());
            let q = ["for all", "for some", "for some unique"][r.below(3)];
            format!("({q} {ty}({v}): {})", formula(r, &inner, depth - 1, steps))
        }
    }
}

fn atom(r: &mut Rng, n: &Names, steps: bool) -> String {
    let shapes: Vec<String> =
        n.shapes.iter().chain(&n.discs).cloned().chain(n.boxes.iter().map(|b| format!("{b}.~sole"))).collect();
    let colors: Vec<String> = n.colors.iter().cloned().chain(["Color.Red".into(), "Color.Green".into()]).collect();
    let sites: Vec<String> = n.sites.iter().cloned().chain(["North".into(), "South".into()]).collect();
    for _ in 0..8 {
        match r.below(14) {
            0 if !shapes.is_empty() => return format!("{}.~big()", r.pick(&shapes)),
            1 if !shapes.is_empty() => return format!("{}.round()", r.pick(&shapes)),
            2 if !n.discs.is_empty() => return format!("{}.nice()", r.pick(&n.discs)),
            3 | 4 if !shapes.is_empty() && !n.boxes.is_empty() => {
                return format!("{}.~holds({})", r.pick(&n.boxes), r.pick(&shapes))
            }
            5 if !n.boxes.is_empty() => return format!("{}.~painted({})", r.pick(&n.boxes), r.pick(&colors)),
            6 if !n.boxes.is_empty() => return format!("{}.~full()", r.pick(&n.boxes)),
            7 if !shapes.is_empty() => return format!("({} = {})", r.pick(&shapes), r.pick(&shapes)),
            8 => return format!("{}.~near({})", r.pick(&sites), r.pick(&sites)),
            9 if !n.sites.is_empty() => return format!("({} = {})", r.pick(&n.sites), r.pick(&sites)),
            10 if !n.boxes.is_empty() && !shapes.is_empty() => {
                return format!("({}.~content contains {})", r.pick(&n.boxes), r.pick(&shapes))
            }
            11 if !n.boxes.is_empty() => {
                return format!("({}.~content = {}.~large)", r.pick(&n.boxes), r.pick(&n.boxes))
            }
            12 if steps && !shapes.is_empty() => return format!("new({})", r.pick(&shapes)),
            13 if !n.colors.is_empty() => return format!("({} = {})", r.pick(&n.colors), r.pick(&colors)),
            _ => {}
        }
    }
    ["North.~open()", "empty", "South.~open()", "true"][r.below(4)].into()
}

/// The worlds of one solver answer, or `None` for unsat.
type Shown = Option<Vec<WorldValue>>;

fn evaluate(m: &Model, e: &Expr, worlds: &[WorldValue]) -> bool {
    let before = if worlds.len() > 1 { Before::World(&worlds[0]) } else { Before::Nothing };
    Scene::new(Layout::new(m), worlds.last().unwrap(), before).truth(e).unwrap()
}

/// Satisfy a formula in the last of `count` worlds, bounded and unbounded. The latter is `None`
/// when the solver gives up, which is allowed: it only ever makes a claim `Unsupported`.
fn both(m: &Model, e: &Expr, count: u32, n: u32) -> (Shown, Option<Shown>) {
    let givens: HashMap<GivenId, Binding> = m.givens.iter().map(|g| (g.id, Binding::Established)).collect();
    let timeout = Duration::from_secs(2);

    let b = Bounded::new(m, n, &|_| true, &BTreeMap::new());
    let u = Unbounded::new(m);
    let run = |kind: Kind, enc: &dyn Encoding, names: Definitions| {
        let mut s = Session::new(kind, timeout, None).unwrap().with(names);
        for a in enc.background() {
            s.assert(&a.term).unwrap();
        }
        let mut worlds = vec![];
        for i in 0..count {
            let w = enc.world(&format!("w{i}"), worlds.last().copied());
            for a in enc.world_axioms(w) {
                s.assert(&a.term).unwrap();
            }
            worlds.push(w);
        }
        let past = if count > 1 { Past::Step(worlds[0]) } else { Past::None };
        let tr = Translator::new(enc);
        let env = Env::new(*worlds.last().unwrap(), past, &givens);
        s.assert(&tr.formula(e, &env).unwrap()).unwrap();
        // A binding means something only where there is exactly one match.
        for w in &worlds {
            for c in m.claims.iter().filter(|c| matches!(c.scope, ClaimScope::Given(_))) {
                s.assert(&tr.claim(c, &env.alone(*w)).unwrap()).unwrap();
            }
            for g in m.givens.iter() {
                if let Ok(t) = tr.binding_axiom(g.id, &env.alone(*w)) {
                    s.assert(&t).unwrap();
                }
            }
        }
        (s, worlds)
    };

    let (mut s, worlds) = run(Kind::Finite, &b, b.definitions());
    let bounded = match s.check(&|_| false, &[]).unwrap() {
        Answer::Sat => Some(worlds.iter().map(|w| b.extract(&mut s, *w).unwrap()).collect()),
        Answer::Unsat => None,
        Answer::Unknown(why) => panic!("{why}"),
    };
    let (mut s, worlds) = run(Kind::Proofs, &u, Definitions::default());
    let mut elems = vec![];
    for w in &worlds {
        let (e, axioms) = u.confine(*w, n);
        axioms.iter().for_each(|t| s.assert(t).unwrap());
        elems = e;
    }
    let unbounded = match s.check(&|_| false, &[]).unwrap() {
        Answer::Sat => Some(Some(worlds.iter().map(|w| u.extract(&mut s, *w, &elems).unwrap()).collect())),
        Answer::Unsat => Some(None),
        Answer::Unknown(_) => None,
    };
    (bounded, unbounded)
}

fn compare(steps: bool, seed: u64, cases: usize) {
    let mut r = Rng(seed);
    let mut text = WORLD.to_string();
    let formulas: Vec<String> = (0..cases).map(|_| formula(&mut r, &Names::default(), 4, steps)).collect();
    for (i, f) in formulas.iter().enumerate() {
        text.push_str(&format!("\n    requires static ~q{i} := {f} and (North.~open() or true)\n"));
    }
    let m = model(&text);
    let (mut sat, mut unsat, mut undecided) = (0, 0, 0);
    for (i, f) in formulas.iter().enumerate() {
        let c = m.claims.iter().find(|c| c.id == format!("Box.q{i}")).unwrap();
        for formula in
            [c.formula.clone(), Expr { kind: ExprKind::Not(Box::new(c.formula.clone())), ..c.formula.clone() }]
        {
            let (b, u) = both(&m, &formula, if steps { 2 } else { 1 }, 2);
            let Some(u) = u else {
                undecided += 1;
                continue;
            };
            assert_eq!(b.is_some(), u.is_some(), "encodings disagree on {f}\nB: {b:#?}\nU: {u:#?}");
            for (which, worlds) in [("B", &b), ("U", &u)] {
                if let Some(worlds) = worlds {
                    assert!(
                        evaluate(&m, &formula, worlds),
                        "{which} returned a world where this is false: {f}\n{worlds:#?}"
                    );
                }
            }
            if b.is_some() {
                sat += 1
            } else {
                unsat += 1
            }
        }
    }
    println!("{sat} satisfiable, {unsat} not, {undecided} undecided");
    assert!(undecided <= cases / 10, "{undecided} undecided");
    assert!(sat > cases / 2 && unsat > cases / 20, "the formulas are too uniform: {sat} and {unsat}");
}

#[test]
fn one_world() {
    compare(false, 0x5eed_1234_9876_4321, 150);
}

#[test]
fn two_worlds() {
    compare(true, 0x1357_2468_ace0_bdf9, 100);
}
