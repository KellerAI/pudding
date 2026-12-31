//! B: at most a given number of objects per class, everything propositional.
//!
//! A satisfying assignment is a concrete world. `unsat` says only that there is none of this size.

use crate::encode::*;
use crate::layout::{Class, Layout, Openness};
use crate::result::Limitation;
use crate::session::{Definitions, Session, Trouble};
use crate::shield::{sized, too_large};
use crate::translate::Val;
use crate::world::WorldValue;
use pudding_sema::core::*;
use pudding_smt::{Quantifier as Q, Term};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap};

pub struct Bounded<'m> {
    layout: Layout<'m>,
    worlds: Worlds,
    /// Slots per class. A class that is missing has none.
    slots: BTreeMap<Class, u32>,
    names: RefCell<HashMap<Term, Term>>,
    definitions: Definitions,
    scope: u32,
    /// Quantifiers around the body that is being written out, bodies written out inside the
    /// outermost one, and bodies written out in all.
    nesting: Cell<(u32, u64, u64)>,
}

/// Identities in one world. A world and every step cost at least this much each.
const MOST_SLOTS: u64 = 2_000;
/// Copies of the bodies of nested quantifiers, for one formula and for one search.
const MOST_COPIES: u64 = 100_000;
const MOST_COPIES_IN_ALL: u64 = 3_000_000;

/// Larger conditions of a selection get a name.
const NAMED_FROM: u64 = 8;

impl<'m> Bounded<'m> {
    /// `scope` slots per concrete type and up to two per unknown class. Unknown classes that a
    /// seal excludes get slots only when `open` says that the seal is withdrawn. `least` raises the
    /// number of slots of a class, for observed populations.
    pub fn new(m: &'m Model, scope: u32, open: &dyn Fn(usize) -> bool, least: &BTreeMap<Class, u32>) -> Bounded<'m> {
        let layout = Layout::new(m);
        let mut slots = BTreeMap::new();
        for family in layout.families() {
            for class in layout.classes(family) {
                let n = match class {
                    Class::Exact(t) if layout.is_finite(t) => 1,
                    Class::Exact(_) => scope,
                    Class::Unknown(t) => match layout.openness(t) {
                        Openness::Sealed(seals) if !seals.iter().all(|s| open(*s)) => 0,
                        _ => scope.min(2),
                    },
                };
                slots.insert(class, n.max(least.get(&class).copied().unwrap_or(0)));
            }
        }
        let all: u64 = slots.values().map(|n| u64::from(*n)).sum();
        if all > MOST_SLOTS {
            too_large(&format!(
                "with {scope} objects per type one world has room for {all}, and at most {MOST_SLOTS} are possible"
            ));
        }
        Bounded {
            layout,
            worlds: Worlds::default(),
            slots,
            names: RefCell::default(),
            definitions: Definitions::default(),
            scope,
            nesting: Cell::default(),
        }
    }

    /// Have no room for these.
    pub(crate) fn without(&mut self, classes: &[Class]) {
        self.slots.retain(|c, _| !classes.contains(c));
    }

    /// What the names in terms of this encoding stand for. Every session that receives such terms
    /// needs them.
    pub fn definitions(&self) -> Definitions {
        self.definitions.clone()
    }

    /// The same condition, short. Selections are copied into everything that reads them, so
    /// without names nested reads would grow by a factor each.
    pub(crate) fn named(&self, t: Term) -> Term {
        if t.size() < NAMED_FROM {
            return t;
        }
        let mut names = self.names.borrow_mut();
        let next = format!("def:{}", names.len());
        let name = names.entry(t.clone()).or_insert_with(|| {
            self.definitions.borrow_mut().insert(next.clone(), t);
            Term::bool_const(next)
        });
        name.clone()
    }

    fn slots_of(&self, classes: &[Class]) -> Vec<Elem> {
        classes.iter().flat_map(|c| (0..self.slots.get(c).copied().unwrap_or(0)).map(|i| Elem::Object(*c, i))).collect()
    }

    fn elements(&self, domain: &Domain) -> Vec<Elem> {
        match domain {
            Domain::Type(Ty::Named(t)) => match &self.layout.m.ty(*t).kind {
                TypeKind::Enum(names) => (0..names.len()).map(|i| Elem::Variant(*t, i)).collect(),
                TypeKind::Entity(_) => self.slots_of(&self.layout.classes(*t)),
            },
            Domain::Type(other) => panic!("cannot range over {other:?}"),
            Domain::Classes(_, classes) => self.slots_of(classes),
        }
    }

    fn name(&self, e: Elem) -> String {
        match e {
            Elem::Variant(t, i) => match &self.layout.m.ty(t).kind {
                TypeKind::Enum(names) => format!("{}.{}", self.layout.m.ty(t).path, names[i]),
                TypeKind::Entity(_) => unreachable!("an enum value"),
            },
            Elem::Object(Class::Exact(t), i) => format!("{}#{i}", self.layout.m.ty(t).path),
            Elem::Object(Class::Unknown(t), i) => format!("{}?#{i}", self.layout.m.ty(t).path),
        }
    }

    fn live_elem(&self, w: World, e: Elem) -> Term {
        match e {
            Elem::Variant(..) => Term::tru(),
            Elem::Object(c, i) if i >= self.slots.get(&c).copied().unwrap_or(0) => Term::fals(),
            Elem::Object(Class::Exact(t), _) if self.layout.is_finite(t) => Term::tru(),
            Elem::Object(c, _) if self.layout.is_finite(c.ty()) => Term::bool_const(format!("live:{}", self.name(e))),
            _ => Term::bool_const(self.worlds.at(&format!("live:{}", self.name(e)), self.worlds.population(w))),
        }
    }

    /// The world that holds the values of `r` in `w`. `None` for values that all worlds share.
    fn home(&self, r: RelId, mut w: World) -> Option<World> {
        let mutable = self.layout.m.relation(r).mutable;
        loop {
            match self.worlds.change(w) {
                Some((_, change)) if change.rows.contains_key(&r) => return Some(w),
                Some((prior, _)) => w = prior,
                None if mutable => return Some(w),
                None => match self.worlds.prior(w) {
                    Some(prior) => w = prior,
                    None => return None,
                },
            }
        }
    }

    pub(crate) fn sizes(&self) -> &BTreeMap<Class, u32> {
        &self.slots
    }

    /// Every identity of an ordinary or participant type.
    pub(crate) fn all_slots(&self) -> Vec<Elem> {
        self.slots_of(&self.slots.keys().copied().collect::<Vec<_>>())
    }

    /// Every tuple of identities that a relation can take, live or not.
    pub(crate) fn rows(&self, r: RelId) -> Vec<Vec<Elem>> {
        self.tuples(&self.layout.m.relation(r).params)
    }

    /// Every tuple of identities of these types.
    pub(crate) fn tuples(&self, types: &[Ty]) -> Vec<Vec<Elem>> {
        rows(&types.iter().map(|ty| self.elements(&Domain::Type(ty.clone()))).collect::<Vec<_>>())
    }

    /// Some element of a type, or with `optional` possibly none, without regard to liveness, and
    /// the condition for that.
    pub(crate) fn pick(&self, name: &str, ty: &Ty, optional: bool) -> (Obj, Term) {
        let is = |e: &Elem| Term::bool_const(format!("const:{name}={}", self.name(*e)));
        let list: Vec<(Term, Elem)> =
            self.elements(&Domain::Type(ty.clone())).into_iter().map(|e| (is(&e), e)).collect();
        let all: Vec<Term> = list.iter().map(|(c, _)| c.clone()).collect();
        let none = Term::not(Term::or(all.iter().cloned()));
        let one = exactly_one(&all);
        (Obj { rep: Rep::Choice(list), live: Live::Unknown }, if optional { Term::or([none, one]) } else { one })
    }

    /// The value whose condition holds. At most one does; without any it is undefined, or empty.
    pub(crate) fn one_of(&self, parts: &[(Term, Val)], ty: &Ty) -> Val {
        let mut rows: Vec<(Elem, Vec<Term>)> = vec![];
        for (when, v) in parts {
            let own: Vec<(Elem, Term)> = match v {
                Val::Obj(x) => choices(x).iter().map(|(c, e)| (*e, c.clone())).collect(),
                Val::Set(Set::Table(all)) => all.clone(),
                other => unreachable!("not a value of a call: {other:?}"),
            };
            for (e, c) in own {
                let t = Term::and([when.clone(), c]);
                match rows.iter_mut().find(|r| r.0 == e) {
                    Some(r) => r.1.push(t),
                    None => rows.push((e, vec![t])),
                }
            }
        }
        rows.sort_by_key(|r| r.0);
        let rows = rows.into_iter().map(|(e, ts)| (e, self.named(Term::or(ts)))).filter(|(_, t)| !t.is_false());
        match ty {
            Ty::Set(_) => Val::Set(Set::Table(rows.collect())),
            _ => Val::Obj(Obj { rep: Rep::Choice(rows.map(|(e, t)| (t, e)).collect()), live: Live::Unknown }),
        }
    }

    /// Elements that an object may denote.
    pub(crate) fn options(x: &Obj) -> Vec<(Term, Elem)> {
        choices(x).to_vec()
    }

    fn at(&self, e: Elem, w: World) -> Obj {
        let live = match e {
            Elem::Object(c, _) if !self.layout.is_finite(c.ty()) => Live::From(w),
            _ => Live::Always,
        };
        Obj { rep: Rep::Choice(vec![(Term::tru(), e)]), live }
    }

    /// Translate something that may be too large, so that only this is lost if it is.
    pub(crate) fn if_it_fits<T>(&self, translate: impl FnOnce() -> T) -> Result<T, Limitation> {
        let before = self.nesting.get();
        // What was counted halfway through a formula must not count for the next.
        sized(translate).inspect_err(|_| self.nesting.set(before))
    }

    /// Write out one body of a quantifier, set or choice, unless there are too many.
    fn copy(&self, x: Obj, body: Body) -> Res<Term> {
        let (depth, here, all) = self.nesting.get();
        let here = if depth == 0 { 1 } else { here + 1 };
        if here > MOST_COPIES {
            return Err(Blocked::Large(Some(self.scope)));
        }
        if all >= MOST_COPIES_IN_ALL {
            too_large("its formulas have too many quantifiers");
        }
        self.nesting.set((depth + 1, here, all + 1));
        let out = body(x);
        let (_, here, all) = self.nesting.get();
        self.nesting.set((depth, here, all));
        out
    }

    /// Each element of the domain with the condition that it is live and satisfies `body`.
    fn table(&self, domain: &Domain, w: World, body: Body) -> Res<Vec<(Term, Elem)>> {
        let elems = self.elements(domain).into_iter();
        elems.map(|e| Ok((Term::and([self.live_elem(w, e), self.copy(self.at(e, w), body)?]), e))).collect()
    }

    /// Literals that leave at most `n` objects per class in `w`, and none of unknown type unless
    /// `unknown`. For finding small counterexamples.
    pub fn at_most(&self, w: World, n: u32, unknown: bool) -> Vec<Term> {
        let keep = |c: &Class| if matches!(c, Class::Exact(_)) || unknown { n } else { 0 };
        self.slots.keys().flat_map(|c| self.at_most_of(w, *c, keep(c))).collect()
    }

    /// Literals that leave at most `n` objects of one class in `w`.
    pub fn at_most_of(&self, w: World, class: Class, n: u32) -> Vec<Term> {
        let slots = self.slots.get(&class).copied().unwrap_or(0);
        let live = (n..slots).map(|i| self.live_elem(w, Elem::Object(class, i)));
        live.filter(|t| !t.is_true()).map(Term::not).collect()
    }

    /// Liveness of every slot other than `used`.
    pub(crate) fn unused(&self, w: World, used: &[Elem]) -> Vec<Term> {
        let all = self.slots_of(&self.slots.keys().copied().collect::<Vec<_>>());
        all.into_iter().filter(|e| !used.contains(e)).map(|e| self.live_elem(w, e)).collect()
    }

    /// Read a world from the solver's current model.
    pub fn extract(&self, session: &mut Session, w: World) -> Result<WorldValue, Trouble> {
        let mut objects = vec![];
        for e in self.slots_of(&self.slots.keys().copied().collect::<Vec<_>>()) {
            if session.holds(&self.live_elem(w, e))? {
                objects.push((e, self.at(e, w)));
            }
        }
        WorldValue::read(self, session, w, objects)
    }
}

/// Exactly one condition holds. Halving keeps the text at n log n; comparing all pairs would be
/// quadratic, and conditions nest.
pub(crate) fn exactly_one(conditions: &[Term]) -> Term {
    let none = |part: &[Term]| Term::not(Term::or(part.iter().cloned()));
    match conditions {
        [] => Term::fals(),
        [one] => one.clone(),
        _ => {
            let (l, r) = conditions.split_at(conditions.len() / 2);
            Term::or([Term::and([exactly_one(l), none(r)]), Term::and([none(l), exactly_one(r)])])
        }
    }
}

fn choices(x: &Obj) -> &[(Term, Elem)] {
    match &x.rep {
        Rep::Choice(list) => list,
        Rep::Term { .. } => unreachable!("an unbounded object"),
    }
}

impl Encoding for Bounded<'_> {
    fn layout(&self) -> Layout<'_> {
        self.layout
    }
    fn worlds(&self) -> &Worlds {
        &self.worlds
    }
    fn background(&self) -> Vec<Axiom> {
        vec![]
    }

    fn world_axioms(&self, w: World) -> Vec<Axiom> {
        let mut out = vec![];
        if self.worlds.population(w) != w {
            return vec![];
        }
        for (class, slots) in &self.slots {
            for i in 0..*slots {
                let live = self.live_elem(w, Elem::Object(*class, i));
                // Identities are interchangeable, so use them in order.
                if i > 0 {
                    out.push(Term::implies(live.clone(), self.live_elem(w, Elem::Object(*class, i - 1))));
                }
                if let Some(prior) = self.worlds.prior(w) {
                    out.push(Term::implies(self.live_elem(prior, Elem::Object(*class, i)), live));
                }
            }
        }
        // Populations only grow, so what never comes together in one world does not in a history.
        for (a, b) in &self.layout.m.apart {
            let first = |t: &TypeId| Elem::Object(Class::Unknown(*t), 0);
            if [a, b].iter().all(|t| self.slots.get(&Class::Unknown(**t)).is_some_and(|n| *n > 0)) {
                out.push(Term::not(Term::and([a, b].map(|t| self.live_elem(w, first(t))))));
            }
        }
        out.into_iter().filter(|t| !t.is_true()).map(|term| Axiom { selector: None, term }).collect()
    }

    fn each(&self, q: Q, domain: &Domain, w: World, body: Body) -> Res<Term> {
        let mut parts = vec![];
        for e in self.elements(domain) {
            let (live, inner) = (self.live_elem(w, e), self.copy(self.at(e, w), body)?);
            parts.push(match q {
                Q::Forall => Term::implies(live, inner),
                Q::Exists => Term::and([live, inner]),
            });
        }
        Ok(match q {
            Q::Forall => Term::and(parts),
            Q::Exists => Term::or(parts),
        })
    }

    fn unique(&self, domain: &Domain, w: World, body: Body) -> Res<Term> {
        let table = self.table(domain, w, body)?;
        Ok(exactly_one(&table.into_iter().map(|(c, _)| self.named(c)).collect::<Vec<_>>()))
    }

    fn choose(&self, _name: &str, _at: Option<&Obj>, domain: &Domain, w: World, body: Body) -> Res<Obj> {
        let table = self.table(domain, w, body)?;
        let table: Vec<(Term, Elem)> = table.into_iter().map(|(c, e)| (self.named(c), e)).collect();
        let one = self.named(exactly_one(&table.iter().map(|(c, _)| c.clone()).collect::<Vec<_>>()));
        let list = table
            .into_iter()
            .map(|(c, e)| (self.named(Term::and([one.clone(), c])), e))
            .filter(|(c, _)| !c.is_false())
            .collect();
        Ok(Obj { rep: Rep::Choice(list), live: Live::From(w) })
    }

    fn collect(&self, domain: &Domain, w: World, body: Body) -> Res<Set> {
        Ok(Set::Table(self.table(domain, w, body)?.into_iter().map(|(c, e)| (e, self.named(c))).collect()))
    }

    fn live(&self, w: World, x: &Obj) -> Term {
        let known = self.worlds.known_live(x.live, w);
        Term::or(
            choices(x)
                .iter()
                .map(|(c, e)| if known { c.clone() } else { Term::and([c.clone(), self.live_elem(w, *e)]) }),
        )
    }

    fn in_classes(&self, x: &Obj, classes: &[Class]) -> Term {
        let hit = |e: &Elem| matches!(e, Elem::Object(c, _) if classes.contains(c));
        Term::or(choices(x).iter().filter(|(_, e)| hit(e)).map(|(c, _)| c.clone()))
    }

    fn same(&self, a: &Obj, b: &Obj) -> Term {
        let pairs = choices(a)
            .iter()
            .flat_map(|(c, e)| choices(b).iter().filter(move |(_, f)| e == f).map(move |(d, _)| (c, d)));
        Term::or(pairs.map(|(c, d)| Term::and([c.clone(), d.clone()])))
    }

    fn member(&self, set: &Set, x: &Obj) -> Term {
        let Set::Table(rows) = set else { unreachable!("an unbounded set") };
        let hit = |e: &Elem| rows.iter().find(|(f, _)| f == e).map(|(_, t)| t.clone());
        Term::or(choices(x).iter().filter_map(|(c, e)| Some(Term::and([c.clone(), hit(e)?]))))
    }

    fn same_set(&self, a: &Set, b: &Set) -> Term {
        let (Set::Table(a), Set::Table(b)) = (a, b) else { unreachable!("an unbounded set") };
        let of = |rows: &[(Elem, Term)], e: &Elem| {
            rows.iter().find(|(f, _)| f == e).map_or(Term::fals(), |(_, t)| t.clone())
        };
        let all = a.iter().chain(b.iter().filter(|(e, _)| a.iter().all(|(f, _)| f != e)));
        Term::and(all.map(|(e, _)| Term::iff(of(a, e), of(b, e))))
    }

    fn tuple(&self, r: RelId, w: World, args: &[Obj]) -> Term {
        let relation = self.layout.m.relation(r);
        let home = self.home(r, w);
        check_rows(args.iter().map(|a| choices(a).len()));
        let mut rows: Vec<(Term, Vec<String>)> = vec![(Term::tru(), vec![])];
        for a in args {
            let longer = |(c, names): &(Term, Vec<String>)| {
                let (c, names) = (c.clone(), names.clone());
                let all = choices(a).iter().map(move |(d, e)| {
                    (Term::and([c.clone(), d.clone()]), [names.clone(), vec![self.name(*e)]].concat())
                });
                all.collect::<Vec<_>>()
            };
            rows = rows.iter().flat_map(longer).collect();
        }
        Term::or(rows.into_iter().map(|(c, names)| {
            let name = format!("{}({})", relation.path, names.join(","));
            Term::and([c, Term::bool_const(home.map_or_else(|| name.clone(), |w| self.worlds.at(&name, w)))])
        }))
    }

    fn nothing(&self, _ty: &Ty) -> Obj {
        Obj { rep: Rep::Choice(vec![]), live: Live::Unknown }
    }

    fn element(&self, e: Elem) -> Obj {
        let live = match e {
            Elem::Object(c, _) if !(self.layout.is_finite(c.ty()) && matches!(c, Class::Exact(_))) => Live::Unknown,
            _ => Live::Always,
        };
        Obj { rep: Rep::Choice(vec![(Term::tru(), e)]), live }
    }

    fn identify(&self, _elems: &[Elem]) -> Vec<Term> {
        vec![]
    }

    fn constant(&self, name: &str, ty: &Ty, w: World) -> (Obj, Term) {
        let is = |e: &Elem| Term::bool_const(format!("const:{name}={}", self.name(*e)));
        let list: Vec<(Term, Elem)> =
            self.elements(&Domain::Type(ty.clone())).into_iter().map(|e| (is(&e), e)).collect();
        let one = exactly_one(&list.iter().map(|(c, _)| c.clone()).collect::<Vec<_>>());
        let live = Term::and(list.iter().map(|(c, e)| Term::implies(c.clone(), self.live_elem(w, *e))));
        (Obj { rep: Rep::Choice(list), live: Live::From(w) }, Term::and([one, live]))
    }

    fn set_constant(&self, name: &str, elem: &Ty, w: World) -> (Set, Term) {
        let is = |e: &Elem| Term::bool_const(format!("set:{name}({})", self.name(*e)));
        let rows: Vec<(Elem, Term)> =
            self.elements(&Domain::Type(elem.clone())).into_iter().map(|e| (e, is(&e))).collect();
        let live = Term::and(rows.iter().map(|(e, t)| Term::implies(t.clone(), self.live_elem(w, *e))));
        (Set::Table(rows), live)
    }
}
