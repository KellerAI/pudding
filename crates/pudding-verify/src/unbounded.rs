//! U: any number of objects. `unsat` is a proof.
//!
//! Each family is one uninterpreted sort. A function to an enumeration gives the class of every
//! element, which makes classes disjoint and exhaustive without axioms. Finite participants are
//! constants, and quantifiers over them are written out.

use crate::encode::*;
use crate::layout::{Class, Layout, Openness};
use crate::session::{Session, Trouble};
use crate::world::WorldValue;
use pudding_sema::core::*;
use pudding_smt::{EnumSort, FreshNames, FuncDecl, Quantifier as Q, Sort, Substitution, Term, Value, Var};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

pub struct Unbounded<'m> {
    layout: Layout<'m>,
    worlds: Worlds,
    fresh: RefCell<FreshNames>,
    /// Families that new worlds get axioms about; all without it. Fewer axioms never make a proof wrong.
    pub(crate) near: Option<BTreeSet<TypeId>>,
}

impl<'m> Unbounded<'m> {
    pub fn new(m: &'m Model) -> Unbounded<'m> {
        Unbounded { layout: Layout::new(m), worlds: Worlds::default(), fresh: RefCell::default(), near: None }
    }

    fn path(&self, t: TypeId) -> &'m str {
        &self.layout.m.ty(t).path
    }

    fn sort(&self, ty: &Ty) -> Sort {
        let Ty::Named(t) = ty else { panic!("no sort for {ty:?}") };
        match &self.layout.m.ty(*t).kind {
            TypeKind::Entity(_) => Sort::uninterpreted(self.path(self.layout.family(*t))),
            TypeKind::Enum(names) => {
                EnumSort::new(self.path(*t), names.iter().map(|n| format!("{}.{n}", self.path(*t)))).sort()
            }
        }
    }

    fn class_mark(&self, c: Class) -> String {
        match c {
            Class::Exact(t) => format!("is:{}", self.path(t)),
            Class::Unknown(t) => format!("is:{}?", self.path(t)),
        }
    }

    /// `x` belongs to one of `classes`, which are of the family rooted at `family`.
    fn class_is(&self, family: TypeId, x: &Term, classes: &[Class]) -> Term {
        let all = self.layout.classes(family);
        if all.iter().all(|c| classes.contains(c)) {
            return Term::tru();
        }
        let marks = EnumSort::new(format!("class:{}", self.path(family)), all.iter().map(|c| self.class_mark(*c)));
        let class = FuncDecl::new(format!("classOf:{}", self.path(family)), [x.sort().clone()], marks.sort());
        let is = |c: &Class| Term::eq(class.apply([x.clone()]), Term::enum_value(&marks, &self.class_mark(*c)));
        Term::or(classes.iter().filter(|c| all.contains(c)).map(is))
    }

    fn participant(&self, t: TypeId) -> Term {
        Term::constant(format!("participant:{}", self.path(t)), self.sort(&Ty::Named(t)))
    }

    fn known(&self, term: Term, live: Live) -> Obj {
        Obj { rep: Rep::Term { term, defined: Term::tru() }, live }
    }

    /// An arbitrary element of the family of a type, not known to be live or of the type.
    pub(crate) fn pick(&self, name: &str, ty: &Ty) -> Obj {
        self.known(Term::constant(format!("const:{name}"), self.sort(ty)), Live::Unknown)
    }

    /// The same, undefined unless `defined`.
    pub(crate) fn maybe(&self, name: &str, ty: &Ty, defined: Term) -> Obj {
        Obj {
            rep: Rep::Term { term: Term::constant(format!("const:{name}"), self.sort(ty)), defined },
            live: Live::Unknown,
        }
    }

    fn live_term(&self, family: TypeId, w: World, x: &Term) -> Term {
        let name = format!("live:{}", self.path(family));
        if !self.layout.is_finite(family) {
            let w = self.worlds.population(w);
            if let Some((prior, change)) = self.worlds.change(w) {
                let before = self.live_term(family, prior, x);
                let is = |o: &Obj| match &o.rep {
                    Rep::Term { term, defined } if term.sort() == x.sort() => {
                        Term::and([defined.clone(), Term::eq(x.clone(), term.clone())])
                    }
                    _ => Term::fals(),
                };
                return match &change.born {
                    Born::Nobody => unreachable!("skipped by population()"),
                    Born::One(o) => Term::or([before, is(o)]),
                    Born::Some(list) => {
                        let list = list.iter().filter(|(c, _)| self.layout.family(c.ty()) == family);
                        let kinds = Term::or(list.map(|(c, o)| {
                            Term::and([self.class_is(family, x, &[*c]), o.as_ref().map_or(Term::tru(), is)])
                        }));
                        let own = FuncDecl::predicate(self.worlds.at(&name, w), [x.sort().clone()]).apply([x.clone()]);
                        Term::or([before, Term::and([kinds, own])])
                    }
                };
            }
            return FuncDecl::predicate(self.worlds.at(&name, w), [x.sort().clone()]).apply([x.clone()]);
        }
        let all = self.layout.classes(family);
        let (exact, unknown): (Vec<Class>, Vec<Class>) = all.into_iter().partition(|c| matches!(c, Class::Exact(_)));
        let named = exact.iter().map(|c| Term::eq(x.clone(), self.participant(c.ty())));
        let other = Term::and([
            self.class_is(family, x, &unknown),
            FuncDecl::predicate(name, [x.sort().clone()]).apply([x.clone()]),
        ]);
        Term::or(named.chain((!unknown.is_empty()).then_some(other)))
    }

    /// Named elements of a domain, and the classes left for a quantifier.
    fn split(&self, domain: &Domain) -> (Vec<Obj>, Option<(TypeId, Vec<Class>)>) {
        let (t, classes) = match domain {
            Domain::Type(Ty::Named(t)) => match &self.layout.m.ty(*t).kind {
                TypeKind::Enum(names) => {
                    return ((0..names.len()).map(|i| self.element(Elem::Variant(*t, i))).collect(), None)
                }
                TypeKind::Entity(_) => (*t, self.layout.classes(*t)),
            },
            Domain::Type(other) => panic!("cannot range over {other:?}"),
            Domain::Classes(t, classes) => (*t, classes.clone()),
        };
        if !self.layout.is_finite(t) {
            return (vec![], (!classes.is_empty()).then_some((t, classes)));
        }
        let (exact, unknown): (Vec<Class>, Vec<Class>) =
            classes.into_iter().partition(|c| matches!(c, Class::Exact(_)));
        let named = exact.into_iter().map(|c| self.element(Elem::Object(c, 0))).collect();
        (named, (!unknown.is_empty()).then_some((t, unknown)))
    }

    /// The condition on `x` to be in the given part of a family and live.
    fn guard(&self, t: TypeId, classes: &[Class], w: World, x: &Term) -> Term {
        let family = self.layout.family(t);
        Term::and([self.live_term(family, w, x), self.class_is(family, x, classes)])
    }

    /// The value of a mutable relation in a world given by its difference from `prior`.
    fn changed_tuple(&self, r: RelId, w: World, args: &[Obj], prior: World, change: &Change) -> Term {
        let relation = self.layout.m.relation(r);
        let (mut terms, mut defined) = (vec![], vec![]);
        for a in args {
            let Rep::Term { term, defined: d } = &a.rep else { unreachable!("a bounded object") };
            terms.push(term.clone());
            defined.push(d.clone());
        }
        let f = FuncDecl::predicate(
            self.worlds.at(&relation.path, w),
            relation.params.iter().map(|p| self.sort(p)).collect::<Vec<_>>(),
        );
        let own = Term::and(defined.into_iter().chain([f.apply(terms)]));
        let fits = |row: &Vec<Option<Obj>>| {
            Term::and(row.iter().zip(args).filter_map(|(p, a)| Some(self.same(p.as_ref()?, a))))
        };
        let listed = Term::or(change.rows.get(&r).into_iter().flatten().map(fits));
        let before = self.tuple(r, prior, args);
        let initial = match change.born {
            Born::Nobody => before,
            _ => {
                let old = Term::and(args.iter().map(|a| self.live(prior, a)));
                let mine = match relation.scope {
                    RelationScope::Instance => Term::and([Term::not(self.live(prior, &args[0])), own.clone()]),
                    _ => Term::fals(),
                };
                Term::ite(old, before, mine)
            }
        };
        let open = match change.unseen {
            true if self.layout.is_open_slot(r) => Term::tru(),
            true if !args.is_empty() => self.in_classes(&args[0], &self.layout.unrealized(r)),
            _ => Term::fals(),
        };
        Term::ite(Term::or([listed, open]), own, initial)
    }

    fn bound(&self, ty: &Ty) -> Var {
        self.fresh.borrow_mut().var("x", self.sort(ty))
    }

    fn since(&self, t: TypeId, w: World) -> Live {
        if self.layout.is_finite(t) {
            Live::Always
        } else {
            Live::From(w)
        }
    }

    // ---- Finite models ----

    /// Limit every class to `n` objects in `w`: constants that stand for them, and the axiom.
    /// Used to compare encodings and to read a whole world out of a model.
    pub fn confine(&self, w: World, n: u32) -> (Vec<Elem>, Vec<Term>) {
        let (mut elems, mut axioms) = (vec![], vec![]);
        for family in self.layout.families() {
            for class in self.layout.classes(family) {
                if self.layout.is_finite(family) && matches!(class, Class::Exact(_)) {
                    continue;
                }
                let own: Vec<Elem> = (0..n).map(|i| Elem::Object(class, i)).collect();
                let term = self.each(Q::Forall, &Domain::Classes(family, vec![class]), w, &mut |x| {
                    Ok(Term::or(own.iter().map(|e| self.same(&x, &self.element(*e)))))
                });
                axioms.push(term.expect("a plain formula"));
                elems.extend(own);
            }
        }
        (elems, axioms)
    }

    /// Read a world from the solver's current model. `elems` must include every live object, as
    /// after [`Unbounded::confine`]. Constants with equal values are one object. Pass the same
    /// `elems` for every world of a history, so that numbers agree.
    pub fn extract(&self, session: &mut Session, w: World, elems: &[Elem]) -> Result<WorldValue, Trouble> {
        // Number objects by their value whether or not they are live, so that an object has the
        // same number in every world.
        let mut found: BTreeMap<Class, Vec<Value>> = BTreeMap::new();
        let mut objects: Vec<(Elem, Obj)> = vec![];
        for e in elems {
            let Elem::Object(class, _) = *e else { continue };
            let x = self.element(*e);
            let Rep::Term { term, .. } = &x.rep else { unreachable!() };
            let family = self.layout.family(class.ty());
            if !session.holds(&self.class_is(family, term, &[class]))? {
                continue;
            }
            let value = session.value(term)?;
            let seen = found.entry(class).or_default();
            if seen.contains(&value) {
                continue;
            }
            seen.push(value);
            if session.holds(&self.live_term(family, w, term))? {
                objects.push((Elem::Object(class, seen.len() as u32 - 1), self.known(term.clone(), Live::From(w))));
            }
        }
        for t in &self.layout.m.types {
            if self.layout.m.entity(t.id).is_some_and(|e| e.is_finite && !e.is_abstract) {
                let e = Elem::Object(Class::Exact(t.id), 0);
                objects.push((e, self.element(e)));
            }
        }
        WorldValue::read(self, session, w, objects)
    }
}

impl Encoding for Unbounded<'_> {
    fn layout(&self) -> Layout<'_> {
        self.layout
    }
    fn worlds(&self) -> &Worlds {
        &self.worlds
    }

    fn background(&self) -> Vec<Axiom> {
        let finite = self.layout.families().into_iter().filter(|f| self.layout.is_finite(*f));
        let classes = finite.flat_map(|f| self.layout.classes(f)).filter(|c| matches!(c, Class::Exact(_)));
        let elems: Vec<Elem> = classes.map(|c| Elem::Object(c, 0)).collect();
        self.identify(&elems).into_iter().map(|term| Axiom { selector: None, term }).collect()
    }

    fn world_axioms(&self, w: World) -> Vec<Axiom> {
        let mut out = vec![];
        if self.worlds.population(w) != w {
            return out;
        }
        let grown = self.worlds.change(w).is_some();
        let near = |f: &TypeId| self.near.as_ref().is_none_or(|n| n.contains(f));
        for family in self.layout.families().into_iter().filter(near) {
            let v = self.bound(&Ty::Named(family));
            let live = self.live_term(family, w, &v.term());
            if let Some(prior) = self.worlds.prior(w).filter(|_| !grown && !self.layout.is_finite(family)) {
                let before = self.live_term(family, prior, &v.term());
                out.push(Axiom {
                    selector: None,
                    term: Term::forall([v.clone()], Term::implies(before, live.clone())),
                });
            }
            for class in self.layout.classes(family) {
                if let (Class::Unknown(t), Openness::Sealed(seals)) = (class, self.layout.openness(class.ty())) {
                    let is = self.class_is(family, &v.term(), &[Class::Unknown(t)]);
                    let term = Term::forall([v.clone()], Term::not(Term::and([live.clone(), is])));
                    out.extend(
                        seals
                            .iter()
                            .map(|s| Axiom { selector: Some(self.layout.m.seals[*s].id.clone()), term: term.clone() }),
                    );
                }
            }
        }
        out
    }

    fn each(&self, q: Q, domain: &Domain, w: World, body: Body) -> Res<Term> {
        let (named, rest) = self.split(domain);
        let mut parts = named.into_iter().map(&mut *body).collect::<Res<Vec<Term>>>()?;
        if let Some((t, classes)) = rest {
            let v = self.bound(&Ty::Named(t));
            let guard = self.guard(t, &classes, w, &v.term());
            let inner = body(self.known(v.term(), self.since(t, w)))?;
            parts.push(match q {
                Q::Forall => Term::forall([v], Term::implies(guard, inner)),
                Q::Exists => Term::exists([v], Term::and([guard, inner])),
            });
        }
        Ok(match q {
            Q::Forall => Term::and(parts),
            Q::Exists => Term::or(parts),
        })
    }

    fn unique(&self, domain: &Domain, w: World, body: Body) -> Res<Term> {
        self.each(Q::Exists, domain, w, &mut |x| {
            let here = body(x.clone())?;
            let others =
                self.each(Q::Forall, domain, w, &mut |y| Ok(Term::implies(body(y.clone())?, self.same(&x, &y))))?;
            Ok(Term::and([here, others]))
        })
    }

    fn choose(&self, name: &str, at: Option<&Obj>, domain: &Domain, w: World, _body: Body) -> Res<Obj> {
        let ty = match domain {
            Domain::Type(ty) => ty.clone(),
            Domain::Classes(t, _) => Ty::Named(*t),
        };
        let name = self.worlds.at(&format!("the:{name}"), w);
        let (args, defined) = match at.map(|x| &x.rep) {
            None => (vec![], Term::tru()),
            Some(Rep::Term { term, defined }) => (vec![term.clone()], defined.clone()),
            Some(Rep::Choice(_)) => unreachable!("a bounded object"),
        };
        let f = FuncDecl::new(name, args.iter().map(|a| a.sort().clone()).collect::<Vec<_>>(), self.sort(&ty));
        Ok(Obj { rep: Rep::Term { term: f.apply(args), defined }, live: Live::Unknown })
    }

    fn collect(&self, domain: &Domain, w: World, body: Body) -> Res<Set> {
        let (named, rest) = self.split(domain);
        let ty = match domain {
            Domain::Type(ty) => ty.clone(),
            Domain::Classes(t, _) => Ty::Named(*t),
        };
        let v = self.bound(&ty);
        let x = self.known(v.term(), Live::Unknown);
        let mut parts = vec![];
        for e in named {
            let inner = body(e.clone())?;
            parts.push(Term::and([self.same(&x, &e), inner]));
        }
        if let Some((t, classes)) = rest {
            let inner = body(self.known(v.term(), self.since(t, w)))?;
            parts.push(Term::and([self.guard(t, &classes, w, &v.term()), inner]));
        }
        Ok(Set::Lambda(v, Term::or(parts)))
    }

    fn live(&self, w: World, x: &Obj) -> Term {
        let Rep::Term { term, defined } = &x.rep else { unreachable!("a bounded object") };
        let Sort::Uninterpreted(name) = term.sort() else { return defined.clone() };
        if self.worlds.known_live(x.live, w) {
            return defined.clone();
        }
        let family = self.layout.families().into_iter().find(|f| self.path(*f) == &**name).expect("a family");
        Term::and([defined.clone(), self.live_term(family, w, term)])
    }

    fn in_classes(&self, x: &Obj, classes: &[Class]) -> Term {
        let Rep::Term { term, defined } = &x.rep else { unreachable!("a bounded object") };
        let Some(first) = classes.first() else { return Term::fals() };
        Term::and([defined.clone(), self.class_is(self.layout.family(first.ty()), term, classes)])
    }

    fn same(&self, a: &Obj, b: &Obj) -> Term {
        match (&a.rep, &b.rep) {
            // Objects of different families, or an object and an enum value.
            (Rep::Term { term: a, .. }, Rep::Term { term: b, .. }) if a.sort() != b.sort() => Term::fals(),
            (Rep::Term { term: a, defined: c }, Rep::Term { term: b, defined: d }) => {
                Term::and([c.clone(), d.clone(), Term::eq(a.clone(), b.clone())])
            }
            _ => unreachable!("a bounded object"),
        }
    }

    fn member(&self, set: &Set, x: &Obj) -> Term {
        match (set, &x.rep) {
            (Set::Lambda(v, body), Rep::Term { term, defined }) => {
                Term::and([defined.clone(), body.substitute(&Substitution::from([(v.clone(), term.clone())]))])
            }
            _ => unreachable!("a bounded object"),
        }
    }

    fn same_set(&self, a: &Set, b: &Set) -> Term {
        match (a, b) {
            (Set::Lambda(v, p), Set::Lambda(u, q)) => {
                let q = q.substitute(&Substitution::from([(u.clone(), v.term())]));
                Term::forall([v.clone()], Term::iff(p.clone(), q))
            }
            _ => unreachable!("a bounded set"),
        }
    }

    fn tuple(&self, r: RelId, w: World, args: &[Obj]) -> Term {
        let relation = self.layout.m.relation(r);
        if let Some((prior, change)) = self.worlds.change(w).filter(|_| relation.mutable) {
            return self.changed_tuple(r, w, args, prior, &change);
        }
        let name = if relation.mutable { self.worlds.at(&relation.path, w) } else { relation.path.clone() };
        let f = FuncDecl::predicate(name, relation.params.iter().map(|p| self.sort(p)).collect::<Vec<_>>());
        let (mut terms, mut parts) = (vec![], vec![]);
        for a in args {
            let Rep::Term { term, defined } = &a.rep else { unreachable!("a bounded object") };
            terms.push(term.clone());
            parts.push(defined.clone());
        }
        parts.push(f.apply(terms));
        Term::and(parts)
    }

    fn nothing(&self, ty: &Ty) -> Obj {
        let term = Term::constant(format!("nothing:{}", self.sort(ty).name()), self.sort(ty));
        Obj { rep: Rep::Term { term, defined: Term::fals() }, live: Live::Unknown }
    }

    fn element(&self, e: Elem) -> Obj {
        match e {
            Elem::Variant(t, i) => {
                let Sort::Enum(s) = self.sort(&Ty::Named(t)) else { unreachable!() };
                self.known(Term::enum_value(&s, &s.constructors()[i]), Live::Always)
            }
            Elem::Object(Class::Exact(t), _) if self.layout.is_finite(t) => {
                self.known(self.participant(t), Live::Always)
            }
            Elem::Object(class, i) => {
                let name = format!("{}#{i}", self.class_mark(class));
                self.known(Term::constant(name, self.sort(&Ty::Named(class.ty()))), Live::Unknown)
            }
        }
    }

    fn identify(&self, elems: &[Elem]) -> Vec<Term> {
        let mut by_family: BTreeMap<TypeId, Vec<Term>> = BTreeMap::new();
        let mut out = vec![];
        for e in elems {
            let (Elem::Object(class, _), Rep::Term { term, .. }) = (*e, self.element(*e).rep) else { continue };
            let family = self.layout.family(class.ty());
            out.push(self.class_is(family, &term, &[class]));
            by_family.entry(family).or_default().push(term);
        }
        out.extend(by_family.into_values().filter(|l| l.len() > 1).map(Term::distinct));
        out
    }

    fn constant(&self, name: &str, ty: &Ty, w: World) -> (Obj, Term) {
        let term = Term::constant(format!("const:{name}"), self.sort(ty));
        let Ty::Named(t) = ty else { unreachable!("sort() has checked it") };
        if self.layout.m.entity(*t).is_none() {
            return (self.known(term, Live::Always), Term::tru());
        }
        let guard = self.guard(*t, &self.layout.classes(*t), w, &term);
        (self.known(term, self.since(*t, w)), guard)
    }

    fn set_constant(&self, name: &str, elem: &Ty, w: World) -> (Set, Term) {
        let v = self.bound(elem);
        let holds = FuncDecl::predicate(format!("set:{name}"), [v.sort.clone()]).apply([v.term()]);
        let Ty::Named(t) = elem else { unreachable!("sort() has checked it") };
        let guard = match self.layout.m.entity(*t) {
            None => Term::tru(),
            Some(_) => self.guard(*t, &self.layout.classes(*t), w, &v.term()),
        };
        let typed = Term::forall([v.clone()], Term::implies(holds.clone(), guard));
        (Set::Lambda(v, holds), typed)
    }
}
