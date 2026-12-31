//! Concrete worlds: read from a solver model, shown to people, and evaluated directly.
//!
//! [`eval`] interprets Core on concrete worlds without any solver. A counterexample is reported
//! only if this independent reading agrees that it satisfies the constraints and breaks the goal.

use crate::behavior::Film;
use crate::bounded::Bounded;
use crate::encode::{Blocked, Elem, Encoding, Obj, Res, World};
use crate::layout::{Class, Layout};
use crate::replay::Sent;
use crate::session::{Session, Trouble};
use crate::translate::{construct, entity_type, participants};
use pudding_sema::core::*;
use pudding_smt::Term;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// One world. Holds every live object and participant.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct WorldValue {
    pub objects: Vec<Object>,
    /// Stored relations on live tuples. `None`: nothing constrains it, so either value will do;
    /// evaluation takes it as false.
    pub facts: BTreeMap<(RelId, Vec<Elem>), Option<bool>>,
    /// Facts that evaluation must not depend on, whatever `facts` says.
    pub(crate) hidden: Hidden,
}

/// What no history chooses, left open: what is true all the same is true whatever it is.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Hidden {
    /// Facts that never change.
    pub rows: BTreeSet<(RelId, Vec<Elem>)>,
    /// Finite types that may have undeclared participants directly below them.
    pub families: BTreeSet<TypeId>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Object {
    pub elem: Elem,
    /// Unique within the world, such as `job1`, or as observed.
    pub name: String,
    /// Path of the type, or a description for an undeclared descendant.
    pub entity: String,
    /// Finite participants exist in every world and are not worth listing.
    pub finite: bool,
}

impl WorldValue {
    /// Read the stored relations on `objects` from the session's model.
    pub(crate) fn read(
        enc: &dyn Encoding,
        session: &mut Session,
        w: World,
        objects: Vec<(Elem, Obj)>,
    ) -> Result<WorldValue, Trouble> {
        let layout = enc.layout();
        let m = layout.m;
        let (mut keys, mut terms) = (vec![], vec![]);
        for r in &m.relations {
            if matches!(r.definition, Definition::Derived(_)) {
                continue;
            }
            let columns = r.params.iter().map(|ty| match entity_type(m, ty) {
                Some(t) => {
                    let classes = layout.classes(t);
                    objects
                        .iter()
                        .filter(|(e, _)| matches!(e, Elem::Object(c, _) if classes.contains(c)))
                        .cloned()
                        .collect()
                }
                None => variants(m, ty).into_iter().map(|e| (e, enc.element(e))).collect(),
            });
            let columns: Vec<Vec<(Elem, Obj)>> = columns.collect();
            crate::encode::check_rows(columns.iter().map(Vec::len));
            let mut rows: Vec<(Vec<Elem>, Vec<Obj>)> = vec![(vec![], vec![])];
            for options in &columns {
                let longer = |(elems, objs): &(Vec<Elem>, Vec<Obj>)| {
                    options
                        .iter()
                        .map(|(e, o)| ([elems.clone(), vec![*e]].concat(), [objs.clone(), vec![o.clone()]].concat()))
                        .collect::<Vec<_>>()
                };
                rows = rows.iter().flat_map(longer).collect();
            }
            for (elems, objs) in rows {
                keys.push((r.id, elems));
                terms.push(enc.tuple(r.id, w, &objs));
            }
        }
        let values = session.truth(&terms)?;
        let elems: Vec<Elem> = objects.into_iter().map(|(e, _)| e).collect();
        Ok(WorldValue {
            objects: name_objects(layout, &elems, &BTreeMap::new()),
            facts: keys.into_iter().zip(values).collect(),
            hidden: Hidden::default(),
        })
    }

    /// Use the names of observed objects.
    pub fn rename(&mut self, layout: Layout, names: &BTreeMap<Elem, String>) {
        let elems: Vec<Elem> = self.objects.iter().map(|o| o.elem).collect();
        self.objects = name_objects(layout, &elems, names);
    }

    /// Whether this is a tuple of its own. The slot of an object whose type realizes it has none.
    pub fn is_stored(m: &Model, r: RelId, args: &[Elem]) -> bool {
        match args.first() {
            Some(Elem::Object(class, _)) => m.realization(r, class.ty()) == r,
            _ => true,
        }
    }

    pub fn show(&self, m: &Model, e: Elem) -> String {
        match e {
            Elem::Variant(t, i) => match &m.ty(t).kind {
                TypeKind::Enum(names) => format!("{}.{}", m.ty(t).path, names[i]),
                TypeKind::Entity(_) => unreachable!("an enum value"),
            },
            _ => self.objects.iter().find(|o| o.elem == e).map_or_else(|| "?".into(), |o| o.name.clone()),
        }
    }

    fn holds(&self, r: RelId, args: &[Elem]) -> Res<bool> {
        let row = (r, args.to_vec());
        if self.hidden.rows.contains(&row) {
            return Err(Blocked::Open(r));
        }
        Ok(self.facts.get(&row).copied().flatten() == Some(true))
    }

    /// The same world with every open value taken as false, as evaluation does.
    pub(crate) fn completed(mut self, layout: Layout) -> WorldValue {
        for v in self.facts.values_mut() {
            *v = Some(*v == Some(true));
        }
        self.fill(layout);
        self
    }

    /// Give every tuple of live arguments a value.
    fn fill(&mut self, layout: Layout) {
        for r in layout.m.relations.iter().filter(|r| !matches!(r.definition, Definition::Derived(_))) {
            for row in crate::encode::rows(&r.params.iter().map(|ty| self.range(layout, ty)).collect::<Vec<_>>()) {
                self.facts.entry((r.id, row)).or_insert(Some(false));
            }
        }
    }

    /// Add a live object, of which nothing holds.
    pub(crate) fn admit(&mut self, layout: Layout, x: Elem, names: &BTreeMap<Elem, String>) {
        let mut elems: Vec<Elem> = self.objects.iter().map(|o| o.elem).collect();
        elems.push(x);
        elems.sort();
        self.objects = name_objects(layout, &elems, names);
        self.fill(layout);
    }

    /// `w` is this world, with open values taken as false.
    pub(crate) fn literals(&self, enc: &Bounded, w: World) -> Term {
        let live = enc.all_slots().into_iter().map(|e| {
            let t = enc.live(w, &enc.element(e));
            if self.is_live(e) {
                t
            } else {
                Term::not(t)
            }
        });
        let facts = self.facts.iter().map(|((r, args), v)| {
            let t = enc.tuple(*r, w, &args.iter().map(|e| enc.element(*e)).collect::<Vec<_>>());
            if *v == Some(true) {
                t
            } else {
                Term::not(t)
            }
        });
        Term::and(live.chain(facts).collect::<Vec<_>>())
    }

    pub(crate) fn is_live(&self, e: Elem) -> bool {
        matches!(e, Elem::Variant(..)) || self.objects.iter().any(|o| o.elem == e)
    }

    /// Values of a type in this world.
    fn range(&self, layout: Layout, ty: &Ty) -> Vec<Elem> {
        match entity_type(layout.m, ty) {
            Some(t) => self.within(&layout.classes(t)),
            None => variants(layout.m, ty),
        }
    }

    /// There may be more values of the type than `range` says.
    fn others(&self, layout: Layout, ty: &Ty) -> Option<Blocked> {
        if self.hidden.families.is_empty() {
            return None;
        }
        let classes = layout.classes(entity_type(layout.m, ty)?);
        classes
            .iter()
            .find(|c| matches!(c, Class::Unknown(t) if self.hidden.families.contains(t)))
            .map(|c| Blocked::Others(c.ty()))
    }

    fn within(&self, classes: &[Class]) -> Vec<Elem> {
        let own = |e: &Elem| matches!(e, Elem::Object(c, _) if classes.contains(c));
        self.objects.iter().map(|o| o.elem).filter(own).collect()
    }
}

fn variants(m: &Model, ty: &Ty) -> Vec<Elem> {
    match ty {
        Ty::Named(t) => match &m.ty(*t).kind {
            TypeKind::Enum(names) => (0..names.len()).map(|i| Elem::Variant(*t, i)).collect(),
            TypeKind::Entity(_) => vec![],
        },
        _ => vec![],
    }
}

fn name_objects(layout: Layout, elems: &[Elem], given: &BTreeMap<Elem, String>) -> Vec<Object> {
    let mut used: BTreeSet<String> = given.values().cloned().collect();
    let mut out = vec![];
    for elem in elems {
        let Elem::Object(class, i) = *elem else { continue };
        let finite = layout.is_finite(class.ty());
        let name = if let Some(name) = given.get(elem) {
            name.clone()
        } else if finite && matches!(class, Class::Exact(_)) {
            layout.m.ty(class.ty()).path.clone()
        } else {
            // Two types can share a simple name; keep counting until the name is free.
            let base = layout.short_name(class);
            let name = (i + 1..).map(|n| format!("{base}{n}")).find(|n| !used.contains(n)).expect("unbounded");
            used.insert(name.clone());
            name
        };
        out.push(Object { elem: *elem, name, entity: layout.class_name(class), finite });
    }
    out
}

// ---- Evaluation ----

/// Whether any of the values is `wanted`, for an operator that this decides. Everything is evaluated,
/// so that what cannot be evaluated never goes unnoticed. What is undefined matters only if nothing
/// else decides.
pub(crate) fn settle(values: impl IntoIterator<Item = Res<bool>>, wanted: bool) -> Res<bool> {
    let (mut found, mut undefined) = (false, None);
    for v in values {
        match v {
            Ok(b) => found |= b == wanted,
            // There is no `old` at a start, for example, but `!first` settles the matter.
            Err(why) if why.is_undefined() || matches!(why, Blocked::Construct { .. }) => {
                undefined = undefined.or(Some(why))
            }
            Err(why) => return Err(why),
        }
    }
    match undefined {
        Some(why) if !found => Err(why),
        _ => Ok(found),
    }
}

/// A value; an undefined object makes every reading of it false.
#[derive(Clone, Debug, PartialEq)]
pub enum V {
    Bool(bool),
    Elem(Option<Elem>),
    Set(BTreeSet<Elem>),
}

/// What came before a concrete world.
#[derive(Clone, Copy)]
pub enum Before<'a> {
    /// It is the start.
    Start,
    World(&'a WorldValue),
    /// Not a boundary of a history.
    Nothing,
}

#[derive(Clone)]
pub struct Scene<'a> {
    pub layout: Layout<'a>,
    pub now: &'a WorldValue,
    pub before: Before<'a>,
    pub vars: HashMap<VarId, V>,
    /// What had been delivered by the invocation that returns there, if one does.
    pub sent: Option<&'a [Sent]>,
    /// The history around it, if formulas about histories are to have a value.
    pub film: Option<Box<Film<'a>>>,
}

impl<'a> Scene<'a> {
    pub fn new(layout: Layout<'a>, now: &'a WorldValue, before: Before<'a>) -> Scene<'a> {
        Scene { layout, now, before, vars: HashMap::new(), sent: None, film: None }
    }

    fn with(&self, v: VarId, e: Elem) -> Scene<'a> {
        let mut s = self.clone();
        s.vars.insert(v, V::Elem(Some(e)));
        s
    }

    fn alone(&self, now: &'a WorldValue) -> Scene<'a> {
        Scene { now, before: Before::Nothing, sent: None, ..self.clone() }
    }

    pub fn truth(&self, e: &Expr) -> Res<bool> {
        match self.eval(e)? {
            V::Bool(b) => Ok(b),
            other => Err(Blocked::Internal(format!("not a formula: {other:?}"))),
        }
    }

    pub(crate) fn elem(&self, e: &Expr) -> Res<Option<Elem>> {
        match self.eval(e)? {
            V::Elem(x) => Ok(x),
            other => Err(Blocked::Internal(format!("not an object: {other:?}"))),
        }
    }

    pub fn eval(&self, e: &Expr) -> Res<V> {
        let m = self.layout.m;
        let blocked = || Err(Blocked::Construct { word: construct(e), span: e.span });
        Ok(V::Bool(match &e.kind {
            ExprKind::Bool(b) => *b,
            ExprKind::Variant(t, i) => return Ok(V::Elem(Some(Elem::Variant(*t, *i)))),
            ExprKind::Participant(t) => return Ok(V::Elem(Some(Elem::Object(Class::Exact(*t), 0)))),
            ExprKind::Var(v) => {
                return self
                    .vars
                    .get(v)
                    .cloned()
                    .ok_or_else(|| Blocked::Internal(format!("`{}` is not bound", m.var(*v).name)));
            }
            ExprKind::Read(r, args) => {
                let mut elems = vec![];
                for a in args {
                    match self.elem(a)? {
                        Some(x) if self.now.is_live(x) => elems.push(x),
                        _ => return Ok(V::Bool(false)),
                    }
                }
                self.read(*r, &elems)?
            }
            ExprKind::Given(g, receiver) => {
                let at = receiver.as_ref().map(|r| self.elem(r)).transpose()?;
                if at.is_some_and(|x| !x.is_some_and(|x| self.now.is_live(x))) {
                    return Ok(V::Elem(None));
                }
                return self.given(*g, at.flatten()).map(V::Elem);
            }
            ExprKind::First => match self.before {
                Before::Start => true,
                Before::World(_) => false,
                Before::Nothing => return blocked(),
            },
            ExprKind::Empty => self.now.objects.iter().all(|o| o.finite),
            ExprKind::Exists(t) => {
                let ty = Ty::Named(*t);
                let some = !self.now.range(self.layout, &ty).is_empty();
                match self.now.others(self.layout, &ty) {
                    Some(why) if !some => return Err(why),
                    _ => some,
                }
            }
            ExprKind::Not(a) => !self.truth(a)?,
            ExprKind::And(items) => !settle(items.iter().map(|e| self.truth(e)), false)?,
            ExprKind::Or(items) => settle(items.iter().map(|e| self.truth(e)), true)?,
            ExprKind::Implies(a, b) => settle([self.truth(a).map(|b| !b), self.truth(b)], true)?,
            ExprKind::Eq(a, b) => match (self.eval(a)?, self.eval(b)?) {
                (V::Elem(a), V::Elem(b)) => a.is_some() && a == b,
                (a, b) => a == b,
            },
            ExprKind::Contains(set, x) => match (self.eval(set)?, self.elem(x)?) {
                (V::Set(s), x) => x.is_some_and(|x| s.contains(&x)),
                (other, _) => return Err(Blocked::Internal(format!("not a set: {other:?}"))),
            },
            ExprKind::Collect { element, filter } => {
                return Ok(V::Set(self.matches(*element, filter)?.into_iter().collect()));
            }
            ExprKind::Quantified(q, v, body) => {
                let each = self.now.range(self.layout, &m.var(*v).ty).into_iter().map(|x| self.with(*v, x).truth(body));
                let each = each.chain(self.now.others(self.layout, &m.var(*v).ty).map(Err));
                match q {
                    Quantifier::All => !settle(each, false)?,
                    Quantifier::Some => settle(each, true)?,
                    Quantifier::Unique => self.matches(*v, body)?.len() == 1,
                }
            }
            ExprKind::Old(a) => match self.before {
                Before::World(w) => return self.alone(w).eval(a),
                _ => return blocked(),
            },
            ExprKind::New(a) => {
                let x = self.elem(a)?;
                match self.before {
                    Before::Start => false,
                    Before::World(w) => x.is_some_and(|x| self.now.is_live(x) && !w.is_live(x)),
                    Before::Nothing => return blocked(),
                }
            }
            ExprKind::Enters(a) | ExprKind::Leaves(a) => match self.before {
                Before::Start => false,
                Before::World(w) => {
                    let there = |v: &VarId| match self.vars.get(v) {
                        Some(V::Elem(x)) => x.is_some_and(|x| w.is_live(x) && self.now.is_live(x)),
                        _ => true,
                    };
                    if !participants(a).iter().all(there) {
                        return Ok(V::Bool(false));
                    }
                    let (was, is) = (self.alone(w).truth(a)?, self.truth(a)?);
                    was != is && is == matches!(e.kind, ExprKind::Enters(_))
                }
                Before::Nothing => return blocked(),
            },
            ExprKind::Generated { .. } if matches!(self.before, Before::Start) => false,
            ExprKind::Generated { effect, args, local } if self.sent.is_some() => {
                let row = args.iter().map(|a| self.elem(a)).collect::<Res<Vec<_>>>()?;
                let local = local.as_ref().map(|l| self.elem(l)).transpose()?;
                self.sent.into_iter().flatten().any(|s| {
                    s.effect == *effect
                        && s.args.iter().zip(&row).all(|(a, b)| Some(*a) == *b)
                        && local.is_none_or(|r| r.is_some_and(|r| s.beneath.contains(&r)))
                })
            }
            _ => match &self.film {
                Some(f) => f.truth(self, e)?,
                None => return blocked(),
            },
        }))
    }

    /// Live values of a variable's type, and whether there may be others.
    pub(crate) fn values(&self, v: VarId) -> (Vec<Elem>, bool) {
        let ty = &self.layout.m.var(v).ty;
        (self.now.range(self.layout, ty), self.now.others(self.layout, ty).is_some())
    }

    /// Values of `v` for which `body` holds.
    pub(crate) fn matching(&self, v: VarId, body: &Expr) -> Res<Vec<Elem>> {
        self.matches(v, body)
    }

    fn matches(&self, v: VarId, body: &Expr) -> Res<Vec<Elem>> {
        let mut out = vec![];
        for x in self.now.range(self.layout, &self.layout.m.var(v).ty) {
            if self.with(v, x).truth(body)? {
                out.push(x);
            }
        }
        match self.now.others(self.layout, &self.layout.m.var(v).ty) {
            Some(why) => Err(why),
            None => Ok(out),
        }
    }

    /// Does a definition with these covers speak for the receiver?
    pub(crate) fn covers(&self, receiver: VarId, covers: &Covers, x: Elem) -> bool {
        let Elem::Object(class, _) = x else { return false };
        let t = entity_type(self.layout.m, &self.layout.m.var(receiver).ty).expect("a receiver");
        self.layout.covered(t, covers).contains(&class)
    }

    /// The case of a definition that speaks for these arguments, and the scene in which to read it.
    pub(crate) fn inside<'c>(&self, cases: &'c [Case], args: &[Elem]) -> Option<(&'c Case, Scene<'a>)> {
        let general = |c: &Case| c.covers.concrete.is_empty() && !c.covers.unknown;
        let case = cases.iter().find(|c| match c.params.first() {
            Some(v) if cases.iter().any(|c| !general(c)) => self.covers(*v, &c.covers, args[0]),
            _ => true,
        })?;
        let mut inner = self.clone();
        inner.vars.extend(case.params.iter().copied().zip(args.iter().map(|x| V::Elem(Some(*x)))));
        Some((case, inner))
    }

    /// What stands for an abstract relation on these arguments.
    pub(crate) fn realized(&self, r: RelId, args: &[Elem]) -> RelId {
        let m = self.layout.m;
        let relation = m.relation(r);
        let typed = matches!(relation.scope, RelationScope::Instance | RelationScope::Participant);
        match (&relation.definition, args.first()) {
            (Definition::Abstract, Some(Elem::Object(c, _))) if typed => m.realization(r, c.ty()),
            _ => r,
        }
    }

    /// The value of a relation on live arguments.
    fn read(&self, r: RelId, args: &[Elem]) -> Res<bool> {
        let m = self.layout.m;
        let relation = m.relation(r);
        match &relation.definition {
            Definition::Primitive(_) => self.now.holds(r, args),
            Definition::Derived(cases) => {
                let Some((case, inner)) = self.inside(cases, args) else { return self.now.holds(r, args) };
                inner.truth(&case.body)
            }
            Definition::Abstract => {
                let by = self.realized(r, args);
                if by == r {
                    return self.now.holds(r, args);
                }
                let typed = m.relation(by).params.iter().zip(args).skip(1).all(|(p, x)| match (entity_type(m, p), x) {
                    (Some(t), Elem::Object(c, _)) => m.is_subtype(c.ty(), t),
                    _ => true,
                });
                Ok(typed && self.read(by, args)?)
            }
        }
    }

    fn given(&self, g: GivenId, at: Option<Elem>) -> Res<Option<Elem>> {
        for c in &self.layout.m.given(g).cases {
            let mut inner = self.clone();
            if let (Some(v), Some(x)) = (c.receiver, at) {
                if !self.covers(v, &c.covers, x) {
                    continue;
                }
                inner.vars.insert(v, V::Elem(Some(x)));
            }
            // Whatever is read from a binding without a unique match is undefined, not false.
            return match inner.matches(c.element, &c.filter)?[..] {
                [x] => Ok(Some(x)),
                _ => Err(Blocked::NoMatch(g)),
            };
        }
        Ok(None)
    }

    /// Values for the claim's binders and leading universal quantifiers for which it fails.
    /// `None` if it holds.
    pub fn violation(&self, c: &Claim) -> Res<Option<Vec<(VarId, Elem)>>> {
        self.binders(c, &c.binders)
    }

    fn binders(&self, c: &Claim, left: &[VarId]) -> Res<Option<Vec<(VarId, Elem)>>> {
        let Some((v, rest)) = left.split_first() else { return self.breaks(&c.formula) };
        let range = match self.layout.receiver(*v) {
            Some(t) if c.binders.first() == Some(v) => self.now.within(&self.layout.covered(t, &c.covers)),
            _ => self.now.range(self.layout, &self.layout.m.var(*v).ty),
        };
        self.first(*v, range, &|s| s.binders(c, rest))
    }

    fn breaks(&self, e: &Expr) -> Res<Option<Vec<(VarId, Elem)>>> {
        match &e.kind {
            ExprKind::Quantified(Quantifier::All, v, body) => {
                let range = self.now.range(self.layout, &self.layout.m.var(*v).ty);
                self.first(*v, range, &|s| s.breaks(body))
            }
            ExprKind::Implies(guard, rest) => Ok(if self.truth(guard)? { self.breaks(rest)? } else { None }),
            // Name the payload of the attempt that breaks it.
            ExprKind::ForEvent { quantifier: Quantifier::All, event, effect, payload, body } if self.film.is_some() => {
                for s in self.film.iter().flat_map(|f| f.attempts(self, *event, *effect, payload)) {
                    if let Some(rest) = s.breaks(body)? {
                        let own = payload.iter().filter_map(|v| {
                            if let Some(V::Elem(Some(x))) = s.vars.get(v) {
                                Some((*v, *x))
                            } else {
                                None
                            }
                        });
                        return Ok(Some(own.chain(rest).collect()));
                    }
                }
                Ok(None)
            }
            _ => Ok((!self.truth(e)?).then(Vec::new)),
        }
    }

    /// Live arguments for which a relation holds, by parameter name.
    pub fn some_tuple(&self, r: RelId) -> Res<Option<Vec<(String, Elem)>>> {
        let m = self.layout.m;
        let relation = m.relation(r);
        let named = match &relation.definition {
            Definition::Derived(cases) => {
                cases.first().map(|c| c.params.iter().map(|v| m.var(*v).name.clone()).collect())
            }
            _ => None,
        };
        let own = matches!(relation.scope, RelationScope::Instance);
        let names: Vec<String> = named.unwrap_or_else(|| {
            (0..relation.params.len())
                .map(|i| if own && i == 0 { "self".into() } else { format!("argument {}", i + 1) })
                .collect()
        });
        for row in
            crate::encode::rows(&relation.params.iter().map(|ty| self.now.range(self.layout, ty)).collect::<Vec<_>>())
        {
            if self.read(r, &row)? {
                return Ok(Some(names.into_iter().zip(row).collect()));
            }
        }
        Ok(None)
    }

    /// Values of the claim's binders for which its formula holds, by name.
    pub fn some_binders(&self, c: &Claim) -> Res<Option<Vec<(String, Elem)>>> {
        let negated = Claim {
            formula: Expr { kind: ExprKind::Not(Box::new(c.formula.clone())), ..c.formula.clone() },
            ..c.clone()
        };
        let named = |values: Vec<(VarId, Elem)>| {
            values.into_iter().map(|(v, x)| (self.layout.m.var(v).name.clone(), x)).collect()
        };
        Ok(self.violation(&negated)?.map(named))
    }

    #[allow(clippy::type_complexity)]
    fn first(
        &self,
        v: VarId,
        range: Vec<Elem>,
        inner: &dyn Fn(&Scene<'a>) -> Res<Option<Vec<(VarId, Elem)>>>,
    ) -> Res<Option<Vec<(VarId, Elem)>>> {
        let mut undefined = self.now.others(self.layout, &self.layout.m.var(v).ty);
        for x in range {
            match inner(&self.with(v, x)) {
                Ok(None) => {}
                Ok(Some(mut rest)) => {
                    rest.insert(0, (v, x));
                    return Ok(Some(rest));
                }
                Err(why) if why.is_undefined() => undefined = undefined.or(Some(why)),
                Err(why) => return Err(why),
            }
        }
        undefined.map_or(Ok(None), Err)
    }
}
