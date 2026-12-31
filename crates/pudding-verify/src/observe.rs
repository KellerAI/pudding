//! Observation files (decision Q9): what was seen, and how completely.

use crate::encode::*;
use crate::layout::{Class, Layout, Openness};
use crate::translate::entity_type;
use pudding_sema::core::*;
use pudding_smt::{Quantifier as Q, Term};
use pudding_util::Json;
use std::collections::{BTreeMap, BTreeSet};

/// A checked observation file. Observed objects are the first slots of their class.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Observations {
    /// Instances by concrete type, for every type the file mentions.
    pub populations: BTreeMap<TypeId, Population>,
    pub relations: BTreeMap<RelId, Rows>,
    pub observed_at: Option<String>,
    pub provenance: Option<String>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Population {
    pub instances: Vec<String>,
    pub complete: bool,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Rows {
    /// Observed tuples with their value.
    pub rows: BTreeMap<Vec<Elem>, bool>,
    /// Every tuple that is not listed as true is false, also for objects not observed.
    pub complete: bool,
}

impl Observations {
    /// Read and check a file. The error is a message without the file name.
    pub fn parse(m: &Model, text: &str) -> Result<Observations, String> {
        let json = Json::parse(text).map_err(|e| e.to_string())?;
        let members = object(&json, "the file")?;
        let mut out = Observations::default();
        only(members, "the file", &["entities", "relations", "observed_at", "provenance"])?;
        for (key, slot) in [("observed_at", &mut out.observed_at), ("provenance", &mut out.provenance)] {
            *slot = match json.get(key) {
                None => None,
                Some(v) => Some(v.as_str().map_or_else(|| v.to_compact(), String::from)),
            };
        }
        for (name, value) in json.get("entities").map_or(Ok(&[][..]), |j| object(j, "`entities`"))? {
            let t = population_type(m, name)?;
            let at = format!("entity `{name}`");
            let fields = object(value, &at)?;
            only(fields, &at, &["instances", "coverage"])?;
            let mut p = Population { complete: coverage(value, &at)?, ..Population::default() };
            for i in list(value, "instances", &at)? {
                let i = i
                    .as_str()
                    .filter(|i| !i.is_empty())
                    .ok_or_else(|| format!("{at}: instances are named by nonempty strings"))?;
                if p.instances.iter().any(|j| j == i) {
                    return Err(format!("{at}: `{i}` is listed twice"));
                }
                p.instances.push(i.into());
            }
            if out.populations.insert(t, p).is_some() {
                return Err(format!("{at} appears twice"));
            }
        }
        for (name, value) in json.get("relations").map_or(Ok(&[][..]), |j| object(j, "`relations`"))? {
            let r = relation(m, name)?;
            let at = format!("relation `{name}`");
            let fields = object(value, &at)?;
            only(fields, &at, &["true", "false", "coverage"])?;
            let mut rows = Rows { complete: coverage(value, &at)?, ..Rows::default() };
            for (key, truth) in [("true", true), ("false", false)] {
                for row in list(value, key, &at)? {
                    let tuple = out.tuple(m, r, row).map_err(|e| format!("{at}, row {}: {e}", row.to_compact()))?;
                    if rows.rows.insert(tuple, truth).is_some_and(|old| old != truth) {
                        return Err(format!("{at}: row {} is listed as both true and false", row.to_compact()));
                    }
                }
            }
            if out.relations.insert(r, rows).is_some() {
                return Err(format!("{at} appears twice"));
            }
        }
        Ok(out)
    }

    fn tuple(&self, m: &Model, r: RelId, row: &Json) -> Result<Vec<Elem>, String> {
        let row = row.as_array().ok_or("expected an array of names")?;
        let params = &m.relation(r).params;
        if row.len() != params.len() {
            return Err(format!("{} names, but the relation has {} arguments", row.len(), params.len()));
        }
        row.iter().zip(params).map(|(x, ty)| self.element(m, ty, x.as_str().ok_or("expected names")?)).collect()
    }

    /// The object, participant or enum value that `name` denotes at a position of type `ty`.
    fn element(&self, m: &Model, ty: &Ty, name: &str) -> Result<Elem, String> {
        let Ty::Named(t) = ty else { return Err("this relation cannot be observed".into()) };
        let shown = m.ty_text(ty);
        let layout = Layout::new(m);
        match &m.ty(*t).kind {
            TypeKind::Enum(variants) => {
                let named = |v: &String| is_suffix(name, &format!("{}.{v}", m.ty(*t).path)) && name.contains('.');
                let i = variants.iter().position(named).ok_or_else(|| {
                    let last = m.ty(*t).path.rsplit('.').next().unwrap_or_default();
                    format!("`{name}` is not a value of {shown}; write `{last}.{}`", variants.first().map_or("", |v| v))
                })?;
                Ok(Elem::Variant(*t, i))
            }
            TypeKind::Entity(_) if layout.is_finite(*t) => {
                let all = layout.classes(*t).into_iter().filter(|c| matches!(c, Class::Exact(_)));
                let mut found = all.filter(|c| is_suffix(name, &m.ty(c.ty()).path));
                match (found.next(), found.next()) {
                    (Some(c), None) => Ok(Elem::Object(c, 0)),
                    (None, _) => Err(format!("`{name}` is not a participant of {shown}")),
                    _ => Err(format!("`{name}` is ambiguous; write the whole path")),
                }
            }
            TypeKind::Entity(_) => {
                let mut found = vec![];
                for (own, p) in &self.populations {
                    if m.is_subtype(*own, *t) {
                        let at = p.instances.iter().position(|i| i == name);
                        found.extend(at.map(|i| Elem::Object(Class::Exact(*own), i as u32)));
                    }
                }
                match found[..] {
                    [x] => Ok(x),
                    [] => Err(format!("`{name}` is not among the instances of {shown} under `entities`")),
                    _ => Err(format!("`{name}` names instances of several types")),
                }
            }
        }
    }

    pub fn names(&self) -> BTreeMap<Elem, String> {
        let all = self.populations.iter().flat_map(|(t, p)| p.instances.iter().enumerate().map(|(i, n)| (*t, i, n)));
        all.map(|(t, i, n)| (Elem::Object(Class::Exact(t), i as u32), n.clone())).collect()
    }

    /// Slots a bounded search needs so that unobserved objects can occur beside observed ones.
    pub fn least(&self) -> BTreeMap<Class, u32> {
        let slots = |p: &Population| p.instances.len() as u32 + u32::from(!p.complete);
        self.populations.iter().map(|(t, p)| (Class::Exact(*t), slots(p))).collect()
    }

    /// Whether the population of a class is closed: an export of `Job` lists every job, instances
    /// of undeclared descendants of `Job` included. Declared descendants have their own entries.
    pub fn closes(&self, class: Class) -> bool {
        self.populations.get(&class.ty()).is_some_and(|p| p.complete)
    }

    /// Everything observed, as facts about `w`.
    pub fn facts(&self, enc: &dyn Encoding, w: World) -> Vec<Term> {
        let layout = enc.layout();
        let elems: Vec<Elem> = self.names().into_keys().collect();
        let mut out = enc.identify(&elems);
        out.extend(elems.iter().map(|e| enc.live(w, &enc.element(*e))));
        let plain = |t: Res<Term>| t.expect("observations contain no formulas");
        for (t, p) in self.populations.iter().filter(|(_, p)| p.complete) {
            let mut classes = vec![Class::Exact(*t)];
            if layout.openness(*t) != Openness::Never {
                classes.push(Class::Unknown(*t));
            }
            let all: Vec<Obj> =
                (0..p.instances.len()).map(|i| enc.element(Elem::Object(Class::Exact(*t), i as u32))).collect();
            out.push(plain(enc.each(Q::Forall, &Domain::Classes(*t, classes), w, &mut |x| {
                Ok(Term::or(all.iter().map(|o| enc.same(&x, o))))
            })));
        }
        for (r, rows) in &self.relations {
            let args = |row: &[Elem]| row.iter().map(|e| enc.element(*e)).collect::<Vec<Obj>>();
            for (row, truth) in &rows.rows {
                let t = enc.tuple(*r, w, &args(row));
                out.push(if *truth { t } else { Term::not(t) });
            }
            if rows.complete {
                let listed: Vec<Vec<Obj>> =
                    rows.rows.iter().filter(|(_, truth)| **truth).map(|(row, _)| args(row)).collect();
                out.push(plain(each_tuple(enc, *r, w, &mut |xs| {
                    let row = |row: &Vec<Obj>| Term::and(row.iter().zip(xs).map(|(a, b)| enc.same(a, b)));
                    Ok(Term::implies(enc.tuple(*r, w, xs), Term::or(listed.iter().map(row))))
                })));
            }
        }
        out
    }

    /// Partially covered relations and populations that a claim depends on, by name.
    pub fn uncovered(&self, m: &Model, c: &Claim) -> Vec<String> {
        let layout = Layout::new(m);
        let (mut relations, mut types) = (BTreeSet::new(), BTreeSet::new());
        for v in &c.binders {
            types.extend(entity_type(m, &m.var(*v).ty));
        }
        dependencies(m, &c.formula, &mut relations, &mut types);
        let mut out = vec![];
        let classes: BTreeSet<Class> =
            types.iter().filter(|t| !layout.is_finite(**t)).flat_map(|t| layout.classes(*t)).collect();
        for t in classes.iter().filter(|c| !self.closes(**c)).map(|c| c.ty()).collect::<BTreeSet<_>>() {
            out.push(format!("other instances of {}", m.ty(t).path));
        }
        for r in relations {
            if !self.relations.get(&r).is_some_and(|rows| rows.complete) {
                out.push(format!("rows of {}", m.relation(r).path));
            }
        }
        out
    }
}

/// Stored relations that a formula reads, through definitions, and types it quantifies over.
pub(crate) fn dependencies(m: &Model, e: &Expr, relations: &mut BTreeSet<RelId>, types: &mut BTreeSet<TypeId>) {
    let mut seen: BTreeSet<RelId> = BTreeSet::new();
    let mut givens: BTreeSet<GivenId> = BTreeSet::new();
    let mut open = vec![e];
    while let Some(e) = open.pop() {
        e.walk(&mut |e| match &e.kind {
            ExprKind::Read(r, args) => {
                let mut targets = vec![*r];
                if let Some(t) = args.first().and_then(|a| entity_type(m, &a.ty)) {
                    let layout = Layout::new(m);
                    targets = layout.classes(t).into_iter().map(|c| m.realization(*r, c.ty())).collect();
                }
                for r in targets {
                    if seen.insert(r) {
                        match &m.relation(r).definition {
                            Definition::Derived(cases) => open.extend(cases.iter().map(|c| &c.body)),
                            _ => drop(relations.insert(r)),
                        }
                    }
                }
            }
            ExprKind::Given(g, _) if givens.insert(*g) => {
                types.extend(entity_type(m, &m.given(*g).ty));
                open.extend(m.given(*g).cases.iter().map(|c| &c.filter));
            }
            ExprKind::Quantified(_, v, _) | ExprKind::Collect { element: v, .. } => {
                types.extend(entity_type(m, &m.var(*v).ty))
            }
            ExprKind::Exists(t) => drop(types.insert(*t)),
            ExprKind::Empty => types.extend(Layout::new(m).families()),
            _ => {}
        });
    }
}

fn object<'a>(j: &'a Json, at: &str) -> Result<&'a [(String, Json)], String> {
    j.as_object().ok_or_else(|| format!("{at}: expected an object, found {}", j.type_name()))
}

fn only(members: &[(String, Json)], at: &str, known: &[&str]) -> Result<(), String> {
    match members.iter().find(|(k, _)| !known.contains(&k.as_str())) {
        Some((k, _)) => Err(format!("{at}: unknown member `{k}`; expected {}", known.join(", "))),
        None => Ok(()),
    }
}

fn list<'a>(j: &'a Json, key: &str, at: &str) -> Result<&'a [Json], String> {
    match j.get(key) {
        None => Ok(&[]),
        Some(v) => v.as_array().ok_or_else(|| format!("{at}: `{key}` must be an array")),
    }
}

fn coverage(j: &Json, at: &str) -> Result<bool, String> {
    match j.get("coverage").map(|c| c.as_str()) {
        None | Some(Some("partial")) => Ok(false),
        Some(Some("complete")) => Ok(true),
        _ => Err(format!("{at}: `coverage` must be \"partial\" or \"complete\"")),
    }
}

/// `name` is the path or its last segments.
fn is_suffix(name: &str, path: &str) -> bool {
    path.strip_suffix(name).is_some_and(|rest| rest.is_empty() || rest.ends_with('.'))
}

fn population_type(m: &Model, name: &str) -> Result<TypeId, String> {
    let Some(t) = m.types.iter().find(|t| t.path == name) else {
        return Err(format!("no entity `{name}` in this design"));
    };
    match &t.kind {
        TypeKind::Enum(_) => Err(format!("`{name}` is an enum and has no instances")),
        TypeKind::Entity(e) if e.is_finite => {
            Err(format!("`{name}` is finite: its participants are part of the model"))
        }
        TypeKind::Entity(e) if e.is_abstract => {
            Err(format!("`{name}` is abstract; list instances under their concrete types"))
        }
        TypeKind::Entity(_) => Ok(t.id),
    }
}

fn relation(m: &Model, name: &str) -> Result<RelId, String> {
    // `~` is accepted because sources write it.
    let plain = name.replace('~', "");
    let Some(r) = m.relations.iter().find(|r| r.path == plain) else {
        return Err(format!("no relation `{name}` in this design"));
    };
    match &r.definition {
        Definition::Primitive(_) => Ok(r.id),
        Definition::Derived(_) => {
            Err(format!("`{name}` is defined by the model; record the relations it is defined from"))
        }
        Definition::Abstract => Err(format!("`{name}` is abstract; record the relations that realize it")),
    }
}
