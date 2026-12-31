//! Observation files (decision Q9): named instances and rows, each with its coverage.

use crate::layout::*;
use pudding_sema::core::*;
use pudding_util::Json;
use std::collections::HashMap;

/// Observed facts by type and relation, before a scope is chosen.
pub struct Observation {
    instances: HashMap<TypeId, (Vec<String>, bool)>,
    relations: Vec<(RelId, Rows)>,
}

struct Rows {
    yes: Vec<Vec<String>>,
    no: Vec<Vec<String>>,
    complete: bool,
}

/// What the observations settle in a scope.
pub struct Facts {
    /// Least and greatest population of each group.
    pub populations: Vec<(usize, usize)>,
    pub known: u128,
    pub values: u128,
    pub names: HashMap<Atom, String>,
}

fn strings(j: Option<&Json>, what: &str) -> Result<Vec<String>, String> {
    let list = j.map_or(Some(&[][..]), Json::as_array).ok_or(format!("{what} must be a list"))?;
    list.iter().map(|x| x.as_str().map(str::to_string).ok_or(format!("{what} must hold strings"))).collect()
}

fn complete(j: &Json) -> Result<bool, String> {
    match j.get("coverage").map(|c| c.as_str()) {
        None | Some(Some("partial")) => Ok(false),
        Some(Some("complete")) => Ok(true),
        _ => Err("`coverage` is `partial` or `complete`".into()),
    }
}

impl Observation {
    pub fn parse(m: &Model, j: &Json) -> Result<Observation, String> {
        let mut out = Observation { instances: HashMap::new(), relations: vec![] };
        for (path, x) in j.get("entities").and_then(Json::as_object).unwrap_or(&[]) {
            let t = m.types.iter().find(|t| t.path == *path).ok_or(format!("unknown entity `{path}`"))?;
            if m.entity(t.id).is_none_or(|e| e.is_abstract || e.is_finite) {
                return Err(format!("`{path}` is not a concrete entity with instances"));
            }
            out.instances.insert(t.id, (strings(x.get("instances"), "`instances`")?, complete(x)?));
        }
        for (path, x) in j.get("relations").and_then(Json::as_object).unwrap_or(&[]) {
            let r = m.relations.iter().find(|r| r.path == *path).ok_or(format!("unknown relation `{path}`"))?;
            if !matches!(r.definition, Definition::Primitive(_)) {
                return Err(format!("`{path}` is defined by a formula and cannot be observed"));
            }
            let rows = |key: &str| -> Result<Vec<Vec<String>>, String> {
                let list = x.get(key).map_or(Some(&[][..]), Json::as_array).ok_or(format!("`{key}` must be a list"))?;
                list.iter().map(|row| strings(Some(row), "a row")).collect()
            };
            out.relations.push((r.id, Rows { yes: rows("true")?, no: rows("false")?, complete: complete(x)? }));
        }
        Ok(out)
    }

    /// Number of named instances of a type, and whether there are no others.
    pub fn population(&self, t: TypeId) -> (usize, bool) {
        self.instances.get(&t).map_or((0, false), |x| (x.0.len(), x.1))
    }

    pub fn facts(&self, l: &Layout) -> Result<Facts, String> {
        let mut out = Facts { populations: vec![], known: 0, values: 0, names: HashMap::new() };
        for g in &l.groups {
            let (named, closed) = if g.unknown { (0, false) } else { self.population(g.ty) };
            out.populations.push((named, if closed { named } else { g.capacity }));
            for (i, name) in self.instances.get(&g.ty).filter(|_| !g.unknown).into_iter().flat_map(|x| &x.0).enumerate()
            {
                out.names.insert((g.first + i) as Atom, name.clone());
            }
        }
        for (r, rows) in &self.relations {
            if rows.complete {
                // Complete coverage settles the rows of unobserved objects as well.
                for (c, _) in l.cells.iter().enumerate().filter(|(_, c)| c.relation == *r) {
                    out.known |= 1 << c;
                }
            }
            for (row, value) in rows.yes.iter().map(|r| (r, true)).chain(rows.no.iter().map(|r| (r, false))) {
                let types = &l.m.relation(*r).params;
                if row.len() != types.len() {
                    return Err(format!("a row of `{}` needs {} values", l.m.relation(*r).path, types.len()));
                }
                let args = row
                    .iter()
                    .zip(types)
                    .map(|(name, ty)| self.value(l, &out.names, name, ty))
                    .collect::<Result<Vec<_>, _>>()?;
                let c = l.cell(*r, &args).ok_or(format!("bad row of `{}`", l.m.relation(*r).path))?;
                if out.known >> c & 1 == 1 && (out.values >> c & 1 == 1) != value && (!rows.complete || !value) {
                    return Err(format!("contradictory rows of `{}`", l.m.relation(*r).path));
                }
                out.known |= 1 << c;
                if value {
                    out.values |= 1 << c;
                }
            }
        }
        Ok(out)
    }

    fn value(&self, l: &Layout, names: &HashMap<Atom, String>, name: &str, ty: &Ty) -> Result<Val, String> {
        let is = |v: &Val| match v {
            Val::Bool(b) => name == b.to_string(),
            Val::Atom(a) => match l.atoms[*a as usize].0 {
                AtomKind::Slot(_) => names.get(a).is_some_and(|n| n == name),
                AtomKind::Participant => l.m.ty(l.type_of(*a)).path == name,
                AtomKind::Variant(i) => {
                    let t = l.m.ty(l.type_of(*a));
                    let TypeKind::Enum(v) = &t.kind else { return false };
                    let full = format!("{}.{}", t.path, v[i]);
                    full == name || name.contains('.') && full.ends_with(&format!(".{name}"))
                }
            },
            _ => false,
        };
        l.domain(ty).into_iter().find(is).ok_or(format!("unknown value `{name}`"))
    }
}
