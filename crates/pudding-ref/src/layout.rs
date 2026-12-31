//! Concrete worlds for a finite scope.
//!
//! Every object, participant and enum variant is an *atom*, numbered from 0; objects come first and
//! are called *slots*. A world is a set of live slots and one bit per tuple (*cell*) of each stored
//! relation. The bit of a tuple with a dead slot is always 0.

use pudding_sema::core::*;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

pub type Atom = u8;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Val {
    Bool(bool),
    Atom(Atom),
    /// A set of atoms.
    Set(u128),
    /// A method entry, on one object if the variable was bound by `in self`.
    Method(u32, Option<Atom>),
    /// Index of an explored step.
    Step(u32),
    /// Index of a recorded attempt, or [`CURRENT_EVENT`].
    Event(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct World {
    pub live: u64,
    pub cells: u128,
}

/// Slots of one exact type.
#[derive(Clone, Debug)]
pub struct Group {
    pub ty: TypeId,
    /// Objects of undeclared descendants of `ty` rather than direct instances.
    pub unknown: bool,
    /// Objects of heirs that nobody has declared, somewhere else than beside their parent (D94). At most one
    /// of all these is there at a time.
    pub undeclared: bool,
    pub first: usize,
    pub capacity: usize,
}

#[derive(Clone, Copy, Debug)]
pub enum AtomKind {
    Slot(usize),
    Participant,
    Variant(usize),
}

#[derive(Clone, Debug)]
pub struct Cell {
    pub relation: RelId,
    pub args: Vec<Val>,
    /// Slots that must be live.
    pub slots: u64,
    pub mutable: bool,
    /// The receiver, for instance relations.
    pub receiver: Option<Atom>,
}

struct Table {
    base: usize,
    domains: Vec<Vec<Val>>,
}

impl Table {
    fn index(&self, args: &[Val]) -> Option<usize> {
        let mut at = 0;
        for (d, a) in self.domains.iter().zip(args) {
            at = at * d.len() + d.iter().position(|x| x == a)?;
        }
        Some(self.base + at)
    }
}

/// A renaming of slots with its effect on cells.
pub struct Renaming {
    pub slots: Vec<Atom>,
    cells: Vec<u8>,
}

pub struct Layout<'m> {
    pub m: &'m Model,
    pub groups: Vec<Group>,
    pub slots: usize,
    /// Kind and type of each atom.
    pub atoms: Vec<(AtomKind, TypeId)>,
    pub cells: Vec<Cell>,
    tables: Vec<Option<Table>>,
    /// Payload tuples of all effects, numbered like cells.
    pub payloads: Vec<(EffectId, Vec<Val>)>,
    effects: Vec<Table>,
    /// Atoms of each type's family.
    pub members: Vec<u128>,
    renamings: RefCell<HashMap<u64, Rc<Vec<Renaming>>>>,
}

fn product(domains: &[Vec<Val>]) -> Vec<Vec<Val>> {
    domains.iter().fold(vec![vec![]], |acc, d| {
        acc.iter().flat_map(|p| d.iter().map(move |v| p.iter().copied().chain([*v]).collect())).collect()
    })
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![vec![]];
    }
    let shorter = permutations(n - 1);
    shorter.iter().flat_map(|p| (0..n).map(move |i| [&p[..i], &[n - 1], &p[i..]].concat())).collect()
}

/// Renamings beyond this number are not tried. Worlds then stay distinct that could be merged,
/// which costs time and loses nothing.
const MAX_RENAMINGS: usize = 2000;

impl<'m> Layout<'m> {
    /// `capacity` gives the number of slots for each exact type.
    pub fn new(m: &'m Model, capacity: impl Fn(TypeId, bool) -> usize) -> Result<Layout<'m>, String> {
        let mut groups = vec![];
        let mut atoms = vec![];
        for t in &m.types {
            let TypeKind::Entity(e) = &t.kind else { continue };
            if e.is_finite || (e.is_abstract && !e.unknown_descendants) {
                continue;
            }
            // Unknown descendants of a concrete type obey its whole contract and nothing else is
            // known of them, so its direct instances already represent them.
            let (unknown, undeclared) = (e.is_abstract, e.is_undeclared);
            let capacity = capacity(t.id, unknown).min(if undeclared { 1 } else { usize::MAX });
            let g = Group { ty: t.id, unknown, undeclared, first: atoms.len(), capacity };
            atoms.extend((0..g.capacity).map(|_| (AtomKind::Slot(groups.len()), t.id)));
            groups.push(g);
        }
        let slots = atoms.len();
        for t in &m.types {
            match &t.kind {
                TypeKind::Entity(e) if e.is_finite && !e.is_abstract => atoms.push((AtomKind::Participant, t.id)),
                TypeKind::Enum(v) => atoms.extend((0..v.len()).map(|i| (AtomKind::Variant(i), t.id))),
                _ => {}
            }
        }
        if slots > 64 || atoms.len() > 128 {
            return Err(format!("the scope needs {slots} objects and {} atoms; at most 64 and 128 fit", atoms.len()));
        }
        let members = m
            .types
            .iter()
            .map(|t| atoms.iter().enumerate().filter(|(_, a)| m.is_subtype(a.1, t.id)).fold(0, |s, (i, _)| s | 1 << i))
            .collect();
        let mut out = Layout {
            m,
            groups,
            slots,
            atoms,
            cells: vec![],
            tables: vec![],
            payloads: vec![],
            effects: vec![],
            members,
            renamings: RefCell::default(),
        };
        for r in &m.relations {
            let table = out.relation_domains(r).map(|domains| Table { base: out.cells.len(), domains });
            if let Some(t) = &table {
                for args in product(&t.domains) {
                    let slots = out.slots_of(&args);
                    let receiver = match (r.scope, args.first()) {
                        (RelationScope::Instance, Some(Val::Atom(a))) => Some(*a),
                        _ => None,
                    };
                    out.cells.push(Cell { relation: r.id, args, slots, mutable: r.mutable, receiver });
                }
            }
            out.tables.push(table);
        }
        for e in &m.effects {
            let domains: Vec<_> = e.params.iter().map(|p| out.domain(&m.var(*p).ty)).collect();
            out.payloads.extend(product(&domains).into_iter().map(|args| (e.id, args)));
            out.effects
                .push(Table { base: out.payloads.len() - domains.iter().map(Vec::len).product::<usize>(), domains });
        }
        if out.cells.len() > 128 || out.payloads.len() > 128 {
            return Err(format!(
                "the scope needs {} tuples and {} effect payloads; at most 128 of each fit",
                out.cells.len(),
                out.payloads.len()
            ));
        }
        Ok(out)
    }

    /// `None` for relations that are definitions.
    fn relation_domains(&self, r: &Relation) -> Option<Vec<Vec<Val>>> {
        let mut domains: Vec<_> = r.params.iter().map(|t| self.domain(t)).collect();
        match r.definition {
            Definition::Primitive(_) => Some(domains),
            Definition::Derived(_) => None,
            // How an unknown descendant realizes it is unknown, so its rows are free storage.
            Definition::Abstract => {
                if let (RelationScope::Instance | RelationScope::Participant, Some(d)) = (r.scope, domains.first_mut())
                {
                    d.retain(|v| matches!(v, Val::Atom(a) if self.m.realization(r.id, self.type_of(*a)) == r.id));
                }
                Some(domains)
            }
        }
    }

    pub fn type_of(&self, a: Atom) -> TypeId {
        self.atoms[a as usize].1
    }

    pub fn group_of(&self, a: Atom) -> Option<&Group> {
        match self.atoms[a as usize].0 {
            AtomKind::Slot(g) => Some(&self.groups[g]),
            _ => None,
        }
    }

    /// All values of a type, live or not.
    pub fn domain(&self, ty: &Ty) -> Vec<Val> {
        match ty {
            Ty::Bool => vec![Val::Bool(false), Val::Bool(true)],
            Ty::Named(t) => bits(self.members[t.index()]).map(|a| Val::Atom(a as Atom)).collect(),
            Ty::Set(t) => {
                let Ty::Named(t) = **t else { return vec![] };
                subsets(self.members[t.index()]).map(Val::Set).collect()
            }
            _ => vec![],
        }
    }

    pub fn live_domain(&self, ty: &Ty, w: &World) -> Vec<Val> {
        let live = self.live_atoms(w);
        match ty {
            Ty::Named(t) => bits(self.members[t.index()] & live).map(|a| Val::Atom(a as Atom)).collect(),
            Ty::Set(t) => {
                let Ty::Named(t) = **t else { return vec![] };
                subsets(self.members[t.index()] & live).map(Val::Set).collect()
            }
            _ => self.domain(ty),
        }
    }

    /// Live objects and all fixed values.
    pub fn live_atoms(&self, w: &World) -> u128 {
        !low(self.slots) | w.live as u128
    }

    pub fn is_live(&self, v: Val, w: &World) -> bool {
        match v {
            Val::Atom(a) => self.live_atoms(w) >> a & 1 == 1,
            Val::Set(s) => s & !self.live_atoms(w) == 0,
            _ => true,
        }
    }

    pub fn fits(&self, v: Val, ty: &Ty) -> bool {
        match (v, ty) {
            (Val::Atom(a), Ty::Named(t)) => self.members[t.index()] >> a & 1 == 1,
            (Val::Set(s), Ty::Set(t)) => matches!(**t, Ty::Named(t) if s & !self.members[t.index()] == 0),
            (Val::Bool(_), Ty::Bool) => true,
            _ => false,
        }
    }

    pub fn slots_of(&self, vals: &[Val]) -> u64 {
        let all = vals.iter().fold(0u128, |s, v| match v {
            Val::Atom(a) => s | 1 << a,
            Val::Set(x) => s | x,
            Val::Method(_, Some(a)) => s | 1 << a,
            _ => s,
        });
        (all & low(self.slots)) as u64
    }

    pub fn cell(&self, r: RelId, args: &[Val]) -> Option<usize> {
        self.tables[r.index()].as_ref()?.index(args)
    }

    pub fn payload(&self, e: EffectId, args: &[Val]) -> Option<usize> {
        self.effects[e.index()].index(args)
    }

    /// Slots of undeclared heirs.
    pub fn undeclared(&self) -> u64 {
        self.groups.iter().filter(|g| g.undeclared && g.capacity > 0).fold(0, |s, g| s | 1 << g.first)
    }

    /// Whether a definition or claim written for these receivers speaks for the atom.
    pub fn covered(&self, c: &Covers, a: Atom) -> bool {
        let t = self.type_of(a);
        match self.group_of(a) {
            Some(g) if g.unknown => c.unknown && c.below.is_none_or(|b| b == t),
            _ => c.concrete.contains(&t),
        }
    }

    // ---- Symmetry ----

    /// Renamings within the live slots of each group. Live slots are always the first ones.
    fn renamings(&self, live: u64) -> Rc<Vec<Renaming>> {
        if let Some(r) = self.renamings.borrow().get(&live) {
            return r.clone();
        }
        let mut all: Vec<Vec<Atom>> = vec![(0..self.slots as u8).collect()];
        for g in &self.groups {
            let n = (g.first..g.first + g.capacity).filter(|s| live >> s & 1 == 1).count();
            let orders = permutations(n);
            if all.len() * orders.len() > MAX_RENAMINGS {
                continue;
            }
            all = all
                .iter()
                .flat_map(|base| {
                    orders.iter().map(move |o| {
                        let mut next = base.clone();
                        o.iter().enumerate().for_each(|(i, j)| next[g.first + i] = (g.first + j) as u8);
                        next
                    })
                })
                .collect();
        }
        let make = |slots: Vec<Atom>| {
            let to = |c: &Cell| {
                let args: Vec<_> = c.args.iter().map(|v| rename(*v, &slots)).collect();
                self.cell(c.relation, &args).expect("renaming keeps types") as u8
            };
            Renaming { cells: self.cells.iter().map(to).collect(), slots }
        };
        let r = Rc::new(all.into_iter().map(make).collect::<Vec<_>>());
        self.renamings.borrow_mut().insert(live, r.clone());
        r
    }

    /// The representative of a world up to renaming, with the renaming that leads there.
    pub fn canonical(&self, w: &World) -> (World, Vec<Atom>) {
        let all = self.renamings(w.live);
        let image = |r: &Renaming| bits(w.cells).fold(0u128, |s, c| s | 1 << r.cells[c]);
        let best = all.iter().min_by_key(|r| image(r)).expect("the identity is a renaming");
        (World { live: w.live, cells: image(best) }, best.slots.clone())
    }
}

pub fn rename(v: Val, slots: &[Atom]) -> Val {
    let one = |a: Atom| slots.get(a as usize).copied().unwrap_or(a);
    match v {
        Val::Atom(a) => Val::Atom(one(a)),
        Val::Set(s) => Val::Set(bits(s).fold(0, |x, a| x | 1 << one(a as Atom))),
        Val::Method(m, r) => Val::Method(m, r.map(one)),
        other => other,
    }
}

/// The lowest `n` bits.
pub fn low(n: usize) -> u128 {
    if n >= 128 {
        u128::MAX
    } else {
        (1 << n) - 1
    }
}

pub fn bits(mut s: u128) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        (s != 0).then(|| {
            let i = s.trailing_zeros() as usize;
            s &= s - 1;
            i
        })
    })
}

/// All subsets of a set, the empty one first.
pub fn subsets(mask: u128) -> impl Iterator<Item = u128> {
    let mut next = Some(0u128);
    std::iter::from_fn(move || {
        let s = next?;
        next = (s != mask).then(|| (s | !mask).wrapping_add(1) & mask);
        Some(s)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn subsets_are_complete() {
        assert_eq!(subsets(0b101).collect::<Vec<_>>(), [0, 1, 0b100, 0b101]);
        assert_eq!(subsets(0).count(), 1);
        assert_eq!(subsets(1 << 127).count(), 2);
    }

    #[test]
    fn renamed_worlds_share_a_representative() {
        let text = "entity P:\n    pass\n\nentity J:\n    attribute owner(self, p: P) := opaque \"o\"\n";
        let m = pudding_sema::analyze_sources(&[("m.pudding", text)], "m.pudding", None).model.unwrap();
        let l = Layout::new(&m, |_, _| 2).unwrap();
        assert_eq!(l.cells.len(), 4);
        // Relations between two and two, up to renaming both sides: 7 of 16.
        let all: std::collections::HashSet<_> =
            (0..16).map(|cells| l.canonical(&World { live: 0b1111, cells }).0).collect();
        assert_eq!(all.len(), 7);
        // A cell never survives with a dead slot, so one job sees two principals in 3 ways.
        let first_job: Vec<_> =
            l.cells.iter().enumerate().filter(|(_, c)| c.receiver == Some(2)).map(|(i, _)| 1u128 << i).collect();
        let some: std::collections::HashSet<_> =
            subsets(first_job.iter().sum()).map(|cells| l.canonical(&World { live: 0b0111, cells }).0).collect();
        assert_eq!(some.len(), 3);
    }
}
