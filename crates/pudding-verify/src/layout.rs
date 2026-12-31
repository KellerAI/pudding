//! Which kinds of identity exist, and who a type, claim or definition speaks for.

use pudding_sema::core::*;

/// The exact kind of one identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Class {
    /// A direct instance of a concrete type, or the participant that a finite type is.
    Exact(TypeId),
    /// An instance of an undeclared descendant whose closest declared ancestor is this type.
    Unknown(TypeId),
}

impl Class {
    pub fn ty(self) -> TypeId {
        match self {
            Class::Exact(t) | Class::Unknown(t) => t,
        }
    }
}

/// Whether undeclared descendants directly below a type are possible.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Openness<'m> {
    /// No declaration rules them out.
    Open,
    /// Only the seals with these indices in [`Model::seals`] do, each by itself.
    Sealed(&'m [usize]),
    /// The root selected one realization, so there are none whatever is sealed.
    Never,
}

/// Classes of a model. Cheap to copy.
#[derive(Clone, Copy)]
pub struct Layout<'m> {
    pub m: &'m Model,
}

impl<'m> Layout<'m> {
    pub fn new(m: &'m Model) -> Layout<'m> {
        Layout { m }
    }

    fn entity(&self, t: TypeId) -> &'m EntityType {
        self.m.entity(t).expect("an entity type")
    }

    /// The topmost ancestor. One family shares one SMT sort.
    pub fn family(&self, t: TypeId) -> TypeId {
        let mut at = t;
        while let Some(p) = self.entity(at).parent {
            at = p;
        }
        at
    }

    /// The topmost type of every family, finite ones included.
    pub fn families(&self) -> Vec<TypeId> {
        let all = self.m.types.iter().filter(|t| self.m.entity(t.id).is_some());
        all.map(|t| t.id).filter(|t| self.entity(*t).parent.is_none()).collect()
    }

    pub fn is_finite(&self, t: TypeId) -> bool {
        self.entity(t).is_finite
    }

    pub fn openness(&self, t: TypeId) -> Openness<'m> {
        let e = self.entity(t);
        match e.descendant_seals.as_slice() {
            _ if e.unknown_descendants => Openness::Open,
            [] => Openness::Never,
            seals => Openness::Sealed(seals),
        }
    }

    /// Everything a variable of type `t` ranges over. Sealed unknown classes are listed too; the
    /// seal is a premise that keeps them empty.
    pub fn classes(&self, t: TypeId) -> Vec<Class> {
        let below =
            self.m.types.iter().map(|d| d.id).filter(|d| self.m.entity(*d).is_some() && self.m.is_subtype(*d, t));
        let mut out = vec![];
        for d in below {
            if !self.entity(d).is_abstract {
                out.push(Class::Exact(d));
            }
            if self.openness(d) != Openness::Never {
                out.push(Class::Unknown(d));
            }
        }
        out.sort();
        out
    }

    /// Classes of undeclared types for which nobody says how they realize an abstract relation.
    /// Whether they store it is not known either.
    pub fn unrealized(&self, r: RelId) -> Vec<Class> {
        let relation = self.m.relation(r);
        if !relation.mutable
            || !matches!(relation.definition, Definition::Abstract)
            || relation.scope != RelationScope::Instance
        {
            return vec![];
        }
        let Some(Ty::Named(t)) = relation.params.first() else { return vec![] };
        self.classes(*t)
            .into_iter()
            .filter(|c| matches!(c, Class::Unknown(k) if self.m.realization(r, *k) == r))
            .collect()
    }

    /// Some undeclared type or model may say how it realizes this relation, and what changes it is then
    /// not known. A slot without a receiver has no class to tell by, so all of it is open (D93, 29).
    pub fn is_left_open(&self, r: RelId) -> bool {
        self.is_open_slot(r) || !self.unrealized(r).is_empty()
    }

    /// The same for a relation that belongs to no object.
    pub fn is_open_slot(&self, r: RelId) -> bool {
        let relation = self.m.relation(r);
        relation.mutable
            && matches!(relation.definition, Definition::Abstract)
            && matches!(relation.scope, RelationScope::Static | RelationScope::Model)
    }

    /// The classes that a claim or definition case with this receiver type speaks for.
    ///
    /// Core computes [`Covers::unknown`] with seals in force. When a seal is withdrawn, the
    /// descendants it excluded are subject to the same copies as in an open family.
    pub fn covered(&self, receiver: TypeId, covers: &Covers) -> Vec<Class> {
        let e = self.entity(receiver);
        let unknown = covers.unknown || !e.descendant_seals.is_empty();
        let mut out: Vec<Class> = covers.concrete.iter().map(|c| Class::Exact(*c)).collect();
        out.extend(self.classes(receiver).into_iter().filter(|c| match c {
            Class::Exact(_) => false,
            Class::Unknown(t) => unknown && covers.below.is_none_or(|b| b == *t),
        }));
        out.sort();
        out
    }

    /// The type of a claim's receiver or participant: its first binder, when `covers` is about it.
    pub fn receiver(&self, binder: VarId) -> Option<TypeId> {
        match (&self.m.var(binder).ty, self.m.var(binder).role) {
            (Ty::Named(t), VarRole::Receiver) if self.m.entity(*t).is_some() => Some(*t),
            _ => None,
        }
    }

    /// Name of an identity of this class, before numbering: `job`, or `job'` for unknown types.
    pub fn short_name(&self, class: Class) -> String {
        let e = self.entity(class.ty());
        if let Some(family) = e.parent.filter(|_| e.is_undeclared) {
            let last = |path: &str| path.rsplit('.').next().unwrap_or(path).to_string();
            let path = &self.m.ty(class.ty()).path;
            let word = if path.contains("<overriding") { "overridingHeir" } else { "heir" };
            let owner = self.m.owner(self.m.ty(class.ty()).parent_scope);
            let place = if owner.kind == OwnerKind::File { String::new() } else { format!("In{}", last(&owner.path)) };
            return format!("{word}Of{}{place}", last(&self.m.ty(family).path));
        }
        let path = &self.m.ty(class.ty()).path;
        let last = path.rsplit('.').next().unwrap_or(path);
        let mut name = last.to_string();
        name[..1].make_ascii_lowercase();
        if matches!(class, Class::Unknown(_)) {
            name = format!("unknown{last}");
        }
        name
    }

    /// Type shown for an identity of this class.
    pub fn class_name(&self, class: Class) -> String {
        let path = &self.m.ty(class.ty()).path;
        if self.entity(class.ty()).is_undeclared {
            return path.clone();
        }
        match class {
            Class::Exact(_) => path.clone(),
            Class::Unknown(_) => format!("unknown descendant of {path}"),
        }
    }
}
