//! Kinds of objects. The gates of an inherited member depend on the
//! object it is used on, and so does whether it belongs to what a model contains.
//!
//! The kind of an object is the declared type closest to its own. An undeclared heir is of the kind
//! of its closest declared ancestor: it is protected, and contained, like that one.

use super::*;

impl<'m> Authority<'m> {
    pub(super) fn scope_of(&self, t: TypeId) -> Option<OwnerId> {
        self.m.entity(t).map(|e| e.scope)
    }

    fn is_inhabited(&self, t: TypeId) -> bool {
        self.m.entity(t).is_some_and(|e| !e.is_abstract || self.has_unknown_descendants(t))
    }

    /// The kinds that objects of a family can have.
    pub(super) fn kinds_of(&self, t: TypeId) -> Vec<TypeId> {
        self.m.types.iter().map(|x| x.id).filter(|x| self.m.is_subtype(*x, t) && self.is_inhabited(*x)).collect()
    }

    /// The kinds of object that a target can be used on. `None` stands for a use without a receiver.
    pub(super) fn receivers(&self, t: Target) -> Vec<Option<TypeId>> {
        let m = self.m;
        let some = |all: Vec<TypeId>| all.into_iter().map(Some).collect::<Vec<_>>();
        match t {
            Target::Relation(id) => {
                let r = m.relation(id);
                match (r.scope, r.params.first()) {
                    (RelationScope::Instance | RelationScope::Participant, Some(Ty::Named(t))) => {
                        some(self.kinds_of(*t).into_iter().filter(|k| m.realization(id, *k) == id).collect())
                    }
                    _ => vec![None],
                }
            }
            Target::Method(id) => vec![m.method(id).ty.filter(|_| self.is_instance(id))],
            Target::Unknown(o) => self.unlisted_kinds(o),
            Target::New(t) => vec![Some(t)],
            Target::Effect(_) => vec![None],
        }
    }

    /// The kinds of object that an actor can run on.
    pub(super) fn runs_on(&self, a: Actor) -> Vec<Option<TypeId>> {
        match a {
            Actor::Method(id) => vec![self.m.method(id).ty.filter(|_| self.is_instance(id))],
            Actor::Unknown(o) => self.unlisted_kinds(o),
            Actor::External => vec![None],
        }
    }

    fn unlisted_kinds(&self, o: OwnerId) -> Vec<Option<TypeId>> {
        match self.m.owner(o).kind {
            OwnerKind::Entity(t) => self.kinds_of(t).into_iter().map(Some).chain([None]).collect(),
            _ => vec![None],
        }
    }

    pub(super) fn is_instance(&self, id: MethodId) -> bool {
        matches!(self.m.method(id).receiver, Receiver::Instance(_))
    }

    /// Whether all tests hold if the object in `part` is of this kind, as far as that decides it.
    pub(super) fn holds_on(&self, tests: &[Test], part: Part, kind: Option<TypeId>) -> Option<bool> {
        let one = |t: &Test| match t {
            Test::HasType(p, t) if *p == part => Some(kind.is_some_and(|k| self.m.is_subtype(k, *t))),
            Test::Is(p, e) if *p == part => match (kind, &e.kind, &e.ty) {
                (None, ..) => Some(false),
                (Some(k), ExprKind::Participant(t), _) => Some(k == *t),
                (Some(k), _, Ty::Named(t)) if !self.m.is_subtype(k, *t) => Some(false),
                _ => None,
            },
            Test::Not(inner) => self.holds_on(inner, part, kind).map(|x| !x),
            _ => None,
        };
        let all: Vec<Option<bool>> = tests.iter().map(one).collect();
        match () {
            _ if all.contains(&Some(false)) => Some(false),
            _ if all.contains(&None) => None,
            _ => Some(true),
        }
    }

    /// The decision, if it is the same for every kind of object at either end. Conditions about kinds are
    /// often true of all there are, or of none.
    pub(super) fn settled(&self, a: &Action, d: Decision) -> Decision {
        let Decision::When(c) = &d else { return d };
        let receivers = self.receivers(a.target);
        let has_receiver = matches!(a.target, Target::Unknown(_)) || receivers != [None];
        let mut all = vec![];
        for on in self.runs_on(a.actor) {
            for of in &receivers {
                all.push(self.truth(c, on, has_receiver.then_some(*of)));
            }
        }
        match all.first() {
            Some(Some(first)) if all.iter().all(|x| *x == Some(*first)) => {
                if *first {
                    Decision::Always
                } else {
                    Decision::Never
                }
            }
            _ => d,
        }
    }

    /// Whether a condition holds for objects of these kinds, as far as that decides it. `of` is unknown
    /// for a target whose first argument is no receiver.
    pub(super) fn truth(&self, c: &Cond, on: Option<TypeId>, of: Option<Option<TypeId>>) -> Option<bool> {
        let not = |x: Option<bool>| x.map(|x| !x);
        match c {
            Cond::Not(c) => not(self.truth(c, on, of)),
            Cond::All(items) => {
                let all: Vec<_> = items.iter().map(|c| self.truth(c, on, of)).collect();
                match () {
                    _ if all.contains(&Some(false)) => Some(false),
                    _ if all.contains(&None) => None,
                    _ => Some(true),
                }
            }
            Cond::Any(items) => {
                let all: Vec<_> = items.iter().map(|c| self.truth(c, on, of)).collect();
                match () {
                    _ if all.contains(&Some(true)) => Some(true),
                    _ if all.contains(&None) => None,
                    _ => Some(false),
                }
            }
            Cond::Match(m) => self.met(&m.tests, on, of),
        }
    }

    pub(super) fn met(&self, tests: &[Test], on: Option<TypeId>, of: Option<Option<TypeId>>) -> Option<bool> {
        let one = |t: &Test| match t {
            Test::Not(inner) => self.met(inner, on, of).map(|x| !x),
            _ => {
                let one = std::slice::from_ref(t);
                let there = of.and_then(|k| self.holds_on(one, Part::Arg(0), k));
                self.holds_on(one, Part::Actor, on).or(there)
            }
        };
        let all: Vec<_> = tests.iter().map(one).collect();
        match () {
            _ if all.contains(&Some(false)) => Some(false),
            _ if all.contains(&None) => None,
            _ => Some(true),
        }
    }

    /// The kinds of receiver on which the tests may select the target.
    pub(super) fn selected_receivers(&self, tests: &[Test], t: Target) -> Vec<Option<TypeId>> {
        let mut all = self.receivers(t);
        // Without a receiver the first argument is like any other.
        if !matches!(t, Target::Unknown(_)) && all == [None] {
            return all;
        }
        all.retain(|k| self.holds_on(tests, Part::Arg(0), *k) != Some(false));
        all
    }

    /// Tests that an object of the family is of one of the wanted kinds. `None` if it never is.
    pub(super) fn of_kind(&self, part: Part, family: TypeId, wanted: &dyn Fn(TypeId) -> bool) -> Option<Vec<Test>> {
        let kinds = self.kinds_of(family);
        let hits = kinds.iter().filter(|k| wanted(**k)).count();
        if hits == 0 {
            return None;
        }
        if hits == kinds.len() {
            return Some(vec![]);
        }
        let heirs = self.m.types.iter().filter(|x| self.m.entity(x.id).is_some_and(|e| e.parent == Some(family)));
        let below: Vec<(TypeId, Option<Vec<Test>>)> = heirs
            .filter(|x| !self.kinds_of(x.id).is_empty())
            .map(|x| (x.id, self.of_kind(part, x.id, wanted)))
            .collect();
        if wanted(family) || !self.is_inhabited(family) {
            // Everything but what lies in the wrong heirs.
            let wrong = below.into_iter().filter_map(|(t, inner)| match inner {
                Some(tests) if tests.is_empty() => None,
                Some(tests) => Some(Test::Not(vec![Test::HasType(part, t), Test::Not(tests)])),
                None => Some(Test::Not(vec![Test::HasType(part, t)])),
            });
            return Some(wrong.collect());
        }
        let mut right: Vec<Vec<Test>> = below
            .into_iter()
            .filter_map(|(t, inner)| Some(std::iter::once(Test::HasType(part, t)).chain(inner?).collect()))
            .collect();
        if right.len() == 1 {
            return right.pop();
        }
        Some(vec![Test::Not(right.into_iter().map(|all| Test::Not(all)).collect())])
    }

    /// The same for a part of an action. Undeclared methods may be static, and what has no receiver is of
    /// no kind.
    pub(super) fn of_kind_in(
        &self,
        a: &Action,
        part: Part,
        family: TypeId,
        wanted: &dyn Fn(TypeId) -> bool,
    ) -> Option<Vec<Test>> {
        let mut tests = self.of_kind(part, family, wanted)?;
        let unlisted = match part {
            Part::Actor => matches!(a.actor, Actor::Unknown(_)),
            _ => matches!(a.target, Target::Unknown(_)),
        };
        if unlisted && !tests.iter().any(|t| matches!(t, Test::HasType(..))) {
            tests.insert(0, Test::HasType(part, family));
        }
        Some(tests)
    }

    /// `path`, with the receiver where that is not the type that the path names.
    pub(super) fn used_on(&self, t: Target, kind: Option<TypeId>) -> String {
        let path = self.target_path(t);
        let named = match t {
            Target::Relation(r) => Some(self.m.relation(r).owner),
            Target::Unknown(o) => Some(o),
            _ => None,
        };
        match kind {
            Some(k) if named.is_some() && self.scope_of(k) != named => format!("{path} on {}", self.m.ty(k).path),
            _ => path,
        }
    }
}
