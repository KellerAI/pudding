//! Implementations that nobody has declared, from D61 on.
//!
//! An abstract method has no body. Its entry stands for what undeclared heirs of its type, or an
//! undeclared model, put there (D61, answer 14). Such a body is declared by them, so it is foreign to
//! what the abstract type protects, like the one of a declared heir. What the heir has to declare
//! itself is its own. The heir is taken to lie beside the type that it extends, as its objects are
//! taken to be protected and contained like those of that type.

use super::*;

impl<'m> Authority<'m> {
    /// The abstract method for whose undeclared implementations the actor stands.
    pub fn to_come(&self, a: Actor) -> Option<&'m Method> {
        let Actor::Method(id) = a else { return None };
        Some(self.m.method(id)).filter(|x| x.is_to_come)
    }

    /// The innermost declared scope around the actor.
    pub(super) fn around(&self, a: Actor) -> Option<OwnerId> {
        match self.to_come(a) {
            Some(x) => self.m.owner(x.owner).parent,
            None => self.home(a),
        }
    }

    /// Where the actor is declared, or what it implements. An issuer has a say over that either way.
    pub(super) fn written_in(&self, a: Actor) -> Option<OwnerId> {
        self.to_come(a).map(|x| x.declared_by).or(self.home(a))
    }

    /// The scope whose members the actor has as its own, with those of its ancestors (D80). An heir to come
    /// has what the type that it extends has. What implements a role inherits nothing from it.
    pub(super) fn kin(&self, a: Actor) -> Option<OwnerId> {
        match self.to_come(a) {
            Some(x) => x.ty.map(|_| x.owner),
            None => self.home(a),
        }
    }

    /// Take from the way of an implementation to come the boundaries of what comes with it.
    pub(super) fn leave_own(&self, a: &Action, path: &mut Vec<Crossing>) {
        let Some(x) = self.to_come(a.actor) else { return };
        let m = self.m;
        self.leave_own_object(x, a.target, path);
        let own = match a.target {
            // Two implementations of one method are declared by two heirs.
            Target::Method(id) => {
                let y = m.method(id);
                let needed = y.is_abstract && y.declaration != x.declaration;
                y.owner == x.owner && (needed || self.options.overrides)
            }
            Target::Unknown(o) => o == x.owner && self.options.overrides,
            Target::New(t) => {
                let nested = || m.entity(t).is_some_and(|e| e.is_abstract && m.is_within(e.scope, x.owner));
                Some(t) == x.ty || x.ty.is_none() && nested()
            }
            Target::Relation(_) | Target::Effect(_) => false,
        };
        if own {
            path.clear();
        }
    }

    /// The implementation runs on an object of its own heir. What this inherits from further up has the
    /// gates around its declaration and the heir's own in front of it (answer 8), not that of the type
    /// which declares the abstract method. That gate protects what is declared behind it.
    fn leave_own_object(&self, x: &Method, target: Target, path: &mut Vec<Crossing>) {
        let Some(t) = x.ty else { return };
        if self.declared_in(target).is_none_or(|o| self.m.is_within(o, x.owner)) {
            return;
        }
        let mut others: Vec<TypeId> = self.receivers(target).into_iter().flatten().collect();
        if !others.contains(&t) {
            return;
        }
        others.retain(|k| *k != t);
        path.retain_mut(|c| {
            if c.item != Item::Owner(x.owner) {
                return true;
            }
            let kinds = c.kinds.take().unwrap_or_else(|| others.clone());
            let kinds: Vec<TypeId> = kinds.into_iter().filter(|k| *k != t).collect();
            let still = !kinds.is_empty();
            c.kinds = Some(kinds);
            still
        });
    }
}
