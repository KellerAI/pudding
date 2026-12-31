//! Who may issue a policy (D41): one test for grants and prohibitions, on every active pair of an actor
//! and a destination that the rule covers.
//!
//! This is about being heard at all. Opening a private gate and lending storage take more, see
//! [`Authority::contribution`]. What a rule covers here is what the design has now, so another
//! declaration or inclusion can change the answer.

use super::*;

impl<'m> Authority<'m> {
    /// An actor and a target that the rule covers although its issuer has no say over them: it controls
    /// neither, and does not compose both. `composed` are the models that the issuer brings together.
    pub(crate) fn unrelated(&self, p: &'m Policy, composed: &BTreeSet<OwnerId>) -> Option<(String, String)> {
        if p.dormant || p.scope == PolicyScope::File {
            return None;
        }
        // What `blocks tree` restricts is the method's own doing.
        let Subject::Selector(subject) = &p.subject else { return None };
        let f = Frame::of(p);
        let mut covered = false;
        for actor in self.actors() {
            for &target in &self.targets(p.verb) {
                let a = Action::new(actor, p.verb, target);
                let Some(tests) = self.pair_tests(subject, &p.target, &a, &f) else { continue };
                let fits = |part, k: &Option<TypeId>| self.holds_on(&tests, part, *k) != Some(false);
                let mut on: Vec<_> = self.runs_on(actor);
                on.retain(|k| fits(Part::Actor, k));
                let of = self.selected_receivers(&tests, target);
                covered |= !on.is_empty() && !of.is_empty();
                if let Some(speaks) = self.speaks_for_itself(p, &a) {
                    match (speaks, of.first()) {
                        (false, Some(k)) if !on.is_empty() => {
                            return Some((self.actor_path(actor), self.used_on(target, *k)));
                        }
                        _ => continue,
                    }
                }
                let whose = |declared: Option<OwnerId>, k: &Option<TypeId>| -> Vec<OwnerId> {
                    declared.into_iter().chain(k.and_then(|k| self.scope_of(k))).collect()
                };
                let mine = |end: &[OwnerId]| end.iter().any(|o| self.controlled_by(*o, p.issuer));
                let brought =
                    |end: &[OwnerId]| end.iter().any(|o| composed.iter().any(|model| self.m.is_within(*o, *model)));
                let left: Vec<_> = on.iter().map(|k| whose(self.written_in(actor), k)).collect();
                for k in &of {
                    let right = whose(self.declared_in(target), k);
                    let fine = |left: &Vec<OwnerId>| mine(left) || mine(&right) || brought(left) && brought(&right);
                    if !left.iter().all(fine) {
                        return Some((self.actor_path(actor), self.used_on(target, *k)));
                    }
                }
            }
        }
        let related = || match p.scope {
            // Only its own name is about the method. `self` and its owner are about the others there as
            // well, over whom it has no say, and it has no part in what the model composes (answer 12).
            PolicyScope::Method(slot) => [&subject.pattern, &p.target.pattern]
                .iter()
                .any(|x| matches!(&x.kind, PatternKind::Method { slot: named, .. } if *named == slot)),
            PolicyScope::Effect(e) => {
                matches!(&p.target.pattern.kind, PatternKind::Effect { effect, .. } if *effect == e)
            }
            _ => self.names_related(p, subject, composed),
        };
        if covered || related() {
            return None;
        }
        Some((self.m.selector_text(subject), self.m.selector_text(&p.target)))
    }

    /// Whether a rule in the body of a method or an effect is about that one. `None` for other rules.
    fn speaks_for_itself(&self, p: &Policy, a: &Action) -> Option<bool> {
        // A method that inherits the body has the rule as well.
        let has = |id: MethodId| {
            let x = self.m.method(id);
            PolicyScope::Method(x.slot) == p.scope && x.contract.policies.iter().any(|q| q.id == p.id)
        };
        match p.scope {
            PolicyScope::Method(_) => Some(
                matches!(a.actor, Actor::Method(id) if has(id)) || matches!(a.target, Target::Method(id) if has(id)),
            ),
            PolicyScope::Effect(e) => Some(a.target == Target::Effect(e)),
            _ => None,
        }
    }

    pub(super) fn declared_in(&self, t: Target) -> Option<OwnerId> {
        match t {
            Target::Relation(r) => Some(self.m.relation(r).owner),
            Target::Effect(e) => Some(self.m.effect(e).owner),
            Target::Method(id) => Some(self.m.method(id).declared_by),
            Target::Unknown(o) => Some(o),
            Target::New(t) => self.scope_of(t),
        }
    }

    /// Lexically inside, or a descendant of the entity.
    fn controlled_by(&self, o: OwnerId, issuer: OwnerId) -> bool {
        self.m.is_within(o, issuer)
            || matches!((self.m.owner(o).kind, self.m.owner(issuer).kind),
                (OwnerKind::Entity(a), OwnerKind::Entity(b)) if self.m.is_subtype(a, b))
    }

    fn names_related(&self, p: &Policy, subject: &Selector, composed: &BTreeSet<OwnerId>) -> bool {
        let named = |x: &Pattern| -> Option<OwnerId> {
            let of = |ty: &Ty| match ty {
                Ty::Named(t) => self.scope_of(*t),
                _ => None,
            };
            match &x.kind {
                PatternKind::Owner(o) | PatternKind::Members(o) => Some(x.role.unwrap_or(*o)),
                PatternKind::Receiver(v) => of(&self.m.var(*v).ty),
                PatternKind::ReceiverMembers(e) => of(&e.ty),
                PatternKind::Method { slot, within, receiver, .. } => within
                    .and_then(|t| self.scope_of(t))
                    .or_else(|| receiver.as_ref().and_then(|e| of(&e.ty)))
                    .or(Some(self.m.slot(*slot).owner)),
                PatternKind::Effect { effect, .. } => Some(self.m.effect(*effect).owner),
                _ => None,
            }
        };
        let ends = [named(&subject.pattern), named(&p.target.pattern)];
        ends.iter().flatten().any(|o| self.controlled_by(*o, p.issuer))
            || ends.iter().all(|o| o.is_some_and(|o| composed.iter().any(|model| self.m.is_within(o, *model))))
    }

    /// Whom the owner admits anyway, though the grant does not name them, if the grant adds nothing: at
    /// every gate, all that it covers is covered by being declared there (decision 9).
    /// `None` if it adds something, or may once more is known. Blocks, other grants and what actors
    /// really do have no part in this.
    pub fn redundant(&self, p: &'m Policy) -> Option<Vec<Actor>> {
        let covers_all = p.kind == PolicyKind::Permits && !p.dormant && p.unreachable.is_empty();
        if !covers_all {
            return None;
        }
        let Subject::Selector(subject) = &p.subject else { return None };
        let f = Frame::of(p);
        let (mut contributes, mut others) = (false, vec![]);
        for target in self.targets(p.verb) {
            let Some(tests) = self.covers_target(p, target) else { continue };
            let here = self.ways_to(target, &tests).iter().any(|c| c.access != Access::Open && self.opens(p, c));
            if here && self.names_undeclared_heirs(p, subject, target) {
                return None;
            }
            for actor in self.actors() {
                let a = Action::new(actor, p.verb, target);
                let pair = self.pair_tests(subject, &p.target, &a, &f);
                let met = pair.as_ref().unwrap_or(&tests);
                let closed = self.crossings(&a).iter().any(|c| self.is_met(c, met));
                let admitted = !closed;
                if pair.is_some() {
                    if !admitted || !here && actor == Actor::External {
                        return None;
                    }
                    contributes |= here;
                } else if admitted && here && self.home(actor).is_some() && !others.contains(&actor) {
                    others.push(actor);
                }
            }
        }
        contributes.then_some(others)
    }

    /// Whether the subject names methods that an undeclared heir adds. They are declared elsewhere, so
    /// nothing admits them by default, unlike undeclared methods of the parent that the heir inherits.
    fn names_undeclared_heirs(&self, p: &Policy, subject: &Selector, target: Target) -> bool {
        // An heir declared outside a model is no member of it, and one inside is local there.
        let model = |o: &OwnerId| !matches!(self.m.owner(*o).kind, OwnerKind::Entity(_));
        if matches!(&subject.pattern.kind, PatternKind::Owner(o) | PatternKind::Members(o) if model(o)) {
            return false;
        }
        self.m.types.iter().filter(|t| self.has_unknown_descendants(t.id)).any(|t| {
            let Some(scope) = self.scope_of(t.id).filter(|o| !self.has_sealed_methods(*o)) else { return false };
            let a = Action::new(Actor::Unknown(scope), p.verb, target);
            let tests = self.pair_tests(subject, &p.target, &a, &Frame::of(p));
            tests.is_some_and(|tests| self.holds_on(&tests, Part::Actor, Some(t.id)) != Some(false))
        })
    }

    /// The rules that the test is for, each once.
    pub fn issued(&self) -> impl Iterator<Item = &'m Policy> + '_ {
        self.rules.iter().copied()
    }
}
