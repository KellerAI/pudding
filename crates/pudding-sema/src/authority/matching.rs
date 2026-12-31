//! Which actions a pattern selects, as tests on the parts of the action.
//!
//! Patterns are interpreted from their form, not from [`Matches`]: the expansion there ignores
//! arguments, receivers and withdrawn seals.

use super::decision::{all_in, mentions, test_vars};
use super::*;

/// `None`: the pattern cannot select the action. No tests: it selects it always.
type Tests = Option<Vec<Test>>;

/// What the variables of a rule stand for.
#[derive(Clone, Default)]
pub(super) struct Frame<'a> {
    pub source: &'a str,
    /// Live values quantified by the rule: `self` and a state's parameters.
    pub binders: &'a [VarId],
    /// Variables that already have a meaning in the action.
    pub given: Vec<(VarId, Part)>,
    pub condition: Option<&'a Expr>,
    /// `self` names the whole entity, so its static methods and attributes belong to it.
    pub whole: bool,
    pub at_entry: bool,
    /// The condition is asked of the object that is introduced.
    pub newborn: bool,
    pub during: Option<SlotId>,
    /// The rule permits or blocks. `self` can then tie two objects together.
    pub policy: bool,
    /// The undeclared methods that act, or that are called, are the static ones.
    pub static_actor: bool,
    pub static_target: bool,
}

impl<'a> Frame<'a> {
    fn is_static(&self, slot: Part) -> bool {
        match slot {
            Part::Actor | Part::ActorArg(_) => self.static_actor,
            Part::Arg(_) => self.static_target,
        }
    }

    /// What the names in a rule stand for, its condition aside.
    pub fn of(p: &'a Policy) -> Frame<'a> {
        Frame { binders: &p.binders, whole: p.scope == PolicyScope::Entity, policy: true, ..Frame::default() }
    }
}

struct PartType<'s> {
    ty: &'s Ty,
    /// The value is a direct instance of the type, or an unknown descendant.
    exact: bool,
}

/// What a name stands for: an entity family or a model, and the role that is written if it is bound.
type Group = (OwnerId, Option<OwnerId>);

impl<'m> Authority<'m> {
    fn part_type(&self, a: &Action, slot: Part) -> Option<PartType<'_>> {
        let m = self.m;
        let of = |v: &VarId, exact| PartType { ty: &m.var(*v).ty, exact };
        match (slot, a.actor, a.target) {
            (Part::Actor, Actor::Method(id), _) => match &m.method(id).receiver {
                Receiver::Instance(v) => Some(of(v, true)),
                _ => None,
            },
            (Part::Actor, Actor::Unknown(o), _) => Some(PartType { ty: self.owner_type(o)?, exact: false }),
            (Part::ActorArg(i), Actor::Method(id), _) => m.method(id).params.get(i).map(|p| of(p, false)),
            (Part::Actor | Part::ActorArg(_), ..) => None,
            (Part::Arg(i), _, Target::Relation(r)) => {
                m.relation(r).params.get(i).map(|ty| PartType { ty, exact: false })
            }
            (Part::Arg(i), _, Target::Effect(e)) => m.effect(e).params.get(i).map(|p| of(p, false)),
            (Part::Arg(0), _, Target::New(t)) => Some(PartType { ty: &self.terms[t.index()], exact: true }),
            (Part::Arg(0), _, Target::Unknown(o)) => Some(PartType { ty: self.owner_type(o)?, exact: false }),
            (Part::Arg(i), _, Target::Method(id)) => {
                let x = m.method(id);
                match (&x.receiver, i) {
                    (Receiver::Instance(v), 0) => Some(of(v, true)),
                    (Receiver::Instance(_), _) => x.params.get(i - 1).map(|p| of(p, false)),
                    _ => x.params.get(i).map(|p| of(p, false)),
                }
            }
            _ => None,
        }
    }

    fn owner_type(&self, o: OwnerId) -> Option<&Ty> {
        match self.m.owner(o).kind {
            OwnerKind::Entity(t) => Some(&self.terms[t.index()]),
            _ => None,
        }
    }

    /// The method is effective for the type.
    fn is_of(&self, id: MethodId, t: TypeId) -> bool {
        match self.is_instance(id) {
            true => self.m.method(id).ty.is_some_and(|x| self.m.is_subtype(x, t)),
            false => self.is_static_of(id, t),
        }
    }

    /// Tests that the value in `slot` belongs to `wanted`.
    fn in_type(&self, a: &Action, slot: Part, wanted: TypeId) -> Tests {
        let own = self.part_type(a, slot)?;
        let Ty::Named(t) = own.ty else { return None };
        if self.m.is_subtype(*t, wanted) {
            return Some(vec![]);
        }
        (!own.exact && self.m.is_subtype(wanted, *t)).then(|| vec![Test::HasType(slot, wanted)])
    }

    /// Tests that the value in `slot` equals `e`.
    fn equals(&self, a: &Action, slot: Part, e: &Expr) -> Tests {
        let mut tests = match e.ty {
            Ty::Named(t) => self.in_type(a, slot, t)?,
            _ => {
                self.part_type(a, slot)?;
                vec![]
            }
        };
        tests.push(Test::Is(slot, e.clone()));
        Some(tests)
    }

    fn arguments(&self, a: &Action, patterns: &[Arg], slot: impl Fn(usize) -> Part) -> Tests {
        let mut out = vec![];
        for (i, p) in patterns.iter().enumerate() {
            if let Arg::Is(e) = p {
                out.extend(self.equals(a, slot(i), e)?);
            }
        }
        Some(out)
    }

    fn receiver_expr(&self, v: VarId, span: pudding_util::Span) -> Expr {
        Expr { kind: ExprKind::Var(v), ty: self.m.var(v).ty.clone(), flags: Flags::default(), span }
    }

    /// Methods of an entity family or lexical scope.
    fn method_in_group(&self, a: &Action, id: MethodId, slot: Part, of: Group, f: &Frame) -> Tests {
        let x = self.m.method(id);
        match self.m.owner(of.0).kind {
            OwnerKind::Entity(t) if matches!(x.receiver, Receiver::Instance(_)) => self.in_type(a, slot, t),
            OwnerKind::Entity(t) => self.is_static_of(id, t).then(Vec::new),
            _ if self.within_group(self.declared_by(id, a.overrides[usize::from(slot != Part::Actor)]), of) => {
                Some(vec![])
            }
            // Without a receiver the first argument is only an argument.
            _ if matches!(x.receiver, Receiver::Instance(_)) => self.on_objects_in(a, slot, of, f),
            _ => None,
        }
    }

    /// Lexically in the model. If that implements the model that is written, what lies in this one counts as
    /// well: a bound role keeps its own members (D98).
    fn within_group(&self, x: OwnerId, (o, role): Group) -> bool {
        self.m.is_within(x, o) || self.m.role_model(role).is_some_and(|r| self.m.is_within(x, r))
    }

    /// Tests that the object in `slot` is of a type in this model. What a model contains is what is declared
    /// there and what can be done on its objects, wherever that is declared (D95).
    fn on_objects_in(&self, a: &Action, slot: Part, of: Group, f: &Frame) -> Tests {
        if f.is_static(slot) {
            return None;
        }
        let inside = |t: TypeId| self.scope_of(t).is_some_and(|s| self.within_group(s, of));
        let own = self.part_type(a, slot)?;
        match own.ty {
            Ty::Named(t) if own.exact => inside(*t).then(Vec::new),
            Ty::Named(t) => self.of_kind_in(a, slot, *t, &inside),
            _ => None,
        }
    }

    /// A static method belongs to the type, or is one that the type inherits. That is one method,
    /// whichever type it is called through.
    fn is_static_of(&self, id: MethodId, t: TypeId) -> bool {
        let x = self.m.method(id);
        let of = |x: &Method| x.ty.is_some_and(|x| self.m.is_subtype(x, t));
        let mut same = self.m.slot(x.slot).implementations.iter().map(|i| self.m.method(*i));
        of(x) || same.any(|y| y.declaration == x.declaration && of(y))
    }

    /// The undeclared static methods of an entity belong to a type that inherits them too, as to the entity
    /// and its ancestors.
    fn unlisted_static(&self, of: OwnerId, t: TypeId) -> Tests {
        let OwnerKind::Entity(own) = self.m.owner(of).kind else { return None };
        let related = self.m.is_subtype(own, t) || self.m.is_subtype(t, own);
        related.then(Vec::new)
    }

    fn unknown_in_group(&self, a: &Action, of: OwnerId, slot: Part, group: Group, f: &Frame) -> Tests {
        match (self.m.owner(group.0).kind, self.m.owner(of).kind) {
            (OwnerKind::Entity(t), OwnerKind::Entity(_)) if f.is_static(slot) => self.unlisted_static(of, t),
            (OwnerKind::Entity(t), OwnerKind::Entity(_)) => self.in_type(a, slot, t),
            (OwnerKind::Entity(_), _) => None,
            _ if self.within_group(of, group) => Some(vec![]),
            _ => self.on_objects_in(a, slot, group, f),
        }
    }

    pub(super) fn actor_tests(&self, p: &Pattern, a: &Action, f: &Frame) -> Tests {
        let m = self.m;
        let on = |e: &Expr, whole: bool| match a.actor {
            Actor::Method(id) => match m.method(id).receiver {
                Receiver::Instance(_) => self.equals(a, Part::Actor, e),
                Receiver::Static if whole => self.static_of(id, e),
                _ => None,
            },
            Actor::Unknown(of) if f.static_actor => match e.ty {
                Ty::Named(t) if whole => self.unlisted_static(of, t),
                _ => None,
            },
            Actor::Unknown(_) => self.equals(a, Part::Actor, e),
            Actor::External => None,
        };
        match &p.kind {
            PatternKind::Any => Some(vec![]),
            PatternKind::Environment => (a.actor == Actor::External).then(Vec::new),
            PatternKind::Receiver(v) => on(&self.receiver_expr(*v, p.span), f.whole),
            PatternKind::ReceiverMembers(e) => on(e, false),
            PatternKind::Owner(o) | PatternKind::Members(o) => match a.actor {
                Actor::Method(id) => self.method_in_group(a, id, Part::Actor, (*o, p.role), f),
                Actor::Unknown(of) => self.unknown_in_group(a, of, Part::Actor, (*o, p.role), f),
                Actor::External => None,
            },
            PatternKind::Method { slot, within, receiver, args } => {
                let Actor::Method(id) = a.actor else { return None };
                self.named_method(
                    a,
                    id,
                    (*slot, *within),
                    receiver.as_ref(),
                    args.as_deref(),
                    Part::Actor,
                    Part::ActorArg,
                )
            }
            _ => None,
        }
    }

    /// A static member matches `self` when that names the entity as a whole.
    fn static_of(&self, id: MethodId, e: &Expr) -> Tests {
        match &e.ty {
            Ty::Named(t) if self.is_static_of(id, *t) => Some(vec![]),
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn named_method(
        &self,
        a: &Action,
        id: MethodId,
        (slot, within): (SlotId, Option<TypeId>),
        receiver: Option<&Expr>,
        args: Option<&[Arg]>,
        own: Part,
        arg: impl Fn(usize) -> Part,
    ) -> Tests {
        let x = self.m.method(id);
        if x.slot != slot || within.is_some_and(|w| !self.is_of(id, w)) {
            return None;
        }
        let mut out = match receiver {
            Some(e) if matches!(x.receiver, Receiver::Instance(_)) => self.equals(a, own, e)?,
            Some(e) => self.static_of(id, e)?,
            None => vec![],
        };
        out.extend(self.arguments(a, args.unwrap_or(&[]), arg)?);
        Some(out)
    }

    pub(super) fn target_tests(&self, p: &Pattern, a: &Action, f: &Frame) -> Tests {
        let m = self.m;
        if let PatternKind::Any = p.kind {
            return Some(vec![]);
        }
        match a.target {
            Target::Method(id) => {
                let x = m.method(id);
                let instance = matches!(x.receiver, Receiver::Instance(_));
                match &p.kind {
                    PatternKind::Receiver(v) if instance => {
                        self.equals(a, Part::Arg(0), &self.receiver_expr(*v, p.span))
                    }
                    PatternKind::Receiver(v) if f.whole => self.static_of(id, &self.receiver_expr(*v, p.span)),
                    PatternKind::ReceiverMembers(e) if instance => self.equals(a, Part::Arg(0), e),
                    PatternKind::Owner(o) | PatternKind::Members(o) => {
                        self.method_in_group(a, id, Part::Arg(0), (*o, p.role), f)
                    }
                    PatternKind::Method { slot, within, receiver, args } => {
                        let arg = |i| Part::Arg(i + usize::from(instance));
                        self.named_method(
                            a,
                            id,
                            (*slot, *within),
                            receiver.as_ref(),
                            args.as_deref(),
                            Part::Arg(0),
                            arg,
                        )
                    }
                    _ => None,
                }
            }
            Target::Unknown(of) => match &p.kind {
                PatternKind::Receiver(v) if f.static_target => match m.var(*v).ty {
                    Ty::Named(t) if f.whole => self.unlisted_static(of, t),
                    _ => None,
                },
                PatternKind::ReceiverMembers(_) if f.static_target => None,
                PatternKind::Receiver(v) => self.equals(a, Part::Arg(0), &self.receiver_expr(*v, p.span)),
                PatternKind::ReceiverMembers(e) => self.equals(a, Part::Arg(0), e),
                PatternKind::Owner(o) | PatternKind::Members(o) => {
                    self.unknown_in_group(a, of, Part::Arg(0), (*o, p.role), f)
                }
                _ => None,
            },
            Target::Relation(id) => self.relation_tests(p, a, id),
            // An object to come is of the pattern's type; it is no particular live object.
            Target::New(t) => match &p.kind {
                PatternKind::Receiver(v) => matches!(m.var(*v).ty, Ty::Named(w) if m.is_subtype(t, w)).then(Vec::new),
                PatternKind::Owner(o) | PatternKind::Members(o) => match m.owner(*o).kind {
                    OwnerKind::Entity(w) => m.is_subtype(t, w),
                    _ => self.within_group(m.entity(t)?.scope, (*o, p.role)),
                }
                .then(Vec::new),
                _ => None,
            },
            Target::Effect(id) => match &p.kind {
                PatternKind::Effect { effect, args } if *effect == id => {
                    self.arguments(a, args.as_deref().unwrap_or(&[]), Part::Arg)
                }
                PatternKind::Owner(o) | PatternKind::Members(o) => {
                    self.within_group(m.effect(id).owner, (*o, p.role)).then(Vec::new)
                }
                _ => None,
            },
        }
    }

    /// Only frames and inventories of changes select a relation, and they name it.
    fn relation_tests(&self, p: &Pattern, a: &Action, id: RelId) -> Tests {
        let m = self.m;
        let r = m.relation(id);
        let PatternKind::Relation { relation, within, args } = &p.kind else { return None };
        if *relation != id && !self.realizes(id, *relation) {
            return None;
        }
        // What is static in an ancestor is one cell that descendants share.
        let shares = |t: TypeId| match m.owner(r.owner).kind {
            OwnerKind::Entity(o) => m.is_subtype(o, t) || m.is_subtype(t, o) && m.realization(id, t) == id,
            _ => false,
        };
        let mut out = match (within, r.scope) {
            (None, _) => vec![],
            (Some(t), RelationScope::Instance | RelationScope::Participant) => self.in_type(a, Part::Arg(0), *t)?,
            (Some(t), _) => shares(*t).then(Vec::new)?,
        };
        out.extend(self.arguments(a, args, Part::Arg)?);
        Some(out)
    }

    /// `relation` realizes the abstract relation `slot`.
    pub(super) fn realizes(&self, relation: RelId, slot: RelId) -> bool {
        let mut entities = self.m.types.iter().filter_map(|t| self.m.entity(t.id));
        entities.any(|e| e.realizations.contains(&(slot, relation)))
    }

    pub(super) fn selector_tests(&self, s: &Selector, tests: impl Fn(&Pattern) -> Tests) -> Tests {
        let mut out = tests(&s.pattern)?;
        for e in &s.except {
            match tests(e) {
                None => {}
                Some(inner) if inner.is_empty() => return None,
                // Whatever is selected is excepted: `self except self.a` leaves nothing of `a`.
                Some(inner) if all_in(&inner, &out) => return None,
                Some(inner) => out.push(Test::Not(inner)),
            }
        }
        Some(out)
    }

    /// In an entity's rule `self` ties two objects together. Where it stands for one end only, in an
    /// `except`, it ties nothing and names the entity (answer 10): `(* except self) creates Box` leaves
    /// out every box, not only those that are not some other box.
    fn untied(&self, tests: Vec<Test>, f: &Frame) -> Tests {
        if !f.policy || !f.whole || f.condition.is_some() {
            return Some(tests);
        }
        let is = |t: &Test, v: &VarId| matches!(t, Test::Is(_, Expr { kind: ExprKind::Var(x), .. }) if x == v);
        let alone: Vec<VarId> = f.binders.iter().copied().filter(|v| !tests.iter().any(|t| is(t, v))).collect();
        let mut out = vec![];
        for t in tests {
            let Test::Not(mut inner) = t else {
                out.push(t);
                continue;
            };
            inner.retain(|t| !alone.iter().any(|v| is(t, v)));
            if inner.is_empty() {
                return None;
            }
            out.push(Test::Not(inner));
        }
        Some(out)
    }

    /// The tests by which the target of a rule selects this one, on some receiver at least.
    pub(super) fn covers_target(&self, p: &Policy, target: Target) -> Tests {
        let a = Action::new(Actor::External, p.verb, target);
        let tests = self.selector_tests(&p.target, |x| self.target_tests(x, &a, &Frame::of(p)))?;
        (!self.selected_receivers(&tests, target).is_empty()).then_some(tests)
    }

    /// Whether the target of a rule selects undeclared static methods as well.
    pub(super) fn covers_static(&self, p: &Policy, target: Target) -> bool {
        let a = Action::new(Actor::External, p.verb, target);
        let f = Frame { static_target: true, ..Frame::of(p) };
        self.selector_tests(&p.target, |x| self.target_tests(x, &a, &f)).is_some()
    }

    /// The tests by which a subject and a target select an action, conditions of the rule aside.
    pub(super) fn pair_tests(&self, subject: &Selector, target: &Selector, a: &Action, f: &Frame) -> Tests {
        let mut out = self.selector_tests(subject, |p| self.actor_tests(p, a, f))?;
        out.extend(self.selector_tests(target, |p| self.target_tests(p, a, f))?);
        self.untied(out, f)
    }

    /// When a rule with this subject and target applies to the action.
    pub(super) fn applies(&self, subject: &Subject, target: &Selector, a: &Action, f: Frame) -> Decision {
        let select = |f: &Frame| -> Tests {
            let mut out = match subject {
                Subject::Tree => vec![],
                Subject::Selector(s) => self.selector_tests(s, |p| self.actor_tests(p, a, f))?,
            };
            out.extend(self.selector_tests(target, |p| self.target_tests(p, a, f))?);
            self.untied(out, f)
        };
        self.either(a, f, &select, &|tests, f| self.settle_target(tests, target, a, f))
    }

    /// Undeclared methods with and without a receiver are one actor here, but a pattern does not mean the
    /// same for them: `self` ties an object to an object, and what has none to nothing (answer 10). Being a
    /// member of a model by way of the object is nothing for what has none either.
    fn either<'f>(
        &self,
        a: &Action,
        f: Frame<'f>,
        select: &dyn Fn(&Frame<'f>) -> Tests,
        settle: &dyn Fn(Vec<Test>, Frame<'f>) -> Decision,
    ) -> Decision {
        let entity = |o: Option<OwnerId>| {
            o.and_then(|o| match self.m.owner(o).kind {
                OwnerKind::Entity(t) => Some(t),
                _ => None,
            })
        };
        let actor = entity(if let Actor::Unknown(o) = a.actor { Some(o) } else { None });
        let callee = entity(if let Target::Unknown(o) = a.target { Some(o) } else { None });
        let ends = [(Part::Actor, actor), (Part::Arg(0), callee)];
        let choices = |end: Option<TypeId>| if end.is_some() { &[false, true][..] } else { &[false][..] };
        let mut cases = vec![];
        for &x in choices(actor) {
            for &y in choices(callee) {
                let tests = select(&Frame { static_actor: x, static_target: y, ..f.clone() });
                let rule = tests.as_ref().map_or(Decision::Never, |t| settle(t.clone(), f.clone()));
                cases.push(([x, y], tests, format!("{rule:?}")));
            }
        }
        // An end at which it makes no difference is not mentioned.
        let matters = [0, 1].map(|end| {
            cases.iter().any(|(at, _, rule)| {
                cases.iter().any(|(other, _, r)| at[1 - end] == other[1 - end] && at[end] != other[end] && r != rule)
            })
        });
        let used = cases.into_iter().filter(|(at, ..)| (0..2).all(|end| matters[end] || !at[end]));
        Decision::any(used.map(|(at, tests, _)| {
            let Some(mut tests) = tests else { return Decision::Never };
            for (end, (part, t)) in ends.into_iter().enumerate() {
                let Some(t) = t.filter(|_| matters[end]) else { continue };
                let has = Test::HasType(part, t);
                // Another type of the object says already that there is one.
                match at[end] {
                    true => tests.push(Test::Not(vec![has])),
                    false if tests.iter().any(|x| matches!(x, Test::HasType(p, _) if *p == part)) => {}
                    false => tests.push(has),
                }
            }
            settle(tests, f.clone())
        }))
    }

    fn settle_target(&self, tests: Vec<Test>, target: &Selector, a: &Action, mut f: Frame) -> Decision {
        // `creates self` in a state suite speaks of the newcomer. A rule that ties it to the actor as well is
        // rejected (D96).
        if let (PatternKind::Receiver(v), Target::New(_), Some(_)) = (&target.pattern.kind, a.target, f.condition) {
            f.given.push((*v, Part::Arg(0)));
            f.newborn = true;
        }
        self.close(tests, f)
    }

    /// When a single pattern selects the target of the action.
    pub(super) fn selects(&self, p: &Pattern, a: &Action, f: Frame) -> Decision {
        self.either(a, f, &|f| self.target_tests(p, a, f), &|tests, f| self.close(tests, f))
    }

    /// When an inventory row covers the action.
    pub(super) fn covers_row(&self, r: &InventoryRow, a: &Action, f: Frame) -> Decision {
        let select = |f: &Frame| {
            let mut tests = self.actor_tests(&r.actor, a, f)?;
            tests.extend(self.target_tests(&r.target, a, f)?);
            Some(tests)
        };
        self.either(a, f, &select, &|tests, f| self.close(tests, f))
    }

    /// Solve equations for the rule's variables and quantify what is left.
    pub(super) fn close(&self, tests: Vec<Test>, f: Frame) -> Decision {
        let mut bindings = f.given;
        let mut open = vec![];
        for t in tests {
            if let Test::Is(slot, Expr { kind: ExprKind::Var(v), .. }) = &t {
                match bindings.iter().find(|b| b.0 == *v) {
                    Some((_, s)) if s == slot => continue,
                    None if f.binders.contains(v) => {
                        bindings.push((*v, *slot));
                        continue;
                    }
                    _ => {}
                }
            }
            open.push(t);
        }
        open.extend(f.condition.map(|c| Test::Holds(c.clone())));
        open.extend(f.during.map(Test::During));
        if open.is_empty() {
            return Decision::Always;
        }
        let mut used = vec![];
        test_vars(&open, &mut used);
        let mut inner = vec![];
        bound_inside(&open, &mut inner);
        bindings.retain(|b| used.contains(&b.0));
        let free = used.into_iter().filter(|v| !inner.contains(v) && !bindings.iter().any(|b| b.0 == *v)).collect();
        Decision::When(Cond::Match(Match {
            source: f.source.to_string(),
            bindings,
            free,
            tests: open,
            at_entry: f.at_entry,
            newborn: f.newborn,
        }))
    }

    /// The variables of a target pattern, to see whether a rule mentions parameters.
    pub(super) fn pattern_vars(p: &Pattern, out: &mut Vec<VarId>) {
        p.for_each_expr(&mut |e| mentions(e, out));
        if let PatternKind::Receiver(v) = p.kind {
            out.push(v);
        }
    }
}

/// Variables bound by quantifiers within the tests.
fn bound_inside(tests: &[Test], out: &mut Vec<VarId>) {
    for t in tests {
        match t {
            Test::Is(_, e) | Test::Holds(e) => e.walk(&mut |e| match &e.kind {
                ExprKind::Quantified(_, v, _) | ExprKind::Collect { element: v, .. } => out.push(*v),
                ExprKind::ForStep { step, .. } => out.push(*step),
                ExprKind::ForEvent { event, payload, .. } => {
                    out.push(*event);
                    out.extend(payload)
                }
                ExprKind::ForMethod { method, .. } => out.push(*method),
                _ => {}
            }),
            Test::Not(inner) => bound_inside(inner, out),
            Test::HasType(..) | Test::During(_) => {}
        }
    }
}
