//! Who may do what: gates, grants, blocks, ownership, and the inventories that bound behavior.
//!
//! [`Authority`] answers questions about *direct* actions: an [`Actor`] performs a [`Verb`] on a
//! [`Target`]. Three answers are kept apart.
//!
//! - [`Authority::admitted`]: policy lets it happen. No block applies, and every crossed gate admits
//!   it. A change of a fact is no matter of policy (D72): it takes an action of the fact's owner, see
//!   [`Authority::may_change`].
//! - [`Authority::listed`]: every inventory of such actions has a row for it. Inventories neither
//!   grant nor revoke.
//! - [`Authority::bounded`]: the acting method's own `only` and `never` clauses leave room for it.
//!
//! [`Authority::possible`] is their conjunction. Answers are symbolic, see [`Decision`]. What an
//! actor can cause through others is in [`Authority::reach`].
//!
//! # Actors
//!
//! Besides declared methods there are the unknown methods of each owner whose method list is not
//! sealed, and actors outside the model. Unknown methods count as declared by their owner. They
//! match wildcards and groups, never a name. The actors outside the model match wildcards and
//! `environment`.

mod check;
mod decision;
mod future;
mod issuer;
mod kinds;
mod matching;
mod query;
mod reach;
mod restrict;
mod warn;

pub use check::{Arm, Finding, Obstacle};
pub use decision::{Cond, Decision, Match, Part, Site, Test};
pub use query::{DirectActor, Link, Route, Routes};
pub use reach::{CallEdge, Direct, Pin, Place, PlaceKind};
pub(crate) use warn::Selected;
pub use warn::{Closed, ConditionWrite};

use crate::core::*;
use matching::Frame;
use pudding_util::profile;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::{Arc, Mutex, OnceLock};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Actor {
    /// An effective method, running on an object of exactly [`Method::ty`]. The entry of a type
    /// with unknown descendants stands for those too.
    Method(MethodId),
    /// Any undeclared method of this owner, static or not. Heirs have it as well.
    Unknown(OwnerId),
    /// Anything outside the model.
    External,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Target {
    /// For `changes`. An abstract relation stands for how unknown descendants, or an unknown model,
    /// realize it.
    Relation(RelId),
    /// For `creates`: a direct instance of the type. An abstract type stands for its unknown
    /// descendants.
    New(TypeId),
    /// For `invokes`: the method that runs after dispatch.
    Method(MethodId),
    /// For `invokes`: an undeclared method of this owner.
    Unknown(OwnerId),
    /// For `generates`.
    Effect(EffectId),
}

/// What to leave out of the model.
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// Withdraw every method seal, descendant seal and direct-action inventory.
    pub open_inventories: bool,
    /// Ids of withdrawn policy rules, inventories, seals, and method frames and bounds.
    pub without: BTreeSet<String>,
    /// Let everyone change what an undeclared heir may put in the place of an abstract attribute. Who may
    /// is up to that heir. To see whether an answer depends on it, never to show or replay such a change.
    pub futures: bool,
    /// Let an undeclared implementation of an abstract method call what its own heir may override or
    /// declare as well, although the gate that is known would stop it. For proofs, which have to cover
    /// every implementation. A witness may not rest on it, because the body that is known would not run.
    pub overrides: bool,
    /// Leave out the entities that stand for undeclared heirs somewhere else than beside their parent. For
    /// advice about what the source says.
    pub declared: bool,
}

impl Options {
    /// The same for a proof, which has to hold whatever an undeclared implementation may do.
    pub fn for_proofs(self) -> Options {
        Options { overrides: true, ..self }
    }
}

/// The policies of one model under some [`Options`].
pub struct Authority<'m> {
    m: &'m Model,
    options: Options,
    /// Rules with a subject. `blocks tree` stays with its method.
    rules: Vec<&'m Policy>,
    /// The type of each entity's objects, by [`TypeId`].
    terms: Vec<Ty>,
    tables: Arc<Tables>,
    /// The kinds of places to know about; all without it.
    about: Option<Arc<BTreeSet<PlaceKind>>>,
}

/// What is found out about the policies of one model under one set of [`Options`]. It is the same for
/// everyone who asks, so it can be shared.
#[derive(Default)]
pub struct Tables {
    reach: OnceLock<reach::Table>,
    /// Answers of [`Authority::possible`]. A proof asks for the same ones over and over.
    possible: Mutex<HashMap<(Actor, Verb, Target), Decision>>,
    /// For each owner whether its list of methods is complete.
    sealed: OnceLock<Vec<bool>>,
    targets: Mutex<HashMap<Verb, Vec<Target>>>,
}

#[derive(Clone, Copy, Debug)]
struct Action {
    actor: Actor,
    verb: Verb,
    target: Target,
    /// The actor, and the action that is called, are overrides by the undeclared heir on whose objects
    /// they run. See [`Authority::readings`].
    overrides: [bool; 2],
}

impl Action {
    fn new(actor: Actor, verb: Verb, target: Target) -> Action {
        Action { actor, verb, target, overrides: [false; 2] }
    }
}

/// A protected boundary between an actor and a target.
#[derive(Clone, Debug)]
struct Crossing {
    item: Item,
    access: Access,
    /// The declaration that the boundary belongs to, for members the direct owner.
    owner: OwnerId,
    /// The target's own boundary rather than that of a scope around it.
    own: bool,
    /// It lies on the way only for receivers of these kinds. `None`: always.
    kinds: Option<Vec<TypeId>>,
}

/// A rule that matters for an action, and when it applies.
#[derive(Clone, Debug)]
pub struct RuleUse {
    pub id: String,
    pub when: Decision,
}

/// One closed boundary on the way to the target. It admits if any grant applies.
#[derive(Clone, Debug)]
pub struct GateUse {
    pub item: Item,
    pub access: Access,
    pub grants: Vec<RuleUse>,
    /// Whether the action crosses it at all. That can depend on the receiver, since the scopes around
    /// the receiver's type count as well as those around the declaration.
    pub needed: Decision,
}

impl GateUse {
    pub fn admits(&self) -> Decision {
        match &self.needed {
            Decision::Always => any(&self.grants),
            // Open wherever it is in the way.
            needed if self.grants.iter().any(|g| needed.implies(&g.when)) => Decision::Always,
            needed => Decision::any([any(&self.grants), needed.clone().not()]),
        }
    }
}

/// Whether the actor is one through which the fact can change, for `changes`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ownership {
    /// The verb is not `changes`.
    NotNeeded,
    /// Stable, derived, or announced without a definition.
    Fixed,
    /// An action of the owner of the relation.
    Owner,
    /// Not one, so it can only invoke one.
    Foreign,
}

/// The answer to [`Authority::admitted`] with its reasons.
#[derive(Clone, Debug)]
pub struct Admission {
    pub decision: Decision,
    /// Guarded and private boundaries that the action crosses, outermost first.
    pub gates: Vec<GateUse>,
    pub blocks: Vec<RuleUse>,
    pub ownership: Ownership,
}

fn any(rules: &[RuleUse]) -> Decision {
    Decision::any(rules.iter().map(|r| r.when.clone()))
}

impl<'m> Authority<'m> {
    pub fn new(m: &'m Model) -> Authority<'m> {
        Authority::with(m, Options::default())
    }

    pub fn with(m: &'m Model, options: Options) -> Authority<'m> {
        Authority::sharing(m, options, Arc::default())
    }

    /// With tables that are new or belong to an authority of the same model with the same options.
    pub fn sharing(m: &'m Model, options: Options, tables: Arc<Tables>) -> Authority<'m> {
        Authority::make(m, options, tables, None)
    }

    /// Only direct actions on places of these kinds are listed, and so [`Authority::reach`] and the
    /// like show no others. Whether one kind is reached does not depend on any other, so what is left
    /// is the same as without this. Decisions about single actions cover everything.
    pub fn about(m: &'m Model, options: Options, kinds: Arc<BTreeSet<PlaceKind>>) -> Authority<'m> {
        Authority::make(m, options, Arc::default(), Some(kinds))
    }

    fn make(
        m: &'m Model,
        options: Options,
        tables: Arc<Tables>,
        about: Option<Arc<BTreeSet<PlaceKind>>>,
    ) -> Authority<'m> {
        let _phase = profile::span("authority: rules");
        // An inherited method repeats the policies in its body.
        let mut seen: HashSet<(&str, &str)> = HashSet::new();
        let in_methods = m.methods.iter().flat_map(|x| &x.contract.policies);
        let rules = m.policies.iter().chain(in_methods).filter(|p| !p.dormant && !options.without.contains(&p.id));
        let rules =
            rules.filter(|p| matches!(p.subject, Subject::Selector(_)) && seen.insert((&p.id, &p.text))).collect();
        let terms = m.types.iter().map(|t| Ty::Named(t.id)).collect();
        profile::made("authorities", (options.open_inventories, &options.without), 1);
        Authority { m, options, rules, terms, tables, about }
    }

    pub fn model(&self) -> &'m Model {
        self.m
    }
    pub fn options(&self) -> &Options {
        &self.options
    }

    fn enabled(&self, id: &str) -> bool {
        !self.options.without.contains(id)
    }

    // ---- Closure ----

    fn seal_holds(&self, s: &Seal) -> bool {
        !(self.options.open_inventories && s.kind.is_inventory()) && self.enabled(&s.id)
    }

    /// The owner, or an ancestor whose seal binds it, has a complete method list.
    pub fn has_sealed_methods(&self, o: OwnerId) -> bool {
        self.tables.sealed.get_or_init(|| self.m.owners.iter().map(|o| self.is_sealed(o.id)).collect())[o.index()]
    }

    fn is_sealed(&self, o: OwnerId) -> bool {
        let covers = |by: OwnerId| match (self.m.owner(o).kind, self.m.owner(by).kind) {
            (OwnerKind::Entity(a), OwnerKind::Entity(b)) => self.m.is_subtype(a, b),
            _ => o == by,
        };
        self.m
            .seals
            .iter()
            .any(|s| matches!(s.kind, SealKind::Methods { owner, .. } if covers(owner)) && self.seal_holds(s))
    }

    /// The family may have descendants that the design does not declare. Core's own flag and
    /// [`Covers`] assume that all seals hold.
    pub fn has_unknown_descendants(&self, t: TypeId) -> bool {
        let Some(e) = self.m.entity(t).filter(|e| !(e.is_undeclared && self.options.declared)) else { return false };
        if e.unknown_descendants {
            return true;
        }
        let sealed = |s: &Seal| s.kind.family().is_some_and(|family| self.m.is_subtype(t, family));
        !self.m.seals.iter().any(|s| sealed(s) && self.seal_holds(s))
    }

    /// Whether a method entry can run at all: some object has its exact type, or it is static.
    pub fn is_runnable(&self, id: MethodId) -> bool {
        let x = self.m.method(id);
        if self.is_undeclared(x.ty) && !x.ty.is_some_and(|t| self.has_unknown_descendants(t)) {
            return false;
        }
        match (x.receiver, x.ty.and_then(|t| Some((t, self.m.entity(t)?)))) {
            (Receiver::Instance(_), Some((t, e))) => !e.is_abstract || self.has_unknown_descendants(t),
            (Receiver::Static, _) => !x.is_abstract,
            // An abstract model method counts until a bound model realizes it.
            _ => !x.is_abstract || self.m.slot(x.slot).implementations.iter().all(|i| self.m.method(*i).is_abstract),
        }
    }

    fn unknown_owners(&self) -> impl Iterator<Item = OwnerId> + '_ {
        let open = self.m.owners.iter().filter(|o| match o.kind {
            OwnerKind::File => false,
            OwnerKind::Model => true,
            OwnerKind::Entity(t) => {
                self.m.entity(t).is_some_and(|e| !e.is_finite && (!e.is_undeclared || self.has_unknown_descendants(t)))
            }
        });
        open.filter(|o| o.active && !self.has_sealed_methods(o.id)).map(|o| o.id)
    }

    /// All actors: methods, then unknown methods, then external actors.
    pub fn actors(&self) -> Vec<Actor> {
        let methods = self.m.methods.iter().map(|x| x.id).filter(|x| self.is_runnable(*x)).map(Actor::Method);
        methods.chain(self.unknown_owners().map(Actor::Unknown)).chain([Actor::External]).collect()
    }

    /// Everything a verb can act on. Views from `given … all` are local names, not targets.
    pub fn targets(&self, verb: Verb) -> Vec<Target> {
        let known = |t: &Tables| t.targets.lock().unwrap_or_else(|e| e.into_inner()).get(&verb).cloned();
        known(&self.tables).unwrap_or_else(|| {
            let found = self.find_targets(verb);
            self.tables.targets.lock().unwrap_or_else(|e| e.into_inner()).insert(verb, found.clone());
            found
        })
    }

    fn find_targets(&self, verb: Verb) -> Vec<Target> {
        let m = self.m;
        match verb {
            Verb::Changes => {
                let relations = m.relations.iter().filter(|r| self.is_changeable(r.id));
                relations
                    .filter(|r| !matches!(r.definition, Definition::Abstract) || self.is_unrealized(r.id))
                    .map(|r| Target::Relation(r.id))
                    .collect()
            }
            Verb::Creates => {
                let ordinary = m.types.iter().filter(|t| {
                    m.entity(t.id)
                        .is_some_and(|e| !e.is_finite && (!e.is_abstract || self.has_unknown_descendants(t.id)))
                });
                ordinary.map(|t| Target::New(t.id)).collect()
            }
            Verb::Invokes => {
                let methods = m.methods.iter().map(|x| x.id).filter(|x| self.is_runnable(*x)).map(Target::Method);
                methods.chain(self.unknown_owners().map(Target::Unknown)).collect()
            }
            Verb::Generates => m.effects.iter().map(|e| Target::Effect(e.id)).collect(),
        }
    }

    /// Some receiver may have an unknown realization of an abstract relation.
    fn is_unrealized(&self, r: RelId) -> bool {
        match self.m.owner(self.m.relation(r).owner).kind {
            OwnerKind::Entity(t) => {
                let mut heirs = self.m.types.iter().filter(|x| self.m.is_subtype(x.id, t));
                heirs.any(|x| self.has_unknown_descendants(x.id) && self.m.realization(r, x.id) == r)
            }
            _ => true,
        }
    }

    /// It has tuples of its own that may change, or stands for a relation that may.
    pub fn is_changeable(&self, r: RelId) -> bool {
        let r = self.m.relation(r);
        r.mutable && !matches!(r.definition, Definition::Derived(_))
    }

    // ---- Admission ----

    /// The lexical scope that contains the actor. For what nobody has declared yet there is none to name,
    /// see [`Authority::around`].
    fn home(&self, a: Actor) -> Option<OwnerId> {
        match a {
            _ if self.to_come(a).is_some() => None,
            Actor::Method(id) => Some(self.m.method(id).declared_by),
            Actor::Unknown(o) => Some(o),
            Actor::External => None,
        }
    }

    /// All boundaries around the target, outermost first, its own included. Files have none, and nor do
    /// facts (D72).
    fn path_to(&self, t: Target) -> Vec<Crossing> {
        self.path_as(t, false)
    }

    /// The same, for an override of the target in the place of what the type inherits.
    fn path_as(&self, t: Target, is_override: bool) -> Vec<Crossing> {
        let m = self.m;
        let (first, own) = match t {
            Target::Relation(_) => return vec![],
            Target::Method(id) => {
                let x = m.method(id);
                // The heir that overrides it has a say over the gate on its own method and may let in
                // anybody. So nothing is known to be kept out.
                let own = is_override || x.is_to_come && self.is_undeclared(x.ty);
                (self.declared_by(id, is_override), (!own).then_some((Item::Slot(x.slot), x.access)))
            }
            Target::Effect(e) => (m.effect(e).owner, Some((Item::Effect(e), m.effect(e).access))),
            Target::Unknown(o) => (o, None),
            Target::New(t) => (m.entity(t).expect("only entities are created").scope, None),
        };
        let mut out: Vec<Crossing> = own
            .map(|(item, access)| Crossing { item, access, owner: first, own: true, kinds: None })
            .into_iter()
            .collect();
        let mut at = Some(first);
        while let Some(o) = at {
            let own = matches!(t, Target::New(_)) && o == first;
            if m.owner(o).kind != OwnerKind::File {
                out.push(Crossing { item: Item::Owner(o), access: m.owner(o).access, owner: o, own, kinds: None });
            }
            at = m.owner(o).parent;
        }
        self.around_receivers(t, &mut out);
        out.reverse();
        out
    }

    /// Add the boundaries around the type of the receiver that do not contain the declaration, each
    /// once, innermost first.
    fn around_receivers(&self, t: Target, out: &mut Vec<Crossing>) {
        if matches!(t, Target::New(_) | Target::Effect(_)) {
            return;
        }
        let m = self.m;
        let all = self.receivers(t);
        let mut found: Vec<(OwnerId, Vec<TypeId>)> = vec![];
        for k in all.iter().flatten() {
            let mut at = self.scope_of(*k);
            while let Some(o) = at.filter(|o| m.owner(*o).kind != OwnerKind::File) {
                if !out.iter().any(|c| c.item == Item::Owner(o)) {
                    match found.iter_mut().find(|f| f.0 == o) {
                        Some(f) => f.1.push(*k),
                        None => found.push((o, vec![*k])),
                    }
                }
                at = m.owner(o).parent;
            }
        }
        out.extend(found.into_iter().map(|(o, kinds)| Crossing {
            item: Item::Owner(o),
            access: m.owner(o).access,
            owner: o,
            own: false,
            kinds: (kinds.len() < all.len()).then_some(kinds),
        }));
    }

    /// Whether the action crosses a boundary that lies on its way for some receivers.
    fn needed(&self, a: &Action, c: &Crossing) -> Decision {
        let Some(kinds) = &c.kinds else { return Decision::Always };
        let family = match a.target {
            Target::Unknown(o) => match self.m.owner(o).kind {
                OwnerKind::Entity(t) => Some(t),
                _ => None,
            },
            _ => None,
        };
        let Some(family) = family else { return Decision::Always };
        let tests = self.of_kind_in(a, Part::Arg(0), family, &|k| kinds.contains(&k));
        tests.map_or(Decision::Never, |tests| self.close(tests, Frame::default()))
    }

    /// A relation that a type or role only announces. It has no tuples of its own: whoever realizes it
    /// has these, and their actions change them.
    pub fn is_announced(&self, r: RelId) -> bool {
        matches!(self.m.relation(r).definition, Definition::Abstract)
    }

    /// Whether the actor is one of the actions through which the independent facts of this relation
    /// change (D74), declared or not. Nobody else changes them, whatever the policies say, and they never
    /// change by themselves. This is the only place that says who is.
    ///
    /// The scope that declares the action counts, whatever object it runs on: the entity or model that
    /// declares the relation, or a descendant of that entity (D80). Where the relation takes the place of
    /// an abstract one, those of the abstract one count as well.
    pub fn may_change(&self, a: Actor, r: RelId) -> bool {
        if self.is_announced(r) {
            return self.options.futures;
        }
        let Some(by) = self.kin(a).filter(|_| self.is_changeable(r)) else { return false };
        let theirs = |r: RelId| self.extends(by, self.m.relation(r).owner);
        theirs(r) || self.announced_as(r).into_iter().any(theirs)
    }

    /// The scope is the other one, or an entity that descends from it. What is declared in the first has the
    /// second one's members as its own (D80).
    pub(super) fn extends(&self, inner: OwnerId, outer: OwnerId) -> bool {
        inner == outer
            || matches!((self.m.owner(inner).kind, self.m.owner(outer).kind),
                (OwnerKind::Entity(a), OwnerKind::Entity(b)) if self.m.is_subtype(a, b))
    }

    /// The abstract relations in whose place this one stands.
    fn announced_as(&self, r: RelId) -> Vec<RelId> {
        let m = self.m;
        let own = m.owner(m.relation(r).owner);
        let name = |r: RelId| m.relation(r).path.rsplit('.').next().unwrap_or_default();
        match own.kind {
            OwnerKind::Entity(_) => {
                let all = m.types.iter().filter_map(|t| m.entity(t.id)).flat_map(|e| &e.realizations);
                all.filter(|(_, by)| *by == r).map(|(slot, _)| *slot).collect()
            }
            OwnerKind::Model => {
                let roles: Vec<&str> =
                    m.roles.iter().filter(|c| c.implementation == own.path).map(|c| c.role.as_str()).collect();
                let abstracts = m.relations.iter().filter(|s| matches!(s.definition, Definition::Abstract));
                let fits = |s: &&Relation| {
                    let by = m.owner(s.owner);
                    by.kind == OwnerKind::Model && roles.contains(&by.path.as_str()) && name(s.id) == name(r)
                };
                abstracts.filter(fits).map(|s| s.id).collect()
            }
            OwnerKind::File => vec![],
        }
    }

    /// Whose own declarations, unknown and nested ones included, a boundary lets through (D43). A file
    /// is no such scope. Being let through gives no right to let others through.
    fn trusted_scope(&self, c: &Crossing) -> Option<OwnerId> {
        let around = match c.item {
            Item::Owner(o) => self.m.owner(o).parent?,
            Item::Slot(_) | Item::Effect(_) => c.owner,
        };
        (self.m.owner(around).kind != OwnerKind::File).then_some(around)
    }

    /// The boundary lets the actor through because it is declared in a descendant of what lies behind it, and
    /// not because it is declared there itself (D80).
    fn passes_as_heir(&self, actor: Actor, t: Target, c: &Crossing) -> bool {
        let scopes = self.trusted_scope(c).into_iter().chain(match c.item {
            Item::Owner(o) => Some(o),
            _ => None,
        });
        let (home, kin) = (self.around(actor), self.kin(actor).filter(|_| !matches!(t, Target::New(_))));
        let mut by_descent = false;
        for scope in scopes {
            if home.is_some_and(|h| self.m.is_within(h, scope)) {
                return false;
            }
            by_descent |= kin.is_some_and(|k| self.extends(k, scope));
        }
        by_descent
    }

    /// Boundaries on the path that need a grant: those that do not contain the actor or trust its home.
    fn crossings(&self, a: &Action) -> Vec<Crossing> {
        let kin = |a: &Action| match a.actor {
            Actor::Method(id) if a.overrides[0] => Some(self.m.method(id).owner),
            _ => self.kin(a.actor),
        };
        let home = if a.overrides[0] { kin(a) } else { self.around(a.actor) };
        let inside = |scope: OwnerId| home.is_some_and(|h| self.m.is_within(h, scope));
        // A descendant has what its ancestors declare as its own, with the gates on it (D80). Introducing an
        // object of the ancestor is not using a member of it.
        let member = !matches!(a.target, Target::New(_));
        let by = kin(a).filter(|_| member);
        let inherits = |scope: OwnerId| by.is_some_and(|by| self.extends(by, scope));
        // An undeclared implementation can only run beneath another one, which has a gate of its own.
        let apart = self.to_come(a.actor).is_some() && !self.options.overrides;
        let contains = |c: &Crossing| match (c.item, a.actor, a.target) {
            _ if self.trusted_scope(c).is_some_and(|o| inside(o) || inherits(o)) => true,
            (Item::Owner(o), ..) => inside(o) || inherits(o),
            // A method is inside its own boundary.
            (Item::Slot(_), Actor::Method(x), Target::Method(y)) if !apart => {
                self.m.method(x).declaration == self.m.method(y).declaration
            }
            _ => false,
        };
        let mut path = self.path_as(a.target, a.overrides[1]);
        path.retain(|c| c.access != Access::Open && !contains(c));
        self.leave_own(a, &mut path);
        path
    }

    /// Whether a grant is addressed to this gate, by an issuer that may open it.
    fn opens(&self, p: &Policy, c: &Crossing) -> bool {
        // A container answers for its own gate, wherever the target lies in it. Being allowed to grant
        // access to the target gives no such control over the gates between (decision 1).
        let controls = match c.item {
            Item::Effect(e) => p.scope == PolicyScope::Effect(e),
            _ => p.issuer == c.owner && speaks_for_owner(p),
        };
        let addressed = match p.gate {
            None => false,
            Some(Gate::Declared(slot, by)) => c.item == Item::Slot(slot) && c.owner == by,
            Some(Gate::Path(named)) => c.own || named == Some(c.item) || controls,
            Some(Gate::At(item)) if item == c.item => true,
            Some(Gate::At(_)) => false,
        };
        addressed && (c.access != Access::Private || controls)
    }

    fn rule_applies(&self, p: &'m Policy, a: &Action) -> Decision {
        if p.verb != a.verb {
            return Decision::Never;
        }
        let mut f = Frame {
            source: &p.id,
            binders: &p.binders,
            condition: p.condition.as_ref(),
            whole: p.scope == PolicyScope::Entity,
            policy: true,
            ..Frame::default()
        };
        // Parameters have values only during an invocation.
        if let PolicyScope::Method(slot) = p.scope {
            let mut vars = vec![];
            if let Subject::Selector(s) = &p.subject {
                std::iter::once(&s.pattern).chain(&s.except).for_each(|p| Self::pattern_vars(p, &mut vars));
            }
            std::iter::once(&p.target.pattern).chain(&p.target.except).for_each(|p| Self::pattern_vars(p, &mut vars));
            if vars.iter().any(|v| self.m.var(*v).role == VarRole::Param) {
                f.at_entry = true;
                match a.actor {
                    Actor::Method(id) if self.m.method(id).slot == slot => {
                        f.given = self.invocation(slot, &p.id, &p.binders)
                    }
                    _ => f.during = Some(slot),
                }
            }
        }
        self.applies(&p.subject, &p.target, a, f)
    }

    /// The receiver and parameters of the method entry that a rule in a body was taken from.
    fn invocation(&self, slot: SlotId, rule: &str, binders: &[VarId]) -> Vec<(VarId, Part)> {
        let entries = self.m.slot(slot).implementations.iter().map(|i| self.m.method(*i));
        let own = |x: &&Method| x.contract.policies.iter().any(|p| p.id == rule && p.binders == binders);
        entries.filter(own).flat_map(own_values).collect()
    }

    /// Whether policy admits the action.
    pub fn admitted(&self, actor: Actor, verb: Verb, target: Target) -> Decision {
        self.admission(actor, verb, target).decision
    }

    /// Where the method is declared, or its override by the undeclared heir on whose objects it runs.
    fn declared_by(&self, id: MethodId, is_override: bool) -> OwnerId {
        let x = self.m.method(id);
        if is_override {
            x.owner
        } else {
            x.declared_by
        }
    }

    /// The type stands for entities that nobody has declared.
    fn is_undeclared(&self, t: Option<TypeId>) -> bool {
        t.and_then(|t| self.m.entity(t)).is_some_and(|e| e.is_undeclared)
    }

    /// An action as it is declared and, for proofs, with overrides by undeclared heirs at either end. Such a
    /// method keeps the contract, but it lies with the heir: other gates are in front of it and let it
    /// through, and it is a member of other models. An heir beside its parent, with no entity of its own
    /// here, gets nothing by overriding that the inherited method has not.
    fn readings(&self, actor: Actor, verb: Verb, target: Target) -> Vec<Action> {
        let own = Action::new(actor, verb, target);
        let method = |id: MethodId| {
            let x = self.m.method(id);
            self.options.overrides && self.is_undeclared(x.ty) && !x.is_to_come && self.is_instance(id)
        };
        let acts = matches!(actor, Actor::Method(id) if method(id));
        let runs = matches!(target, Target::Method(id) if method(id));
        let mut out = vec![own];
        out.extend(acts.then_some(Action { overrides: [true, false], ..own }));
        out.extend(runs.then_some(Action { overrides: [false, true], ..own }));
        out.extend((acts && runs).then_some(Action { overrides: [true, true], ..own }));
        out
    }

    /// [`Authority::admitted`] with the gates, grants and blocks that decide it.
    pub fn admission(&self, actor: Actor, verb: Verb, target: Target) -> Admission {
        let mut all = self.readings(actor, verb, target).into_iter().map(|a| self.admission_of(&a));
        let mut out = all.next().expect("the action as declared");
        out.decision = Decision::any(std::iter::once(out.decision).chain(all.map(|x| x.decision)));
        out
    }

    fn admission_of(&self, a: &Action) -> Admission {
        let Action { actor, verb, target, .. } = *a;
        let used = |p: &&'m Policy| {
            let when = self.rule_applies(p, a);
            (!when.is_never()).then(|| RuleUse { id: p.id.clone(), when })
        };
        let of = |kind| self.rules.iter().copied().filter(move |p| p.kind == kind);
        let mut blocks: Vec<RuleUse> = of(PolicyKind::Blocks).filter_map(|p| used(&p)).collect();
        if let Actor::Method(id) = actor {
            blocks.extend(self.tree_blocks(id).filter_map(|p| {
                let given = own_values(self.m.method(id));
                let f = Frame { source: &p.id, given, at_entry: true, policy: true, ..Frame::default() };
                let when = if p.verb == verb { self.applies(&p.subject, &p.target, a, f) } else { Decision::Never };
                (!when.is_never()).then(|| RuleUse { id: p.id.clone(), when })
            }));
        }
        let gates: Vec<GateUse> = self
            .crossings(a)
            .iter()
            .map(|c| GateUse {
                item: c.item,
                access: c.access,
                needed: self.needed(a, c),
                grants: of(PolicyKind::Permits).filter(|p| self.opens(p, c)).filter_map(|p| used(&p)).collect(),
            })
            .collect();
        let ownership = match (verb, target) {
            (Verb::Changes, Target::Relation(r)) if self.may_change(actor, r) => Ownership::Owner,
            (Verb::Changes, Target::Relation(r)) if self.is_announced(r) || !self.is_changeable(r) => Ownership::Fixed,
            (Verb::Changes, Target::Relation(_)) => Ownership::Foreign,
            _ => Ownership::NotNeeded,
        };
        let local = match ownership {
            Ownership::NotNeeded | Ownership::Owner => Decision::Always,
            Ownership::Fixed | Ownership::Foreign => Decision::Never,
        };
        let admits = gates.iter().map(GateUse::admits);
        let decision = self.settled(a, Decision::all(admits.chain([local, any(&blocks).not()])));
        Admission { decision, gates, blocks, ownership }
    }

    /// What a grant contributes to, leaving out who uses it, blocks, and other grants that do the same.
    pub fn contribution(&self, p: &'m Policy) -> Contribution {
        let mut opens = BTreeSet::new();
        for target in self.targets(p.verb) {
            if p.kind != PolicyKind::Permits || p.dormant {
                continue;
            }
            let Some(tests) = self.covers_target(p, target) else { continue };
            for c in self.ways_to(target, &tests).iter().filter(|c| c.access != Access::Open && self.opens(p, c)) {
                // An override has a gate of its own.
                opens.insert(match target {
                    Target::Method(id) if c.own => self.m.method(id).declaration.clone(),
                    _ => self.m.item_path(c.item).to_string(),
                });
            }
        }
        Contribution { opens: opens.into_iter().collect() }
    }

    /// The boundaries around the target on the receivers that the tests leave.
    fn ways_to(&self, t: Target, tests: &[Test]) -> Vec<Crossing> {
        let mut path = self.path_to(t);
        path.retain(|c| self.is_met(c, tests));
        path
    }

    fn is_met(&self, c: &Crossing, tests: &[Test]) -> bool {
        let on = |k: &TypeId| self.holds_on(tests, Part::Arg(0), Some(*k)) != Some(false);
        c.kinds.as_ref().is_none_or(|kinds| kinds.iter().any(on))
    }

    /// `blocks tree` rules in a method's body.
    pub fn tree_blocks(&self, id: MethodId) -> impl Iterator<Item = &'m Policy> + '_ {
        let all = self.m.method(id).contract.policies.iter();
        all.filter(|p| matches!(p.subject, Subject::Tree) && !p.dormant && self.enabled(&p.id))
    }

    // ---- Bounds on behavior ----

    /// Whether the inventories allow the action. Those with matching headers intersect.
    pub fn listed(&self, actor: Actor, verb: Verb, target: Target) -> Decision {
        Decision::any(self.readings(actor, verb, target).iter().map(|a| self.listed_of(a)))
    }

    fn listed_of(&self, a: &Action) -> Decision {
        Decision::all(self.inventories(a.verb).map(|i| self.in_inventory(i, a)))
    }

    fn inventories(&self, verb: Verb) -> impl Iterator<Item = &'m Inventory> + '_ {
        let all = self.m.inventories.iter();
        all.filter(move |i| i.verb == verb && !self.options.open_inventories && self.enabled(&i.id))
    }

    /// Outside the header, or covered by some row. The header fixes the meaning of `self`.
    fn in_inventory(&self, i: &Inventory, a: &Action) -> Decision {
        let f = Frame { source: &i.id, binders: &i.binders, whole: true, ..Frame::default() };
        let header = self.selects(&i.target, a, f.clone());
        if header.is_never() {
            return Decision::Always;
        }
        let given = match i.target.kind {
            PatternKind::Receiver(v) | PatternKind::ReceiverMembers(Expr { kind: ExprKind::Var(v), .. }) => {
                vec![(v, Part::Arg(0))]
            }
            PatternKind::Method { receiver: Some(Expr { kind: ExprKind::Var(v), .. }), .. } => vec![(v, Part::Arg(0))],
            PatternKind::Relation { ref args, .. } => match args.first() {
                Some(Arg::Is(Expr { kind: ExprKind::Var(v), .. })) if i.binders.contains(v) => vec![(*v, Part::Arg(0))],
                _ => vec![],
            },
            _ => vec![],
        };
        let rows = i.rows.iter().map(|r| self.covers_row(r, a, Frame { given: given.clone(), ..f.clone() }));
        Decision::any(rows.chain([header.not()]))
    }

    /// Whether the acting method's own clauses `V only …` and `never V …` leave room for the
    /// action. Unknown and external actors have none. Frames are separate, see
    /// [`Authority::frame`].
    pub fn bounded(&self, actor: Actor, verb: Verb, target: Target) -> Decision {
        Decision::any(self.readings(actor, verb, target).iter().map(|a| self.bounded_of(a)))
    }

    fn bounded_of(&self, a: &Action) -> Decision {
        let Actor::Method(id) = a.actor else { return Decision::Always };
        let x = self.m.method(id);
        let clauses = x.contract.bounds.iter().filter(|c| self.enabled(&c.id));
        Decision::all(clauses.map(|c| self.in_bound(c, a, &own_values(x))))
    }

    fn in_bound(&self, c: &Clause<Bound>, a: &Action, given: &[(VarId, Part)]) -> Decision {
        let selected = |list: &[Pattern]| {
            Decision::any(list.iter().map(|p| {
                self.selects(p, a, Frame { source: &c.id, given: given.to_vec(), at_entry: true, ..Frame::default() })
            }))
        };
        let same = |v: ContractVerb| {
            matches!((v, a.verb), (ContractVerb::Invokes, Verb::Invokes) | (ContractVerb::Generates, Verb::Generates))
        };
        match &c.body {
            Bound::Only { verb, allowed, among } if same(*verb) => {
                let outside = if among.is_empty() { Decision::Never } else { selected(among).not() };
                Decision::any([selected(allowed), outside])
            }
            Bound::Never { verb, patterns } if same(*verb) => selected(patterns).not(),
            _ => Decision::Always,
        }
    }

    /// What `by` lets anyone beneath it do: its `blocks tree`, `generates only` and `never
    /// generates`. In the answer [`Part::Actor`] and [`Part::ActorArg`] are the receiver and
    /// parameters of `by`, whoever acts. Its own actions are covered by [`Authority::possible`].
    pub fn beneath(&self, by: MethodId, doer: Actor, verb: Verb, target: Target) -> Decision {
        Decision::any(self.readings(doer, verb, target).iter().map(|a| self.beneath_of(by, a)))
    }

    fn beneath_of(&self, by: MethodId, a: &Action) -> Decision {
        let verb = a.verb;
        let x = self.m.method(by);
        let given = own_values(x);
        let effects = |b: &Bound| {
            matches!(
                b,
                Bound::Only { verb: ContractVerb::Generates, .. } | Bound::Never { verb: ContractVerb::Generates, .. }
            )
        };
        let bounds = x
            .contract
            .bounds
            .iter()
            .filter(|c| self.enabled(&c.id) && effects(&c.body))
            .map(|c| self.in_bound(c, a, &given));
        let blocks = self.tree_blocks(by).filter(|p| p.verb == verb).map(|p| {
            let f = Frame { source: &p.id, given: given.clone(), at_entry: true, policy: true, ..Frame::default() };
            self.applies(&p.subject, &p.target, a, f).not()
        });
        Decision::all(bounds.chain(blocks))
    }

    /// The tests by which a pattern for methods selects an invocation of `callee`, on its receiver
    /// and arguments as [`Part::Arg`]. `None` if it selects none. The variables of the pattern
    /// occur as they are. An unlisted action is one with a receiver, or a static one if `is_static`.
    pub fn selection(&self, p: &Pattern, callee: Target, is_static: bool) -> Option<Vec<Test>> {
        let a = Action::new(Actor::External, Verb::Invokes, callee);
        self.target_tests(p, &a, &Frame { whole: true, static_target: is_static, ..Frame::default() })
    }

    /// Whether the actor may do this directly as far as authority, inventories and its own bounds
    /// go.
    pub fn possible(&self, actor: Actor, verb: Verb, target: Target) -> Decision {
        let key = (actor, verb, target);
        if let Some(d) = self.tables.possible.lock().unwrap_or_else(|e| e.into_inner()).get(&key) {
            return d.clone();
        }
        let of = |a: &Action| self.admission_of(a).decision.and(self.listed_of(a)).and(self.bounded_of(a));
        let d = Decision::any(self.readings(actor, verb, target).iter().map(of));
        self.tables.possible.lock().unwrap_or_else(|e| e.into_inner()).insert(key, d.clone());
        d
    }

    /// Entries that a call may reach after dispatch, unknown descendants included when a
    /// withdrawn seal lets them in.
    pub fn dispatch(&self, c: &Call) -> Vec<MethodId> {
        let mut out = c.candidates.clone();
        if let Some(Ty::Named(t)) = c.receiver.as_ref().map(|r| &r.ty) {
            let entries = self.m.slot(c.slot).implementations.iter();
            let there = |k: TypeId| self.m.is_subtype(k, *t) && self.has_unknown_descendants(k);
            out.extend(entries.filter(|i| self.m.method(**i).ty.is_some_and(there)));
        }
        out.sort();
        out.dedup();
        out
    }

    // ---- Names ----

    pub fn actor_path(&self, a: Actor) -> String {
        match a {
            Actor::Method(id) => self.m.method(id).path.clone(),
            Actor::Unknown(o) => format!("unknown actions of {}", self.m.owner(o).path),
            Actor::External => "external actors".into(),
        }
    }

    pub fn target_path(&self, t: Target) -> String {
        match t {
            Target::Relation(r) => self.m.relation(r).path.clone(),
            Target::New(t) => self.m.ty(t).path.clone(),
            Target::Method(id) => self.m.method(id).path.clone(),
            Target::Unknown(o) => format!("unknown actions of {}", self.m.owner(o).path),
            Target::Effect(e) => self.m.effect(e).path.clone(),
        }
    }
}

/// Rules in a method body speak for nobody else; those of a state speak for its entity.
fn speaks_for_owner(p: &Policy) -> bool {
    matches!(p.scope, PolicyScope::File | PolicyScope::Model | PolicyScope::Entity | PolicyScope::State(_))
}

/// A method's own variables as parts of its actions.
fn own_values(x: &Method) -> Vec<(VarId, Part)> {
    let receiver = match x.receiver {
        Receiver::Instance(v) => Some((v, Part::Actor)),
        _ => None,
    };
    receiver.into_iter().chain(x.params.iter().enumerate().map(|(i, p)| (*p, Part::ActorArg(i)))).collect()
}
