//! The Core model: a flat, resolved, typed description of one selected design.
//!
//! Core is the only input of the verifier, the authority engine, the reference interpreter and
//! `pudding scope`. It holds no source names that still need lookup:
//!
//! - every cross reference is an index ([`TypeId`], [`RelId`], …) into a table of [`Model`];
//! - roles are replaced by the implementation the design selects, clause by clause;
//! - only *active* declarations appear. Inactive lexical containers remain as [`Owner`]s with
//!   `active == false`, because their gates and their place on the path still count;
//! - variables are globally unique ([`VarId`] indexes [`Model::vars`]), so no capture can occur.
//!
//! # Inheritance
//!
//! A parent-typed variable ranges over direct instances, if the parent is concrete, and all
//! descendants. A clause written in a parent holds for every heir. It normally appears once, with
//! a receiver of the parent type. When heirs bind roles differently it appears once per group of
//! heirs, and [`Covers`] says for which exact types each copy speaks.
//!
//! # Methods
//!
//! There is one [`Method`] per entity type (or model) and method name visible on it. An inherited
//! method that is not overridden has its own entry for the heir, with
//! [`Method::declared_by`] still naming the declaring owner, whose authority it keeps (D28).

use pudding_util::{FileId, Span};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub use pudding_syntax::ast::{
    AccessKind, ClaimKind, CompareOp, ContractVerb, PolicyKind, Quantifier, Side, Temporal, Verb,
};

macro_rules! ids {
    ($($(#[$m:meta])* $name:ident;)*) => {$(
        $(#[$m])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name(pub u32);
        impl $name { pub fn index(self) -> usize { self.0 as usize } }
    )*};
}
ids! {
    /// Index into [`Model::owners`].
    OwnerId;
    /// Index into [`Model::types`].
    TypeId;
    /// Index into [`Model::relations`].
    RelId;
    /// Index into [`Model::givens`].
    GivenId;
    /// Index into [`Model::effects`].
    EffectId;
    /// Index into [`Model::slots`].
    SlotId;
    /// Index into [`Model::methods`].
    MethodId;
    /// Index into [`Model::vars`].
    VarId;
}

/// One selected design.
#[derive(Clone, Debug, Default)]
pub struct Model {
    /// The rules of access that it was read under.
    /// Canonical name of the selected root: a model path, or empty for a file root.
    pub root_name: String,
    /// The selected file or model.
    pub root: Option<OwnerId>,
    /// Loaded files by [`FileId`]: path relative to the module root, with `/`.
    pub files: Vec<String>,
    pub owners: Vec<Owner>,
    pub types: Vec<TypeDef>,
    pub relations: Vec<Relation>,
    pub givens: Vec<Given>,
    pub effects: Vec<Effect>,
    pub slots: Vec<Slot>,
    pub methods: Vec<Method>,
    pub vars: Vec<Var>,
    /// Claims at file, model, entity, state and effect scope, and the implicit goals of singular
    /// givens. Method clauses are in [`Method::contract`].
    pub claims: Vec<Claim>,
    /// Policies at file, model, entity, state and effect scope. Policies written in a method are
    /// in [`Contract::policies`].
    pub policies: Vec<Policy>,
    /// `closed * verb target:` blocks.
    pub inventories: Vec<Inventory>,
    /// Declaration seals.
    pub seals: Vec<Seal>,
    /// `checks R without P`.
    pub checks: Vec<Check>,
    /// Every `::` annotation.
    pub annotations: Vec<Annotation>,
    /// Selected implementations. Core is already substituted.
    pub roles: Vec<RoleChoice>,
    /// Which of them, by [`RoleChoice::id`], decide what a claim, clause, policy, inventory or definition is
    /// about. Keyed by its id without `@Heir`, or by the path of a relation.
    pub readings: BTreeMap<String, BTreeSet<String>>,
    /// Undeclared descendants that no design has together: some rule would cover the two without a say
    /// over them.
    pub apart: Vec<(TypeId, TypeId)>,
}

/// A lexical scope that can own declarations and carry a gate.
#[derive(Clone, Debug)]
pub struct Owner {
    pub id: OwnerId,
    /// The enclosing scope; `None` for files.
    pub parent: Option<OwnerId>,
    pub kind: OwnerKind,
    /// Canonical dotted path. Empty for the entry file, `module` for others.
    pub path: String,
    pub access: Access,
    pub file: FileId,
    pub span: Span,
    /// False for a container kept only for its place on the path.
    pub active: bool,
    pub is_abstract: bool,
    /// Index into [`Model::seals`] of the seal that closes this owner's method list, its own or
    /// inherited. Without one the owner also has unknown methods.
    pub method_seal: Option<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OwnerKind {
    File,
    Model,
    Entity(TypeId),
}

/// The gate a declaration puts on the path to itself and its members.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Access {
    #[default]
    Open,
    Guarded,
    Private,
}

#[derive(Clone, Debug)]
pub struct TypeDef {
    pub id: TypeId,
    pub path: String,
    /// The enclosing file or model.
    pub parent_scope: OwnerId,
    pub access: Access,
    pub kind: TypeKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TypeKind {
    Entity(EntityType),
    /// Distinct variants in source order; no population.
    Enum(Vec<String>),
}

#[derive(Clone, Debug)]
pub struct EntityType {
    /// The entity as an owner.
    pub scope: OwnerId,
    /// An abstract type has no direct instances.
    pub is_abstract: bool,
    /// Finite: a concrete type *is* its only participant and has no population.
    pub is_finite: bool,
    pub parent: Option<TypeId>,
    /// It stands for descendants of its parent that nobody has declared, where this one lies (D94). Those
    /// that lie beside the parent and need no telling apart are no type of their own.
    pub is_undeclared: bool,
    /// All concrete types of the family rooted here, this one included if concrete.
    pub concrete: Vec<TypeId>,
    /// The family may have further descendants that satisfy only its common contract. False with
    /// `closes entity *(T)` on this type or an ancestor, for a final type, or when the root selects a realization.
    pub unknown_descendants: bool,
    /// Finality and the inventories that rule out undeclared descendants, as indices into
    /// [`Model::seals`]. Each is enough.
    pub descendant_seals: Vec<usize>,
    /// The realization chosen for this role at the root.
    pub selected: Option<TypeId>,
    /// For each abstract relation that this type has: the relation that realizes it here.
    /// Complete for concrete types. Methods dispatch through [`Slot::implementations`].
    pub realizations: Vec<(RelId, RelId)>,
}

/// Type of an expression or variable.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Bool,
    /// An entity type (ordinary or finite; the variable ranges over the whole family) or an enum.
    Named(TypeId),
    /// Elements are never sets.
    Set(Box<Ty>),
    /// A method variable.
    Method,
    /// A step variable.
    Step,
    /// An event variable.
    Event(EffectId),
}

/// An attribute, state or `given … all` view: a truth value per tuple and world.
#[derive(Clone, Debug)]
pub struct Relation {
    pub id: RelId,
    pub path: String,
    pub kind: RelationKind,
    /// The entity or model that directly declares it. Its actions change it, and nobody
    /// else does.
    pub owner: OwnerId,
    pub scope: RelationScope,
    /// Parameter types in argument order. For [`RelationScope::Instance`] and
    /// [`RelationScope::Participant`] the first is the receiver.
    pub params: Vec<Ty>,
    /// Marked `~`.
    pub mutable: bool,
    pub definition: Definition,
    /// The truth value depends on a pair of worlds (`old`, `new`, `first`, …), directly or
    /// through other definitions.
    pub two_state: bool,
    /// The truth value describes behavior rather than a world.
    pub behavioral: bool,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelationKind {
    Attribute,
    State,
    /// `given g: all T(x) where P`. The last parameter is `x`; the relation is membership.
    View,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelationScope {
    /// The first argument is the receiver, an ordinary object.
    Instance,
    /// Static attribute of a finite entity: the first argument is the participant.
    Participant,
    /// Static attribute of an ordinary entity: one cell, no receiver.
    Static,
    /// Member of a model: no receiver.
    Model,
}

#[derive(Clone, Debug)]
pub enum Definition {
    /// Stored and unconstrained: an opaque attribute or an independent state. Only these can be
    /// written, and only if mutable. Holds the explanation, if any.
    Primitive(Option<String>),
    /// Equivalent to a formula on live tuples. The cases cover disjoint sets of receiver types
    /// and together every receiver.
    Derived(Vec<Case>),
    /// Realized per concrete type, see [`EntityType::realizations`]. Unknown descendants realize
    /// it in an unknown way. An abstract model relation that no binding realizes stays unknown.
    Abstract,
}

/// A definition for some receivers.
#[derive(Clone, Debug)]
pub struct Case {
    pub covers: Covers,
    /// One variable per parameter, receiver first.
    pub params: Vec<VarId>,
    pub body: Expr,
}

/// The exact receiver types a definition or claim speaks for.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Covers {
    /// Concrete types whose direct instances are covered. Empty without a receiver.
    pub concrete: Vec<TypeId>,
    /// Unknown descendants of the receiver type are covered.
    pub unknown: bool,
    /// Among these only the ones directly below this type: others have a copy of their own.
    pub below: Option<TypeId>,
}

/// `given g: some unique T(x) where P`: the one match. Each has an implicit goal among
/// [`Model::claims`] with id `Owner.g#given`; a read is meaningful only where that goal holds.
#[derive(Clone, Debug)]
pub struct Given {
    pub id: GivenId,
    pub path: String,
    pub owner: OwnerId,
    pub scope: RelationScope,
    pub mutable: bool,
    /// Type of the selected element.
    pub ty: Ty,
    pub cases: Vec<Selection>,
    pub two_state: bool,
    pub behavioral: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Selection {
    pub covers: Covers,
    pub receiver: Option<VarId>,
    pub element: VarId,
    pub filter: Expr,
}

#[derive(Clone, Debug)]
pub struct Effect {
    pub id: EffectId,
    pub path: String,
    /// The enclosing file or model.
    pub owner: OwnerId,
    pub access: Access,
    /// Payload, shared by the claims of the effect suite.
    pub params: Vec<VarId>,
    pub span: Span,
}

/// A method name introduced by one declaration and shared by all its overrides.
#[derive(Clone, Debug)]
pub struct Slot {
    pub id: SlotId,
    /// Path of the first declaration, such as `Door.close`.
    pub path: String,
    /// Owner of the first declaration.
    pub owner: OwnerId,
    pub name: String,
    /// The effective method of every type or model that has this slot. An instance call on a
    /// value of type `T` may reach any entry whose type is concrete and in `T`'s family, or the
    /// entry of `T` itself for an unknown descendant.
    pub implementations: Vec<MethodId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Receiver {
    Instance(VarId),
    /// Static method of an entity.
    Static,
    Model,
}

/// The effective method for one owner and slot.
#[derive(Clone, Debug)]
pub struct Method {
    pub id: MethodId,
    pub slot: SlotId,
    /// `Owner.name`, with the owner it is effective for: `PremiumAccount.suspend`.
    pub path: String,
    /// The type or model it is effective for.
    pub owner: OwnerId,
    pub ty: Option<TypeId>,
    /// Owner of the most derived declaration. Authority is attributed to it.
    pub declared_by: OwnerId,
    /// Path of the most derived declaration. Two entries with the same value run the same method.
    pub declaration: String,
    /// Owners of all merged declarations, the original first.
    pub lineage: Vec<OwnerId>,
    pub receiver: Receiver,
    /// Shared by all merged clauses, whatever names their declarations use.
    pub params: Vec<VarId>,
    pub result: Option<VarId>,
    /// Of the most derived declaration.
    pub access: Access,
    /// No concrete declaration exists for this owner: the entry is a contract, and stands for the
    /// methods of unknown descendants.
    pub is_abstract: bool,
    /// Its body is still to be declared, by an heir or another model, whose authority it will have. The
    /// same as `is_abstract`, except where somebody asks what an implementation could do.
    pub is_to_come: bool,
    /// The conjunction of all merged declarations.
    pub contract: Contract,
    /// For an override: the parent's contract, over the same variables, for refinement.
    pub parent_contract: Option<Box<Contract>>,
    pub span: Span,
}

/// Method clauses by kind, each in source order with inherited clauses first. Everything conjoins.
#[derive(Clone, Debug, Default)]
pub struct Contract {
    /// Entry guards: the action must succeed if any holds. May mention call bindings.
    pub accepts: Vec<Clause<Expr>>,
    /// Entry guards: it must refuse if any holds. Without a guard that holds, both are open.
    pub rejects: Vec<Clause<Expr>>,
    pub ensures: Vec<Clause<Expr>>,
    pub requires: Vec<Clause<Expr>>,
    pub returns: Vec<Clause<ReturnCase>>,
    /// Several frames intersect. None means no frame.
    pub frames: Vec<Clause<Vec<Location>>>,
    pub calls: Vec<Clause<RequiredCall>>,
    pub emissions: Vec<Clause<Emission>>,
    pub bounds: Vec<Clause<Bound>>,
    /// Conditions on every matching attempt.
    pub restrictions: Vec<Clause<Restriction>>,
    /// Policies in the body. `self` is the method's receiver.
    pub policies: Vec<Policy>,
}

/// One method clause with its origin.
#[derive(Clone, Debug)]
pub struct Clause<T> {
    /// `Owner.method#kind[n]`, or `Owner.method.name` for a named claim. The owner is the author's,
    /// so all methods that inherit the clause carry the same id.
    pub id: String,
    pub author: OwnerId,
    /// Canonical text after resolution, without the id. Evidence is matched by it (D23).
    pub text: String,
    /// `:: assumption` text.
    pub assumption: Option<String>,
    pub span: Span,
    pub body: T,
}

/// `returns some x: T where P if Q` or `returns all T(x) where P if Q`.
#[derive(Clone, Debug)]
pub struct ReturnCase {
    /// The result is the set of all matches, rather than one match.
    pub all: bool,
    pub element: VarId,
    /// Over the exit world.
    pub filter: Expr,
    /// Over the entry world and call bindings. `None` always applies.
    pub condition: Option<Expr>,
}

/// A place that a frame allows to change.
#[derive(Clone, Debug)]
pub enum Location {
    /// A mutable primitive or abstract relation. One entry per argument, receiver included.
    Relation { relation: RelId, args: Vec<Arg> },
    /// `new(result)`
    NewResult,
    /// `new T`
    New(TypeId),
}

/// A position in a pattern.
#[derive(Clone, Debug)]
pub enum Arg {
    Any,
    /// Evaluated at entry.
    Is(Expr),
}

/// `[binds x:] invokes [fallible] a.m(…) [while P] [otherwise b.n(…) [while Q]]`
#[derive(Clone, Debug)]
pub struct RequiredCall {
    pub binding: Option<VarId>,
    pub primary: Call,
    pub backup: Option<Call>,
    pub fallible: bool,
    /// Bindings this call needs, so it comes after the calls that make them.
    pub needs: Vec<VarId>,
}

#[derive(Clone, Debug)]
pub struct Call {
    pub slot: SlotId,
    /// `None` for static and model methods.
    pub receiver: Option<Expr>,
    pub args: Vec<Expr>,
    /// Holds immediately before the callee enters. `old` is the caller's entry.
    pub condition: Option<Expr>,
    /// Methods this call may reach after dispatch. Abstract entries stand for unknown types.
    pub candidates: Vec<MethodId>,
}

/// `generates E(…) [while P]`
#[derive(Clone, Debug)]
pub struct Emission {
    pub effect: EffectId,
    pub args: Vec<Expr>,
    pub condition: Option<Expr>,
}

#[derive(Clone, Debug)]
pub enum Bound {
    /// `V only allowed [among scope]`. An empty scope is the whole category. Calls are direct
    /// attempts; effects are attempts anywhere in the synchronous tree.
    Only { verb: ContractVerb, allowed: Vec<Pattern>, among: Vec<Pattern> },
    /// `never V patterns`, over the same ranges.
    Never { verb: ContractVerb, patterns: Vec<Pattern> },
}

/// `V pattern only while P`. Requires no occurrence. Its range is that of a [`Bound`].
#[derive(Clone, Debug)]
pub struct Restriction {
    pub verb: ContractVerb,
    /// Over the entry of the action that states it.
    pub pattern: Pattern,
    /// Holds immediately before each attempt. `old` is the entry of the action that states it.
    pub condition: Expr,
}

// ---- Claims ----

#[derive(Clone, Debug)]
pub struct Claim {
    /// `Owner.name`, `Owner.member#kind[n]` or `Owner.g#given`; followed by `@Heir` when heirs
    /// need different copies. Unique.
    pub id: String,
    /// Without `@Heir`.
    pub declaration: String,
    /// `Requires` is a goal, `Ensures` a constraint.
    pub kind: ClaimKind,
    pub owner: OwnerId,
    pub scope: ClaimScope,
    /// The formula is claimed for every live value of these: the receiver, a state's parameters
    /// or an effect's payload.
    pub binders: Vec<VarId>,
    pub covers: Covers,
    /// The whole claim, including state membership (`member ⇒ P`) and the `if` guard.
    pub formula: Expr,
    pub timing: Timing,
    /// Marked `~`.
    pub mutable: bool,
    pub assumption: Option<String>,
    /// Canonical text after resolution, without the id. Evidence is matched by it (D23).
    pub text: String,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClaimScope {
    File,
    Model,
    /// Per live receiver, which is the only binder.
    Entity,
    /// `static`: once, also for an empty population. Per participant in a finite entity.
    Static,
    /// Per tuple of the state.
    State(RelId),
    /// At every attempt of the effect.
    Effect(EffectId),
    /// Implicit goal of a singular `given`.
    Given(GivenId),
}

/// The boundaries at which a claim is tested.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Timing {
    /// Independent of the world. An entity's holds wherever its receiver lives.
    Stable,
    /// Every committed world.
    World,
    /// Guarded by `first`, possibly along with one-world conditions; otherwise one-world: the start.
    Start,
    /// The same with `new(self)`: committed arrivals.
    Arrival,
    /// The same with `(first or new(self))`.
    StartOrArrival,
    /// Any other claim over consecutive committed worlds.
    Step,
    /// About histories or occurrences. Never an `Ensures`.
    Behavior,
    /// At each attempt of an effect.
    Attempt,
}

// ---- Policy ----

/// One `permits` or `blocks` row.
#[derive(Clone, Debug)]
pub struct Policy {
    /// `Owner#permits[n]`, `Owner#blocks[n]`.
    pub id: String,
    pub kind: PolicyKind,
    /// The entity, model or file that issues it. For rules in a state, method or effect suite,
    /// the owner of that declaration.
    pub issuer: OwnerId,
    pub scope: PolicyScope,
    /// `self` and a state's parameters. The rule applies if some live values fit the action.
    pub binders: Vec<VarId>,
    /// State membership, tested immediately before each action.
    pub condition: Option<Expr>,
    pub subject: Subject,
    pub verb: Verb,
    pub target: Selector,
    /// For `permits`: the gate this grant opens, already checked to accept this issuer. A private
    /// method that an override declares again has a gate of its own: the grant opens only entries
    /// with [`Method::declared_by`] equal to [`Policy::issuer`].
    pub gate: Option<Gate>,
    /// Destinations that a wildcard target names but that this issuer cannot open.
    pub unreachable: Vec<String>,
    /// For `permits`: what the grant contributes to, whoever uses it and whatever blocks it. `None`
    /// under the rules before the access migration.
    pub contribution: Option<Contribution>,
    /// For what is found out about a rule, see [`Review`].
    pub review: Option<Review>,
    /// Names an inactive participant, so it has no effect.
    pub dormant: bool,
    /// `:: assumption` text, of the rule or of its group.
    pub assumption: Option<String>,
    pub text: String,
    pub span: Span,
}

/// Paths, sorted.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Contribution {
    /// Protected boundaries that it opens for some target.
    pub opens: Vec<String>,
}

/// What a rule comes to in the selected design, for its author. Nothing is decided by it. Sorted lines.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Review {
    /// Every destination that the rule covers, with the receiver where that matters.
    pub covers: Vec<String>,
    /// Actors that a repeated `self` ties to the object of the target.
    pub tied: Vec<String>,
    /// Actors that it ties to nothing, since they run on no object.
    pub untied: Vec<String>,
    /// Exceptions that may or may not keep somebody out.
    pub unsure: Vec<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyScope {
    File,
    Model,
    Entity,
    State(RelId),
    Effect(EffectId),
    Method(SlotId),
}

#[derive(Clone, Debug)]
pub enum Subject {
    Selector(Selector),
    /// `blocks tree`: every action in the synchronous tree of the enclosing method.
    Tree,
}

#[derive(Clone, Debug)]
pub struct Selector {
    pub pattern: Pattern,
    pub except: Vec<Pattern>,
}

/// Something with a gate, or a destination of an action.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Item {
    Owner(OwnerId),
    Slot(SlotId),
    Effect(EffectId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    At(Item),
    /// `at` a method: the gate where this owner declares it. An
    /// override has a gate of its own, which this one is not.
    Declared(SlotId, OwnerId),
    /// Without `at`: each destination's own gate, that of the named
    /// declaration or collection, and every gate on the way that is the issuer's own.
    Path(Option<Item>),
}

/// A symbolic, resolved set of actors or destinations.
#[derive(Clone, Debug)]
pub struct Pattern {
    pub kind: PatternKind,
    /// The role that is written, if the design has bound it (D98). `kind` then names the implementation,
    /// which says what is selected. Whose boundary is meant is a question about the role.
    pub role: Option<OwnerId>,
    /// Its expansion in the selected design.
    pub matches: Matches,
    /// Canonical text.
    pub text: String,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum PatternKind {
    /// `*`, including external actors.
    Any,
    /// `environment`: the actors outside the model, and nobody else. Only as an actor (D76).
    Environment,
    /// `self` where it denotes an object. As an actor: any method running on it. As a target of
    /// `creates`: the introduction of an object of its type.
    Receiver(VarId),
    /// A model, namespace or entity by name: everything it lexically owns; for an entity also all
    /// methods of its descendants. As a target of `creates`: objects of that family.
    Owner(OwnerId),
    /// `N.*`: like [`PatternKind::Owner`] but only as a wildcard over members.
    Members(OwnerId),
    /// `x.*`: the instance methods of one object.
    ReceiverMembers(Expr),
    /// A method. `within` restricts the receiver type. No receiver: any object. No arguments: all
    /// argument tuples.
    Method {
        slot: SlotId,
        within: Option<TypeId>,
        receiver: Option<Expr>,
        args: Option<Vec<Arg>>,
    },
    /// A relation with one entry per parameter, receiver included.
    Relation {
        relation: RelId,
        within: Option<TypeId>,
        args: Vec<Arg>,
    },
    Effect {
        effect: EffectId,
        args: Option<Vec<Arg>>,
    },
    /// A bound method variable.
    Variable(VarId),
    /// Names a declaration that is not active in this design.
    Inactive,
}

/// The declarations a pattern covers. Lists are sorted.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Matches {
    pub methods: Vec<MethodId>,
    /// Owners whose unknown methods are covered.
    pub open_owners: Vec<OwnerId>,
    pub relations: Vec<RelId>,
    pub effects: Vec<EffectId>,
    /// Concrete or abstract entity types, as targets of `creates`.
    pub types: Vec<TypeId>,
    /// Actors outside the model are covered.
    pub external: bool,
}

impl Matches {
    /// The union.
    pub fn add(&mut self, other: Matches) {
        fn merge<T: Ord>(all: &mut Vec<T>, more: Vec<T>) {
            all.extend(more);
            all.sort();
            all.dedup();
        }
        merge(&mut self.methods, other.methods);
        merge(&mut self.open_owners, other.open_owners);
        merge(&mut self.relations, other.relations);
        merge(&mut self.effects, other.effects);
        merge(&mut self.types, other.types);
        self.external |= other.external;
    }
}

/// `closed * verb target:`. Bounds behavior; grants and revokes nothing.
#[derive(Clone, Debug)]
pub struct Inventory {
    /// `Owner#closed[n]`
    pub id: String,
    pub owner: OwnerId,
    pub verb: Verb,
    pub binders: Vec<VarId>,
    pub target: Pattern,
    /// Empty: no such action happens at all.
    pub rows: Vec<InventoryRow>,
    /// `:: assumption` text, of the list or else of its first row that has one. What is relied on is that the
    /// list is complete, so a row is no premise of its own.
    pub assumption: Option<String>,
    pub text: String,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct InventoryRow {
    pub actor: Pattern,
    pub target: Pattern,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Seal {
    /// `Owner#closes-actions`, `T#closes-descendants`, `T#final`, `T#uses[C]`
    pub id: String,
    pub kind: SealKind,
    /// Where it is written.
    pub owner: OwnerId,
    /// `:: assumption` text. One that `uses` makes has none (W2002).
    pub assumption: Option<String>,
    pub text: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SealKind {
    Methods {
        owner: OwnerId,
        slots: Vec<SlotId>,
    },
    Descendants {
        family: TypeId,
        concrete: Vec<TypeId>,
    },
    /// `final entity T`: nothing extends T. A property of the type rather than a list of what there is.
    Final {
        family: TypeId,
    },
    /// `uses C as T` for the whole design, or the only choice: it commits to one realization of T (D79).
    Bound {
        family: TypeId,
        by: TypeId,
    },
}

impl Model {
    /// The role if it is a model. Its own members stand beside those of the implementation, whereas an entity
    /// that realizes one has them all as its own.
    pub fn role_model(&self, role: Option<OwnerId>) -> Option<OwnerId> {
        role.filter(|o| !matches!(self.owner(*o).kind, OwnerKind::Entity(_)))
    }

    /// False for what stands for undeclared heirs of a family that has none.
    pub fn is_there(&self, t: TypeId) -> bool {
        self.entity(t).is_none_or(|e| !e.is_undeclared || e.unknown_descendants)
    }

    /// The entry stands for what an heir would have that nobody has declared somewhere else than beside its
    /// parent (D94). Such an heir need not exist, so what it could not do is nothing to complain about.
    pub fn is_of_undeclared(&self, x: &Method) -> bool {
        x.ty.and_then(|t| self.entity(t)).is_some_and(|e| e.is_undeclared)
    }
}

impl SealKind {
    /// The family that has no descendants beyond the declared ones.
    pub fn family(&self) -> Option<TypeId> {
        match self {
            SealKind::Descendants { family, .. } | SealKind::Final { family } | SealKind::Bound { family, .. } => {
                Some(*family)
            }
            SealKind::Methods { .. } => None,
        }
    }

    /// It says what a list contains, so `--open-inventories` withdraws it.
    pub fn is_inventory(&self) -> bool {
        !matches!(self, SealKind::Final { .. } | SealKind::Bound { .. })
    }
}

/// `checks claim without premise`: the claim is proved with the premise and refuted without it.
#[derive(Clone, Debug)]
pub struct Check {
    pub claim: String,
    pub without: String,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Annotation {
    /// Id of the claim, clause, policy, inventory or seal, or the path of the declaration.
    pub target: String,
    /// Canonical text of a claim or clause, otherwise empty.
    pub target_text: String,
    pub kind: AnnotationKind,
    pub file: FileId,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum AnnotationKind {
    Assumption(String),
    Evidence {
        exhaustive: bool,
        check: EvidenceCheck,
    },
    /// Alternatives. On an abstract declaration every realization must meet it; the realizing
    /// declarations are listed in `providers`.
    RequiresEvidence {
        any_of: Vec<EvidenceCheck>,
        providers: Vec<String>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct EvidenceCheck {
    pub kind: pudding_syntax::ast::CheckKind,
    pub args: Vec<pudding_syntax::ast::ValueKind>,
}

/// `role` denotes `implementation` within `scope`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoleChoice {
    /// `Role#uses[Implementation]`
    pub id: String,
    pub scope: OwnerId,
    pub role: String,
    pub implementation: String,
    pub origin: RoleOrigin,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RoleOrigin {
    Uses,
    /// The only compatible implementation of a `requires implementation`.
    Default,
}

// ---- Expressions ----

#[derive(Clone, Debug)]
pub struct Var {
    pub name: String,
    pub ty: Ty,
    pub role: VarRole,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VarRole {
    Receiver,
    Param,
    Result,
    /// Result of a required call.
    Binding,
    /// Bound by a quantifier, selection, set, or as the payload of an event.
    Bound,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: Ty,
    pub flags: Flags,
    pub span: Span,
}

/// Computed after role selection, through all definitions.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Flags {
    /// Free state dependence: the value may differ between worlds. Drives `~`.
    pub state: bool,
    /// Contains an unbound `first`, `new`, `old`, `enters`, `leaves` or `generated`.
    pub two_state: bool,
    /// Contains a temporal prefix, a step, event or method quantifier, or a relational `invokes`.
    pub behavioral: bool,
    /// Contains a temporal prefix or a step or event quantifier.
    pub search: bool,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Bool(bool),
    /// Variant by index.
    Variant(TypeId, usize),
    /// A concrete finite entity as a value.
    Participant(TypeId),
    Var(VarId),
    /// One argument per parameter, receiver first. False if an argument is not live, or is not of
    /// the parameter type of the relation that realizes an abstract one.
    Read(RelId, Vec<Expr>),
    /// The match of a singular given, with its receiver.
    Given(GivenId, Option<Box<Expr>>),
    /// The start of the history.
    First,
    /// No live ordinary object exists.
    Empty,
    /// The family has a live object.
    Exists(TypeId),
    Not(Box<Expr>),
    And(Vec<Expr>),
    Or(Vec<Expr>),
    /// `Implies(condition, consequent)`, written `consequent if condition`.
    Implies(Box<Expr>, Box<Expr>),
    /// Equality of two objects, variants, sets, or truth values. `!=` is `Not(Eq)`.
    Eq(Box<Expr>, Box<Expr>),
    /// `Contains(set, element)`
    Contains(Box<Expr>, Box<Expr>),
    /// The set of matches, from a `given … all` view.
    Collect {
        element: VarId,
        filter: Box<Expr>,
    },
    /// The variable's type is the domain. `for all self` binds a [`VarRole::Receiver`].
    Quantified(Quantifier, VarId, Box<Expr>),
    /// The entry world, or the preceding committed world.
    Old(Box<Expr>),
    /// Live now and not before.
    New(Box<Expr>),
    /// `!old(P) and P`
    Enters(Box<Expr>),
    /// `old(P) and !P`
    Leaves(Box<Expr>),
    /// The incoming step delivered a matching payload. With `local`, below an invocation on that
    /// object (Q15).
    Generated {
        effect: EffectId,
        args: Vec<Expr>,
        local: Option<Box<Expr>>,
    },
    Temporal(Temporal, Box<Expr>),
    /// `for … step e of pattern`. Never `Unique`.
    ForStep {
        quantifier: Quantifier,
        step: VarId,
        pattern: Box<Pattern>,
        body: Box<Expr>,
    },
    /// `for … event e of E(payload)`. Never `Unique`.
    ForEvent {
        quantifier: Quantifier,
        event: VarId,
        effect: EffectId,
        payload: Vec<VarId>,
        body: Box<Expr>,
    },
    /// `for … method m [in owner]`. Never `Unique`.
    ForMethod {
        quantifier: Quantifier,
        method: VarId,
        domain: MethodDomain,
        body: Box<Expr>,
    },
    /// The world immediately before or after a step or event variable.
    At(Side, VarId, Box<Expr>),
    /// Every successful invocation matching the first has a successful direct child matching the
    /// second.
    Invokes(Box<Pattern>, Box<Pattern>),
}

#[derive(Clone, Debug)]
pub enum MethodDomain {
    /// Every effective method.
    All,
    /// Methods of a type or model.
    Owner(OwnerId),
    /// Instance methods on one object.
    Receiver(Box<Expr>),
}

// ---- Access helpers ----

macro_rules! tables {
    ($($f:ident, $id:ty => $table:ident : $t:ty;)*) => {
        impl Model {$(
            pub fn $f(&self, id: $id) -> &$t { &self.$table[id.index()] }
        )*}
    };
}
tables! {
    owner, OwnerId => owners: Owner;
    ty, TypeId => types: TypeDef;
    relation, RelId => relations: Relation;
    given, GivenId => givens: Given;
    effect, EffectId => effects: Effect;
    slot, SlotId => slots: Slot;
    method, MethodId => methods: Method;
    var, VarId => vars: Var;
}

impl Model {
    /// The entity data of a type; `None` for an enum.
    pub fn entity(&self, id: TypeId) -> Option<&EntityType> {
        match &self.ty(id).kind {
            TypeKind::Entity(e) => Some(e),
            TypeKind::Enum(_) => None,
        }
    }

    /// `a` is `b` or a descendant of `b`.
    pub fn is_subtype(&self, a: TypeId, b: TypeId) -> bool {
        let mut at = Some(a);
        while let Some(t) = at {
            if t == b {
                return true;
            }
            at = self.entity(t).and_then(|e| e.parent);
        }
        false
    }

    /// A type with a changing population.
    pub fn is_ordinary(&self, ty: &Ty) -> bool {
        matches!(ty, Ty::Named(t) if self.entity(*t).is_some_and(|e| !e.is_finite))
    }

    /// `inner` is `outer` or lies lexically inside it.
    pub fn is_within(&self, inner: OwnerId, outer: OwnerId) -> bool {
        let mut at = Some(inner);
        while let Some(o) = at {
            if o == outer {
                return true;
            }
            at = self.owner(o).parent;
        }
        false
    }

    /// The relation that `relation` denotes on receivers of exactly `ty`.
    pub fn realization(&self, relation: RelId, ty: TypeId) -> RelId {
        self.entity(ty)
            .and_then(|e| e.realizations.iter().find(|(slot, _)| *slot == relation))
            .map_or(relation, |(_, by)| *by)
    }

    /// The owner that directly contains an item, and the item's own gate.
    pub fn gate_of(&self, item: Item) -> (Option<OwnerId>, Access) {
        match item {
            Item::Owner(o) => (self.owner(o).parent, self.owner(o).access),
            Item::Effect(e) => (Some(self.effect(e).owner), self.effect(e).access),
            Item::Slot(s) => {
                let slot = self.slot(s);
                let first = slot.implementations.iter().map(|m| self.method(*m)).find(|m| m.owner == slot.owner);
                (Some(slot.owner), first.map_or(Access::Open, |m| m.access))
            }
        }
    }

    pub fn item_path(&self, item: Item) -> &str {
        match item {
            Item::Owner(o) => &self.owner(o).path,
            Item::Slot(s) => &self.slot(s).path,
            Item::Effect(e) => &self.effect(e).path,
        }
    }

    /// Claims declared under an id, with or without `@Heir`.
    pub fn claims_named<'a>(&'a self, id: &'a str) -> impl Iterator<Item = &'a Claim> + 'a {
        self.claims.iter().filter(move |c| c.id == id || c.declaration == id)
    }
}

impl Expr {
    /// Split `P if G` into `(Some(G), P)`.
    pub fn guard(&self) -> (Option<&Expr>, &Expr) {
        match &self.kind {
            ExprKind::Implies(condition, consequent) => (Some(condition), consequent),
            _ => (None, self),
        }
    }

    /// Call `f` on each direct subexpression, including those in patterns.
    pub fn for_each_child<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        match &self.kind {
            ExprKind::Bool(_) | ExprKind::Variant(..) | ExprKind::Participant(_) | ExprKind::Var(_) => {}
            ExprKind::First | ExprKind::Empty | ExprKind::Exists(_) => {}
            ExprKind::Read(_, items) | ExprKind::And(items) | ExprKind::Or(items) => items.iter().for_each(f),
            ExprKind::Given(_, receiver) => receiver.iter().for_each(|e| f(e)),
            ExprKind::Not(e)
            | ExprKind::Quantified(_, _, e)
            | ExprKind::Old(e)
            | ExprKind::New(e)
            | ExprKind::Enters(e)
            | ExprKind::Leaves(e)
            | ExprKind::Temporal(_, e)
            | ExprKind::At(_, _, e)
            | ExprKind::Collect { filter: e, .. }
            | ExprKind::ForEvent { body: e, .. } => f(e),
            ExprKind::Implies(a, b) | ExprKind::Eq(a, b) | ExprKind::Contains(a, b) => {
                f(a);
                f(b)
            }
            ExprKind::Generated { args, local, .. } => {
                args.iter().for_each(&mut *f);
                local.iter().for_each(|e| f(e))
            }
            ExprKind::ForStep { pattern, body, .. } => {
                pattern.for_each_expr(f);
                f(body)
            }
            ExprKind::ForMethod { domain, body, .. } => {
                if let MethodDomain::Receiver(e) = domain {
                    f(e)
                }
                f(body)
            }
            ExprKind::Invokes(a, b) => {
                a.for_each_expr(f);
                b.for_each_expr(f)
            }
        }
    }

    /// The same with these values for variables. A variable has one binder in the whole model, so nothing
    /// is captured.
    pub fn with(&self, values: &HashMap<VarId, Expr>) -> Expr {
        fn replace(e: &mut Expr, values: &HashMap<VarId, Expr>) {
            if let ExprKind::Var(v) = &e.kind {
                if let Some(x) = values.get(v) {
                    *e = Expr { span: e.span, ..x.clone() };
                }
                return;
            }
            e.for_each_child_mut(&mut |c| replace(c, values));
        }
        let mut out = self.clone();
        if !values.is_empty() {
            replace(&mut out, values);
        }
        out
    }

    /// [`Expr::for_each_child`] for changes.
    fn for_each_child_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        match &mut self.kind {
            ExprKind::Bool(_) | ExprKind::Variant(..) | ExprKind::Participant(_) | ExprKind::Var(_) => {}
            ExprKind::First | ExprKind::Empty | ExprKind::Exists(_) => {}
            ExprKind::Read(_, items) | ExprKind::And(items) | ExprKind::Or(items) => items.iter_mut().for_each(f),
            ExprKind::Given(_, receiver) => receiver.iter_mut().for_each(|e| f(e)),
            ExprKind::Not(e)
            | ExprKind::Quantified(_, _, e)
            | ExprKind::Old(e)
            | ExprKind::New(e)
            | ExprKind::Enters(e)
            | ExprKind::Leaves(e)
            | ExprKind::Temporal(_, e)
            | ExprKind::At(_, _, e)
            | ExprKind::Collect { filter: e, .. }
            | ExprKind::ForEvent { body: e, .. } => f(e),
            ExprKind::Implies(a, b) | ExprKind::Eq(a, b) | ExprKind::Contains(a, b) => {
                f(a);
                f(b)
            }
            ExprKind::Generated { args, local, .. } => {
                args.iter_mut().for_each(&mut *f);
                local.iter_mut().for_each(|e| f(e))
            }
            ExprKind::ForStep { pattern, body, .. } => {
                pattern.for_each_expr_mut(f);
                f(body)
            }
            ExprKind::ForMethod { domain, body, .. } => {
                if let MethodDomain::Receiver(e) = domain {
                    f(e)
                }
                f(body)
            }
            ExprKind::Invokes(a, b) => {
                a.for_each_expr_mut(f);
                b.for_each_expr_mut(f)
            }
        }
    }

    /// Call `f` on this expression and everything below it, parents first.
    pub fn walk<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        f(self);
        self.for_each_child(&mut |e| e.walk(f));
    }
}

impl Pattern {
    fn for_each_expr_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        let args = |args: &mut [Arg], f: &mut dyn FnMut(&mut Expr)| {
            for a in args {
                if let Arg::Is(e) = a {
                    f(e)
                }
            }
        };
        match &mut self.kind {
            PatternKind::ReceiverMembers(e) => f(e),
            PatternKind::Method { receiver, args: a, .. } => {
                receiver.iter_mut().for_each(&mut *f);
                args(a.as_deref_mut().unwrap_or(&mut []), f)
            }
            PatternKind::Relation { args: a, .. } => args(a, f),
            PatternKind::Effect { args: a, .. } => args(a.as_deref_mut().unwrap_or(&mut []), f),
            _ => {}
        }
    }

    /// Call `f` on each expression directly in the pattern.
    pub fn for_each_expr<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        let args = |args: &'a [Arg], f: &mut dyn FnMut(&'a Expr)| {
            for a in args {
                if let Arg::Is(e) = a {
                    f(e)
                }
            }
        };
        match &self.kind {
            PatternKind::ReceiverMembers(e) => f(e),
            PatternKind::Method { receiver, args: a, .. } => {
                receiver.iter().for_each(&mut *f);
                args(a.as_deref().unwrap_or(&[]), f)
            }
            PatternKind::Relation { args: a, .. } => args(a, f),
            PatternKind::Effect { args: a, .. } => args(a.as_deref().unwrap_or(&[]), f),
            _ => {}
        }
    }
}
