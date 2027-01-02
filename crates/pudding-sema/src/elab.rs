//! Builds the Core model of a selected design.
//!
//! First come shells of all types, relations, effects and methods, so that bodies can refer to
//! each other in any order. Then definitions, contracts, claims and policies are elaborated.

use crate::clauses::assumption;
use crate::codes;
use crate::core::*;
use crate::design::Design;
use crate::formula::{expr, Ctx, This, FILE_SCOPE, PARTICIPANT};
use crate::symbols::{Id, Kind};
use pudding_syntax::ast::{self, Decl, DeclKind, Definition as AstDef, InventoryKind, ParamKind};
use pudding_syntax::visit::{self, Visitor};
use pudding_util::{Diagnostic, Span};
use std::collections::{BTreeSet, HashMap};

pub(crate) struct Elab<'a> {
    pub d: &'a Design<'a>,
    pub m: Model,
    pub diags: &'a mut Vec<Diagnostic>,
    pub owners: HashMap<Id, OwnerId>,
    pub types: HashMap<Id, TypeId>,
    pub type_ids: Vec<Id>,
    pub relations: HashMap<Id, RelId>,
    pub givens: HashMap<Id, GivenId>,
    pub effects: HashMap<Id, EffectId>,
    /// By entity or model and method name.
    pub methods: HashMap<(Id, &'a str), MethodId>,
    /// Declarations merged into each method, the original first.
    pub chains: Vec<Vec<Id>>,
    pub method_owner: Vec<Id>,
    /// Grants with an `at` gate that is on the way to nothing that is declared where they look.
    pub unplaced: Vec<Unplaced>,
    /// Roles whose implementation was put in their place since the last [`Elab::read_as`].
    pub bound: BTreeSet<(Id, Id)>,
    /// The latest of them.
    pub named: Option<(Id, Id)>,
}

/// A gate that may still turn out to be on the way to what a grant covers.
#[derive(Clone)]
pub(crate) struct Unplaced {
    pub rule: Span,
    pub at: Span,
    /// If it covers nothing.
    pub message: Option<String>,
    /// If it covers something: why the issuer may not open that gate.
    pub private: Option<String>,
}

/// One reading of a declaration, for some heirs.
pub(crate) struct Reading {
    pub heir: Id,
    pub covers: Covers,
    /// `@Heir` when there are several.
    pub suffix: String,
}

pub(crate) fn elaborate(d: &Design, files: Vec<String>, diags: &mut Vec<Diagnostic>) -> Model {
    let mut e = Elab {
        d,
        m: Model { files, root_name: d.syms.syms[d.root].path.clone(), ..Model::default() },
        diags,
        owners: HashMap::new(),
        types: HashMap::new(),
        type_ids: vec![],
        relations: HashMap::new(),
        givens: HashMap::new(),
        effects: HashMap::new(),
        methods: HashMap::new(),
        chains: vec![],
        method_owner: vec![],
        unplaced: vec![],
        bound: BTreeSet::new(),
        named: None,
    };
    e.shells();
    e.method_shells();
    e.realizations();
    e.seals();
    e.role_choices();
    e.definitions();
    e.contracts();
    e.claims();
    e.policies();
    e.issuers();
    e.contributions();
    e.closed_gates();
    e.redundant_grants();
    e.reviews();
    e.checks();
    e.annotations();
    e.m
}

fn access(a: Option<&ast::Access>) -> Access {
    match a.map(|a| a.kind) {
        None => Access::Open,
        Some(AccessKind::Guarded) => Access::Guarded,
        Some(AccessKind::Private) => Access::Private,
    }
}

impl<'a> Elab<'a> {
    pub fn error(&mut self, code: &'static str, span: Span, message: String) {
        self.diags.push(Diagnostic::error(code, span, message));
    }
    pub fn warn(&mut self, code: &'static str, span: Span, message: String) {
        self.diags.push(Diagnostic::warning(code, span, message));
    }

    pub fn decl(&self, id: Id) -> &'a DeclKind {
        &self.d.syms.syms[id].decl.expect("files have no declaration").kind
    }

    /// Active symbols of one kind, in source order.
    pub fn active(&self, kind: Kind) -> Vec<Id> {
        let all = 0..self.d.syms.syms.len();
        all.filter(|i| self.d.active[*i] && self.kind(*i) == kind).collect()
    }

    // ---- Shells ----

    fn shells(&mut self) {
        let syms = self.d.syms;
        // Active scopes with the containers on their path.
        let mut scopes: BTreeSet<Id> = BTreeSet::new();
        for id in 0..syms.syms.len() {
            if self.d.active[id] {
                scopes.extend(
                    self.d.scopes(id).filter(|s| matches!(self.kind(*s), Kind::File | Kind::Model | Kind::Entity)),
                );
            }
        }
        let mut kinds = [self.active(Kind::Entity), self.active(Kind::Enum)].concat();
        kinds.sort();
        for (i, id) in kinds.iter().enumerate() {
            self.types.insert(*id, TypeId(i as u32));
        }
        self.type_ids = kinds;
        for (i, id) in scopes.iter().enumerate() {
            self.owners.insert(*id, OwnerId(i as u32));
        }
        for id in scopes {
            let s = &syms.syms[id];
            self.m.owners.push(Owner {
                id: self.owners[&id],
                parent: s.parent.map(|p| self.owners[&p]),
                kind: match s.kind {
                    Kind::File => OwnerKind::File,
                    Kind::Model => OwnerKind::Model,
                    _ => OwnerKind::Entity(self.types[&id]),
                },
                path: s.path.clone(),
                access: access(s.decl.and_then(|d| d.access())),
                file: s.file,
                span: s.span,
                active: self.d.active[id],
                is_abstract: syms.is_abstract(id),
                method_seal: None,
            });
        }
        self.m.root = Some(self.owners[&self.d.root]);
        for id in self.type_ids.clone() {
            let s = &syms.syms[id];
            let kind = match self.decl(id) {
                DeclKind::Enum(e) => TypeKind::Enum(e.variants.iter().map(|v| v.text.clone()).collect()),
                DeclKind::Entity(e) => TypeKind::Entity(EntityType {
                    scope: self.owners[&id],
                    is_abstract: e.is_abstract,
                    is_finite: e.is_finite,
                    is_undeclared: syms.undeclared_parent(id).is_some(),
                    parent: self.d.parents.get(&id).map(|p| self.types[p]),
                    concrete: self.d.concrete(id).iter().map(|c| self.types[c]).collect(),
                    unknown_descendants: self.d.is_open_family(id),
                    descendant_seals: vec![],
                    selected: self.d.selected(id).filter(|s| self.kind(*s) == Kind::Entity).map(|s| self.types[&s]),
                    realizations: vec![],
                }),
                _ => unreachable!("only types here"),
            };
            self.m.types.push(TypeDef {
                id: self.types[&id],
                path: s.path.clone(),
                parent_scope: self.owners[&s.parent.expect("types are nested")],
                access: access(s.decl.and_then(|d| d.access())),
                kind,
                span: s.span,
            });
        }
        for id in self.active(Kind::Effect) {
            let DeclKind::Effect(e) = self.decl(id) else { continue };
            let effect = EffectId(self.m.effects.len() as u32);
            self.effects.insert(id, effect);
            let types = self.typed_params(id, None, &e.params);
            let params = types.into_iter().map(|(name, ty)| self.new_var(name, ty, VarRole::Param)).collect();
            let s = &syms.syms[id];
            let owner = self.owners[&s.parent.expect("effects are nested")];
            self.m.effects.push(Effect {
                id: effect,
                path: s.path.clone(),
                owner,
                access: access(e.access.as_ref()),
                params,
                span: s.span,
            });
        }
        let mut members: Vec<Id> =
            [Kind::Attribute, Kind::State, Kind::Given].into_iter().flat_map(|k| self.active(k)).collect();
        members.sort();
        for id in members {
            self.relation_shell(id);
        }
    }

    fn relation_shell(&mut self, id: Id) {
        let s = &self.d.syms.syms[id];
        let owner_id = s.parent.expect("members have an owner");
        let owner = self.owners[&owner_id];
        let finite = self.d.syms.entity(owner_id).is_some_and(|e| e.is_finite);
        let scope = match (self.kind(owner_id), self.d.syms.is_static(id)) {
            (Kind::Entity, _) if finite => RelationScope::Participant,
            (Kind::Entity, true) => RelationScope::Static,
            (Kind::Entity, false) => RelationScope::Instance,
            _ => RelationScope::Model,
        };
        let receiver = matches!(scope, RelationScope::Instance | RelationScope::Participant)
            .then(|| Ty::Named(self.types[&owner_id]));
        let (kind, definition, types) = match self.decl(id) {
            DeclKind::Attribute(a) => {
                let definition = match &a.definition {
                    None => Definition::Abstract,
                    Some(AstDef::Opaque(text)) => Definition::Primitive(Some(text.value.clone())),
                    Some(AstDef::Derived(_)) => Definition::Derived(vec![]),
                };
                let params = self.typed_params(id, None, &a.params);
                (RelationKind::Attribute, definition, params.into_iter().map(|p| p.1).collect())
            }
            DeclKind::State(st) => {
                let definition = match &st.filter {
                    _ if st.is_abstract => Definition::Abstract,
                    None => Definition::Primitive(None),
                    Some(_) => Definition::Derived(vec![]),
                };
                let params = self.typed_params(id, None, &st.params);
                (RelationKind::State, definition, params.into_iter().map(|p| p.1).collect())
            }
            DeclKind::Given(g) => {
                let cx = self.context(owner_id, None);
                let ty = self.element(&cx, &g.binder.element);
                if g.singular {
                    let given = GivenId(self.m.givens.len() as u32);
                    self.givens.insert(id, given);
                    self.m.givens.push(Given {
                        id: given,
                        path: s.path.clone(),
                        owner,
                        scope,
                        mutable: g.name.mutable,
                        ty: ty.unwrap_or(Ty::Bool),
                        cases: vec![],
                        two_state: false,
                        behavioral: false,
                        span: s.span,
                    });
                    return;
                }
                (RelationKind::View, Definition::Derived(vec![]), vec![ty.unwrap_or(Ty::Bool)])
            }
            _ => unreachable!("only relations here"),
        };
        let relation = RelId(self.m.relations.len() as u32);
        self.relations.insert(id, relation);
        self.m.relations.push(Relation {
            id: relation,
            path: s.path.clone(),
            kind,
            owner,
            scope,
            params: receiver.into_iter().chain(types).collect(),
            mutable: self.d.syms.mutable(id),
            definition,
            two_state: false,
            behavioral: false,
            span: s.span,
        });
    }

    /// Context for text in `author` read on behalf of `heir`, without `self`.
    pub fn context(&self, author: Id, heir: Option<Id>) -> Ctx {
        Ctx {
            scope: self.d.syms.container(author),
            env: self.d.env_for(author, heir),
            heir,
            this: This::None(FILE_SCOPE),
            participant: None,
            locals: vec![],
            reserved: vec![],
            result: None,
        }
    }

    fn typed_params(&mut self, id: Id, heir: Option<Id>, params: &'a [ast::Param]) -> Vec<(&'a str, Ty)> {
        let cx = self.context(id, heir);
        let mut out = vec![];
        for p in params {
            if let ParamKind::Typed { name, ty } = &p.kind {
                // After an error the type does not matter; the error stops the analysis.
                let ty = self.ty(&cx, ty).unwrap_or(Ty::Bool);
                out.push((name.text.as_str(), ty));
            }
        }
        out
    }

    /// Parameters of an attribute, state or method as seen through entity `ty`, without `self`.
    pub fn param_types(&mut self, id: Id, ty: Option<Id>) -> Option<Vec<Ty>> {
        let params = match self.decl(id) {
            DeclKind::Attribute(a) => &a.params,
            DeclKind::State(s) => &s.params,
            DeclKind::Method(m) => &m.params,
            _ => return None,
        };
        Some(self.typed_params(id, ty, params).into_iter().map(|p| p.1).collect())
    }

    pub fn effect_params(&mut self, id: Id) -> Option<Vec<Ty>> {
        let effect = *self.effects.get(&id)?;
        Some(self.m.effect(effect).params.iter().map(|p| self.m.var(*p).ty.clone()).collect())
    }

    pub fn given_type(&mut self, id: Id, ty: Option<Id>) -> Option<Ty> {
        let DeclKind::Given(g) = self.decl(id) else { return None };
        let cx = self.context(id, ty);
        self.element(&cx, &g.binder.element)
    }

    pub fn result_type(&mut self, id: Id, ty: Option<Id>) -> Option<Ty> {
        let DeclKind::Method(m) = self.decl(id) else { return None };
        let cx = self.context(id, ty);
        self.ty(&cx, m.returns.as_ref()?)
    }

    // ---- Methods, inheritance ----

    fn method_shells(&mut self) {
        let mut owners = [self.active(Kind::Entity), self.active(Kind::Model)].concat();
        // Ancestors and roles first, so that their slots exist.
        owners.sort_by_key(|o| match self.kind(*o) {
            Kind::Entity => (1, self.d.ancestors(*o).count(), *o),
            _ => (0, usize::from(!self.d.realizes(*o).is_empty()), *o),
        });
        let mut slots: HashMap<Id, SlotId> = HashMap::new();
        for owner in owners {
            let mut line: Vec<Id> = match self.kind(owner) {
                Kind::Entity => self.d.ancestors(owner).collect(),
                _ => std::iter::once(owner).chain(self.d.realizes(owner)).collect(),
            };
            line.reverse();
            let mut chains: Vec<(&'a str, Vec<Id>)> = vec![];
            for scope in &line {
                for e in &self.d.syms.syms[*scope].items {
                    let Some(id) = e.sym.filter(|s| self.kind(*s) == Kind::Method) else { continue };
                    let name = self.d.syms.syms[id].name;
                    match chains.iter_mut().find(|c| c.0 == name) {
                        Some(c) => c.1.push(id),
                        None => chains.push((name, vec![id])),
                    }
                }
            }
            if self.kind(owner) == Kind::Model {
                // Concrete methods of an abstract model stay its own.
                chains.retain(|(name, _)| self.d.syms.member(owner, name).is_some());
            }
            for (name, chain) in chains {
                self.method_shell(owner, name, chain, &mut slots);
            }
        }
    }

    fn method_shell(&mut self, owner: Id, name: &'a str, chain: Vec<Id>, slots: &mut HashMap<Id, SlotId>) {
        let syms = self.d.syms;
        let last = *chain.last().expect("a chain is not empty");
        let entity = self.kind(owner) == Kind::Entity;
        for pair in chain.windows(2).filter(|p| syms.container(p[1]) == owner) {
            self.overrides(owner, pair[0], pair[1]);
        }
        if chain.len() == 1 && syms.container(last) == owner {
            if let DeclKind::Method(m) = self.decl(last) {
                if m.is_override && entity {
                    self.error(
                        codes::OVERRIDE,
                        syms.syms[last].span,
                        format!("`{name}` is marked `override`, but no ancestor declares it"),
                    );
                }
            }
        }
        let is_abstract = syms.is_abstract(last);
        if is_abstract && entity && !syms.is_abstract(owner) {
            let message =
                format!("`{}` must override abstract action `{}`", syms.syms[owner].path, syms.syms[last].path);
            self.error(codes::MISSING_REALIZATION, syms.syms[owner].span, message);
        }
        let DeclKind::Method(decl) = self.decl(last) else { return };
        let first = chain[0];
        let id = MethodId(self.m.methods.len() as u32);
        let slot = *slots.entry(first).or_insert_with(|| {
            let slot = SlotId(self.m.slots.len() as u32);
            let s = &syms.syms[first];
            let owner = self.owners[&syms.container(first)];
            self.m.slots.push(Slot {
                id: slot,
                path: s.path.clone(),
                owner,
                name: name.to_string(),
                implementations: vec![],
            });
            slot
        });
        self.m.slots[slot.index()].implementations.push(id);
        let receiver = match (entity, decl.is_static) {
            (false, _) => Receiver::Model,
            (true, true) => Receiver::Static,
            _ => Receiver::Instance(self.new_var("self", Ty::Named(self.types[&owner]), VarRole::Receiver)),
        };
        let params = self.typed_params(last, Some(owner), &decl.params);
        let params = params.into_iter().map(|(name, ty)| self.new_var(name, ty, VarRole::Param)).collect();
        let result = decl.returns.as_ref().map(|_| {
            let ty = self.result_type(last, Some(owner)).unwrap_or(Ty::Bool);
            self.new_var("result", ty, VarRole::Result)
        });
        self.methods.insert((owner, name), id);
        // Somebody has written it there, but nobody knows who.
        let overridden = syms.overrides_all(owner) && matches!(receiver, Receiver::Instance(_));
        self.m.methods.push(Method {
            id,
            slot,
            path: crate::symbols::join(&syms.syms[owner].path, name),
            owner: self.owners[&owner],
            ty: self.types.get(&owner).copied(),
            // What implements it is declared with the heir.
            declared_by: match overridden || is_abstract && syms.undeclared_parent(owner).is_some() {
                true => self.owners[&owner],
                false => self.owners[&syms.container(last)],
            },
            declaration: syms.syms[last].path.clone(),
            lineage: chain.iter().map(|c| self.owners[&syms.container(*c)]).collect(),
            receiver,
            params,
            result,
            access: access(decl.access.as_ref()),
            is_abstract,
            is_to_come: is_abstract || overridden,
            contract: Contract::default(),
            parent_contract: None,
            span: syms.syms[last].span,
        });
        self.chains.push(chain);
        self.method_owner.push(owner);
    }

    /// Check that declaration `child` may replace `parent` for `owner`.
    fn overrides(&mut self, owner: Id, parent: Id, child: Id) {
        let syms = self.d.syms;
        let (DeclKind::Method(p), DeclKind::Method(c)) = (self.decl(parent), self.decl(child)) else { return };
        let (span, from) = (syms.syms[child].span, &syms.syms[parent].path);
        if !c.is_override && !c.is_abstract && self.kind(owner) == Kind::Entity {
            self.error(
                codes::OVERRIDE,
                span,
                format!("`{}` replaces `{from}`, so it must be marked `override`", c.name.text),
            );
        }
        if c.is_abstract {
            self.error(
                codes::REDEFINITION,
                span,
                format!("`{}` is already declared by `{from}` and cannot be made abstract again", c.name.text),
            );
        }
        let types = |s: &mut Self, id| (s.param_types(id, Some(owner)), s.result_type(id, Some(owner)));
        let difference = if types(self, parent) != types(self, child) {
            Some("parameter or result types")
        } else if p.is_static != c.is_static {
            Some("receiver scope (`static`)")
        } else if access(p.access.as_ref()) != access(c.access.as_ref()) {
            Some("access")
        } else {
            None
        };
        if let Some(difference) = difference {
            let message = format!("override `{}` differs from `{from}` in its {difference}", c.name.text);
            self.diags.push(
                Diagnostic::error(codes::SLOT_MISMATCH, span, message)
                    .with_related(syms.syms[parent].span, "the inherited signature"),
            );
        }
    }

    /// Match members of each entity or bound model against the slots of its ancestors or roles.
    fn realizations(&mut self) {
        let syms = self.d.syms;
        for id in self.active(Kind::Entity) {
            let mut found = vec![];
            for ancestor in self.d.ancestors(id).skip(1) {
                for slot in syms.syms[ancestor].items.iter().filter_map(|e| e.sym) {
                    let name = syms.syms[slot].name;
                    if let Some(own) = syms.member(id, name) {
                        let (a, b) = (self.kind(slot), self.kind(own));
                        let relation = |k| matches!(k, Kind::Attribute | Kind::State);
                        let fine = (a == b && matches!(a, Kind::Method | Kind::Claim))
                            || (relation(a) && relation(b) && syms.is_abstract(slot) && !syms.is_abstract(own));
                        if !fine {
                            let message = format!(
                                "`{name}` is already declared by ancestor `{}` and cannot be redefined",
                                syms.syms[ancestor].path
                            );
                            self.diags.push(
                                Diagnostic::error(codes::REDEFINITION, syms.syms[own].span, message)
                                    .with_related(syms.syms[slot].span, "inherited declaration"),
                            );
                            continue;
                        }
                    }
                    if !self.relations.contains_key(&slot) || !syms.is_abstract(slot) {
                        continue;
                    }
                    let by = self.lookup(id, name).expect("the slot itself is found");
                    if by == slot {
                        if !syms.is_abstract(id) {
                            let message = format!(
                                "`{}` must realize abstract {} `{}`",
                                syms.syms[id].path,
                                self.kind(slot).word(),
                                syms.syms[slot].path
                            );
                            self.error(codes::MISSING_REALIZATION, syms.syms[id].span, message);
                        }
                        continue;
                    }
                    if syms.syms[by].parent == Some(id) {
                        self.same_signature(slot, by, Some(id));
                    }
                    if let (Some(a), Some(b)) = (self.relations.get(&slot), self.relations.get(&by)) {
                        found.push((*a, *b));
                    }
                }
            }
            found.sort();
            let t = self.types[&id];
            if let TypeKind::Entity(e) = &mut self.m.types[t.index()].kind {
                e.realizations = found;
            }
        }
        for model in self.active(Kind::Model) {
            for role in self.d.realizes(model) {
                for slot in syms.syms[role].items.iter().filter_map(|e| e.sym).filter(|s| syms.is_abstract(*s)) {
                    let own = syms.member(model, syms.syms[slot].name);
                    if let Some(own) = own.filter(|o| matches!(self.kind(*o), Kind::Attribute)) {
                        self.same_signature(slot, own, Some(model));
                    }
                }
            }
        }
    }

    fn same_signature(&mut self, slot: Id, own: Id, heir: Option<Id>) {
        let syms = self.d.syms;
        let difference = if self.param_types(slot, heir) != self.param_types(own, heir) {
            "parameter types"
        } else if syms.mutable(slot) != syms.mutable(own) {
            "marker `~`"
        } else if syms.is_static(slot) != syms.is_static(own) {
            "receiver scope (`static`)"
        } else {
            return;
        };
        let message = format!(
            "`{}` differs from the abstract `{}` in its {difference}",
            syms.syms[own].path, syms.syms[slot].path
        );
        let diag = Diagnostic::error(codes::SLOT_MISMATCH, syms.syms[own].span, message);
        self.diags.push(diag.with_related(syms.syms[slot].span, "the abstract signature"));
    }

    fn seals(&mut self) {
        let syms = self.d.syms;
        let mut scopes = [self.active(Kind::Entity), self.active(Kind::Model)].concat();
        scopes.sort();
        let mut sealed: HashMap<Id, usize> = HashMap::new();
        for id in &scopes {
            for e in &syms.syms[*id].items {
                let group = match &e.decl.kind {
                    DeclKind::Closes(i) if i.kind == InventoryKind::Methods => None,
                    DeclKind::ClosedMembers { inventory, body } if inventory.kind == InventoryKind::Methods => {
                        Some(body)
                    }
                    _ => continue,
                };
                if let Some(body) = group {
                    for m in
                        syms.syms[*id].items.iter().filter(|m| m.sym.is_some_and(|s| syms.syms[s].kind == Kind::Method))
                    {
                        if !body.iter().any(|b| std::ptr::eq(b, m.decl)) {
                            let message =
                                "this action stands outside the complete list of its owner's actions".to_string();
                            let diag = Diagnostic::error(codes::SEAL_VIOLATED, m.decl.header, message);
                            self.diags.push(diag.with_related(e.decl.header, "the complete list"));
                        }
                    }
                }
                if sealed.contains_key(id) {
                    continue;
                }
                sealed.insert(*id, self.m.seals.len());
                let slots: BTreeSet<SlotId> =
                    self.methods.iter().filter(|((o, _), _)| o == id).map(|(_, m)| self.m.method(*m).slot).collect();
                let owner = self.owners[id];
                self.m.seals.push(Seal {
                    id: format!("{}#closes-actions", syms.syms[*id].path),
                    kind: SealKind::Methods { owner, slots: slots.into_iter().collect() },
                    owner,
                    assumption: assumption(&e.decl.notes),
                    text: format!("closes action * in {}", syms.syms[*id].path),
                    span: e.decl.header,
                });
            }
        }
        // A seal binds descendants too: they may refine slots but not add any.
        for id in scopes {
            let line: Vec<Id> = self.d.ancestors(id).collect();
            let Some((at, seal)) = line.iter().find_map(|a| Some((*a, *sealed.get(a)?))) else { continue };
            self.m.owners[self.owners[&id].index()].method_seal = Some(seal);
            for ancestor in line.iter().skip(1).filter(|a| sealed.contains_key(a)) {
                for e in &syms.syms[id].items {
                    let Some(m) = e.sym.filter(|s| self.kind(*s) == Kind::Method) else { continue };
                    if self.lookup(*ancestor, syms.syms[m].name).is_none() {
                        let message = format!(
                            "`{}` closes its action list, so `{}` cannot add `{}`",
                            syms.syms[at].path, syms.syms[id].path, syms.syms[m].name
                        );
                        self.error(codes::SEAL_VIOLATED, syms.syms[m].span, message);
                    }
                }
            }
        }
        for id in self.active(Kind::Entity).into_iter().filter(|e| syms.is_final(*e)) {
            let (index, t, path) = (self.m.seals.len(), self.types[&id], &syms.syms[id].path);
            self.m.seals.push(Seal {
                id: format!("{path}#final"),
                kind: SealKind::Final { family: t },
                owner: self.owners[&id],
                assumption: syms.syms[id].decl.and_then(|d| assumption(&d.notes)),
                text: format!("final entity {path}"),
                span: syms.syms[id].span,
            });
            self.closed_by(id, index);
        }
        for role in self.active(Kind::Entity) {
            let Some(by) = self.d.selected(role) else { continue };
            let index = self.m.seals.len();
            self.m.seals.push(Seal {
                id: self.choice(role, by),
                kind: SealKind::Bound { family: self.types[&role], by: self.types[&by] },
                owner: self.owners[&self.d.root],
                assumption: None,
                text: format!("uses {} as {}", syms.syms[by].path, syms.syms[role].path),
                span: self.d.bindings.iter().find(|b| b.role == role).map_or(syms.syms[role].span, |b| b.span),
            });
            self.closed_by(role, index);
        }
        for (family, (scope, decl)) in &self.d.sealed {
            let index = self.m.seals.len();
            let t = self.types[family];
            let path = &syms.syms[*family].path;
            self.m.seals.push(Seal {
                id: format!("{path}#closes-descendants"),
                kind: SealKind::Descendants { family: t, concrete: self.m.entity(t).expect("entity").concrete.clone() },
                owner: self.owners[scope],
                assumption: assumption(&decl.notes),
                text: format!("closes entity *({path})"),
                span: decl.header,
            });
            self.closed_by(*family, index);
        }
    }

    /// A seal leaves no undeclared descendants to a family.
    fn closed_by(&mut self, family: Id, seal: usize) {
        for id in self.active(Kind::Entity).into_iter().filter(|e| self.d.is_subtype(*e, family)) {
            let t = self.types[&id];
            if let TypeKind::Entity(e) = &mut self.m.types[t.index()].kind {
                e.descendant_seals.push(seal);
            }
        }
    }

    fn choice(&self, role: Id, by: Id) -> String {
        format!("{}#uses[{}]", self.d.syms.syms[role].path, self.d.syms.syms[by].path)
    }

    /// The implementation that text in this context means by a role.
    pub fn implementation(&mut self, cx: &Ctx, id: Id) -> Id {
        let by = Design::substitute(&cx.env, id);
        if by != id {
            self.bound.insert((id, by));
            self.named = Some((id, by));
        }
        by
    }

    /// Note which choices the text read since the last call depends on.
    pub fn read_as(&mut self, id: &str) {
        for (role, by) in std::mem::take(&mut self.bound) {
            // An heir that was not selected stands for itself. Nobody chose that.
            let choice = self.choice(role, by);
            if self.m.roles.iter().any(|r| r.id == choice) {
                self.m.readings.entry(id.to_string()).or_default().insert(choice);
            }
        }
    }

    fn role_choices(&mut self) {
        for b in &self.d.bindings {
            let Some(scope) = self.owners.get(&b.scope) else { continue };
            let implementation = Design::substitute(&self.d.env(b.scope), b.role);
            self.m.roles.push(RoleChoice {
                id: self.choice(b.role, implementation),
                scope: *scope,
                role: self.d.syms.syms[b.role].path.clone(),
                implementation: self.d.syms.syms[implementation].path.clone(),
                origin: b.origin,
                span: b.span,
            });
        }
    }

    // ---- Readings on behalf of heirs ----

    /// How a member of `owner` must be read: once for all heirs if they agree on the roles its
    /// text names, otherwise once per heir.
    pub fn readings(&self, owner: Id, is_static: bool, walk: impl FnOnce(&mut dyn Visitor)) -> Vec<Reading> {
        let one = |heir, covers| vec![Reading { heir, covers, suffix: String::new() }];
        if self.kind(owner) != Kind::Entity {
            let mut bound: BTreeSet<Id> =
                self.d.bindings.iter().filter(|b| b.role == owner).map(|b| b.implementation).collect();
            bound.retain(|_| self.d.syms.is_abstract(owner));
            return match bound.len() {
                0 => one(owner, Covers::default()),
                1 => one(*bound.first().expect("one"), Covers::default()),
                _ => bound.into_iter().map(|b| self.reading(b, Covers::default())).collect(),
            };
        }
        let finite = self.d.syms.entity(owner).is_some_and(|e| e.is_finite);
        if is_static && !finite {
            return one(self.d.selected(owner).unwrap_or(owner), Covers::default());
        }
        let heirs = self.d.heirs(owner);
        let concrete = |id: Id| self.d.concrete(id).iter().map(|c| self.types[c]).collect::<Vec<_>>();
        let unknown = self.d.is_open_family(owner);
        if let [only] = heirs.as_slice() {
            return one(*only, Covers { concrete: concrete(owner), unknown, below: None });
        }
        let roles = self.d.roles_in(owner, walk);
        let key = |heir: Id| {
            let env = self.d.env_for(owner, Some(heir));
            roles.iter().map(|r| Design::substitute(&env, *r)).collect::<Vec<_>>()
        };
        if heirs.iter().all(|h| key(*h) == key(heirs[0])) {
            return one(owner, Covers { concrete: concrete(owner), unknown, below: None });
        }
        heirs
            .iter()
            .map(|h| {
                let t = self.types[h];
                let own = if self.d.syms.is_abstract(*h) { vec![] } else { vec![t] };
                // Unknown types below a known heir share its bindings.
                self.reading(*h, Covers { concrete: own, unknown: self.d.is_open_family(*h), below: Some(t) })
            })
            .collect()
    }

    fn reading(&self, heir: Id, covers: Covers) -> Reading {
        Reading { heir, covers, suffix: format!("@{}", self.d.syms.syms[heir].path) }
    }

    /// Context of a member of `owner` for one reading, and the variable that stands for its
    /// receiver or participant.
    pub fn member_context(&mut self, owner: Id, heir: Id, is_static: bool) -> (Ctx, Option<VarId>) {
        let mut cx = self.context(owner, Some(heir));
        match self.kind(owner) {
            Kind::File => {
                cx.heir = None;
                (cx, None)
            }
            Kind::Entity => {
                let finite = self.d.syms.entity(owner).is_some_and(|e| e.is_finite);
                if is_static && !finite {
                    cx.make_static();
                    return (cx, None);
                }
                let name = if finite { "participant" } else { "self" };
                let v = self.new_var(name, Ty::Named(self.types[&heir]), VarRole::Receiver);
                if finite {
                    cx.this = This::None(PARTICIPANT);
                    cx.participant = Some(v);
                } else {
                    cx.this = This::Object(v);
                }
                (cx, Some(v))
            }
            _ => {
                cx.this = This::Model(heir);
                (cx, None)
            }
        }
    }

    // ---- Definitions ----

    fn definitions(&mut self) {
        let mut members: Vec<Id> =
            [Kind::Attribute, Kind::State, Kind::Given].into_iter().flat_map(|k| self.active(k)).collect();
        members.sort();
        for id in members {
            let decl: &'a Decl = self.d.syms.syms[id].decl.expect("a member");
            let owner = self.d.syms.container(id);
            let is_static = self.d.syms.is_static(id);
            let readings = self.readings(owner, is_static, |v| visit::walk_decl(v, decl));
            for r in readings {
                let (mut cx, receiver) = self.member_context(owner, r.heir, is_static);
                let (params, body): (&'a [ast::Param], &'a ast::Expr) = match &decl.kind {
                    DeclKind::Attribute(a) => match &a.definition {
                        Some(AstDef::Derived(e)) => (&a.params, e),
                        _ => {
                            self.bind_params(&mut cx, id, r.heir, &a.params);
                            continue;
                        }
                    },
                    DeclKind::State(s) => match &s.filter {
                        Some(e) => (&s.params, e),
                        None => {
                            self.bind_params(&mut cx, id, r.heir, &s.params);
                            continue;
                        }
                    },
                    DeclKind::Given(g) => {
                        self.given(id, g, cx, receiver, r);
                        let path = self.d.syms.syms[id].path.clone();
                        self.read_as(&path);
                        self.m.readings.get(&path).cloned().map(|r| self.m.readings.insert(format!("{path}#given"), r));
                        continue;
                    }
                    _ => continue,
                };
                let vars = self.bind_params(&mut cx, id, r.heir, params);
                let Some(body) = self.formula(&cx, body) else { continue };
                let case = Case { covers: r.covers, params: receiver.into_iter().chain(vars).collect(), body };
                self.add_case(id, case);
                self.read_as(&self.d.syms.syms[id].path.clone());
            }
        }
    }

    fn add_case(&mut self, id: Id, case: Case) {
        let relation = self.relations[&id];
        if let Definition::Derived(cases) = &mut self.m.relations[relation.index()].definition {
            cases.push(case);
        }
    }

    /// Bind the parameters of a declaration as local names.
    pub fn bind_params(&mut self, cx: &mut Ctx, id: Id, heir: Id, params: &'a [ast::Param]) -> Vec<VarId> {
        let heir = (self.kind(self.d.syms.container(id)) == Kind::Entity).then_some(heir);
        let types = self.typed_params(id, heir, params);
        let names = params.iter().filter_map(|p| match &p.kind {
            ParamKind::Typed { name, .. } => Some(name),
            ParamKind::Receiver => None,
        });
        let mut vars = vec![];
        for (name, (_, ty)) in names.zip(types) {
            // A repeated parameter was reported with the declaration.
            if !cx.locals.iter().any(|(n, _)| *n == name.text) {
                vars.push(self.bind(cx, name, ty, VarRole::Param));
            }
        }
        vars
    }

    fn given(&mut self, id: Id, g: &'a ast::Given, mut cx: Ctx, receiver: Option<VarId>, r: Reading) {
        let Some(ty) = self.element(&cx, &g.binder.element) else { return };
        if g.singular && !matches!(ty, Ty::Named(_)) {
            self.error(
                codes::BINDER,
                g.binder.span,
                "a singular given selects an object, participant or enum value".into(),
            );
            return;
        }
        let element = self.bind(&mut cx, &g.binder.name, ty, VarRole::Bound);
        let filter = match &g.filter {
            Some(e) => self.formula(&cx, e),
            None => Some(expr(ExprKind::Bool(true), Ty::Bool, g.span)),
        };
        let Some(filter) = filter else { return };
        let Some(given) = self.givens.get(&id).copied() else {
            let params = receiver.into_iter().chain([element]).collect();
            self.add_case(id, Case { covers: r.covers, params, body: filter });
            return;
        };
        let path = self.m.given(given).path.clone();
        let formula =
            expr(ExprKind::Quantified(Quantifier::Unique, element, Box::new(filter.clone())), Ty::Bool, g.span);
        let declaration = format!("{path}#given");
        self.m.claims.push(Claim {
            id: format!("{declaration}{}", r.suffix),
            declaration,
            kind: ClaimKind::Requires,
            owner: self.m.given(given).owner,
            scope: ClaimScope::Given(given),
            binders: receiver.into_iter().collect(),
            covers: r.covers.clone(),
            text: format!("requires {}", self.m.expr_text(&formula)),
            formula,
            timing: Timing::World,
            mutable: g.name.mutable,
            assumption: None,
            span: g.span,
        });
        self.m.givens[given.index()].cases.push(Selection { covers: r.covers, receiver, element, filter });
    }
}
