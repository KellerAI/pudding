//! Selects a design: which declarations are active, how roles are bound in each scope, and
//! whether inheritance is well formed.
//!
//! Three relations stay separate (P07). `imports` only supplies names. `includes` and lexical
//! nesting activate. `uses` binds roles, and `requires implementation` asks that one is bound.

use crate::codes;
use crate::core::RoleOrigin;
use crate::symbols::{Id, Kind, Symbols};
use pudding_syntax::ast::*;
use pudding_syntax::visit::{self, Visitor};
use pudding_util::{Diagnostic, Span};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

/// Role to implementation.
pub(crate) type Env = BTreeMap<Id, Id>;

#[derive(Clone, Debug)]
pub(crate) struct Binding {
    pub scope: Id,
    pub role: Id,
    pub implementation: Id,
    pub origin: RoleOrigin,
    pub span: Span,
}

pub(crate) struct Design<'a> {
    pub syms: &'a Symbols<'a>,
    pub root: Id,
    pub active: Vec<bool>,
    /// Entity to its parent, for all entities whose parent resolves.
    pub parents: HashMap<Id, Id>,
    pub bindings: Vec<Binding>,
    envs: HashMap<Id, Rc<Env>>,
    /// Families closed by `closes entity *(T)`, with the scope and declaration of the seal.
    pub sealed: BTreeMap<Id, (Id, &'a Decl)>,
    /// What active models include directly.
    pub included: HashMap<Id, Vec<Id>>,
}

struct Builder<'a, 'd> {
    d: Design<'a>,
    diags: &'d mut Vec<Diagnostic>,
    /// `includes` edges of active models and files.
    includes: HashMap<Id, Vec<(Id, Span)>>,
    /// Bindings written in each scope.
    explicit: HashMap<Id, Vec<Binding>>,
    /// First route to each scope, for conflict messages.
    routes: HashMap<Id, Span>,
}

/// Find the root for a selector: a model path as seen from the entry file, or else the canonical
/// path that reports show.
pub(crate) fn find_root(syms: &Symbols, entry: Id, selector: Option<&str>) -> Result<Id, Diagnostic> {
    let Some(selector) = selector else { return Ok(entry) };
    let path: Vec<&str> = selector.split('.').collect();
    let mut at = syms.first(entry, &path);
    while let Some((id, used)) = at.filter(|(_, used)| *used < path.len()) {
        at = syms.member(id, path[used]).map(|id| (id, used + 1));
    }
    match at {
        Some((id, _)) if syms.syms[id].kind == Kind::Model => Ok(id),
        Some((id, _)) => {
            let message = format!("`{selector}` is {}, and only a model can be selected", syms.syms[id].kind.one());
            Err(Diagnostic::error(codes::ROOT_NOT_FOUND, syms.syms[id].span, message))
        }
        None => {
            let canonical = syms.syms.iter().position(|s| s.kind == Kind::Model && s.path == selector);
            if let Some(id) = canonical {
                return Ok(id);
            }
            let message = format!("the entry has no model `{selector}`");
            Err(Diagnostic::error(codes::ROOT_NOT_FOUND, Span::default(), message))
        }
    }
}

impl<'a> Design<'a> {
    pub fn build(syms: &'a Symbols<'a>, root: Id, diags: &mut Vec<Diagnostic>) -> Design<'a> {
        let d = Design {
            syms,
            root,
            active: vec![false; syms.syms.len()],
            parents: HashMap::new(),
            bindings: vec![],
            envs: HashMap::new(),
            sealed: BTreeMap::new(),
            included: HashMap::new(),
        };
        let mut b = Builder { d, diags, includes: HashMap::new(), explicit: HashMap::new(), routes: HashMap::new() };
        b.activate(root);
        syms.undeclared.iter().for_each(|(id, ..)| b.activate(*id));
        b.inclusion_cycles();
        b.inheritance();
        b.roles();
        b.seals();
        let targets = |all: Vec<(Id, Span)>| all.into_iter().map(|(target, _)| target).collect();
        b.d.included = b.includes.into_iter().map(|(id, all)| (id, targets(all))).collect();
        b.d
    }

    /// Resolve a declaration path as written, without role substitution.
    pub fn raw(&self, scope: Id, path: &[&str]) -> Option<Id> {
        let (mut id, used) = self.syms.first(scope, path)?;
        for name in &path[used..] {
            id = self.syms.member(id, name)?;
        }
        Some(id)
    }

    /// Bindings visible in an active file, model or entity.
    pub fn env(&self, scope: Id) -> Rc<Env> {
        self.envs.get(&self.syms.container(scope)).cloned().unwrap_or_default()
    }

    /// Bindings for text written in `author` and read on behalf of `heir`.
    pub fn env_for(&self, author: Id, heir: Option<Id>) -> Rc<Env> {
        let own = self.env(author);
        match heir.map(|h| self.env(h)) {
            None => own,
            Some(heir) if heir == own => own,
            Some(heir) => {
                let mut both = (*own).clone();
                both.extend(heir.iter().map(|(k, v)| (*k, *v)));
                Rc::new(both)
            }
        }
    }

    /// Follow role bindings from `id`.
    pub fn substitute(env: &Env, mut id: Id) -> Id {
        for _ in 0..=env.len() {
            match env.get(&id) {
                Some(next) if *next != id => id = *next,
                _ => break,
            }
        }
        id
    }

    pub fn ancestors(&self, id: Id) -> impl Iterator<Item = Id> + '_ {
        std::iter::successors(Some(id), |id| self.parents.get(id).copied())
    }

    /// `a` is `b` or a descendant.
    pub fn is_subtype(&self, a: Id, b: Id) -> bool {
        self.ancestors(a).any(|x| x == b)
    }

    /// Active concrete types of the family of `id`, itself included.
    pub fn concrete(&self, id: Id) -> Vec<Id> {
        let entities = (0..self.active.len()).filter(|e| self.active[*e] && self.syms.syms[*e].kind == Kind::Entity);
        entities.filter(|e| !self.syms.is_abstract(*e) && self.is_subtype(*e, id)).collect()
    }

    /// The realization the root selects for a role.
    pub fn selected(&self, role: Id) -> Option<Id> {
        let by = Design::substitute(&self.env(self.root), role);
        (by != role).then_some(by)
    }

    /// Whether the family of `id` may have descendants that the design does not declare. A
    /// selection at the root commits the configuration to one realization, so it leaves none.
    pub fn is_open_family(&self, id: Id) -> bool {
        let closes = |a: Id| self.syms.is_final(a) || self.sealed.contains_key(&a) || self.selected(a).is_some();
        !self.ancestors(id).any(closes)
    }

    /// The types on whose behalf members of entity `id` are read: concrete heirs, abstract ones for
    /// their unknown descendants, and `id` itself.
    pub fn heirs(&self, id: Id) -> Vec<Id> {
        let entities = (0..self.active.len()).filter(|e| self.active[*e] && self.syms.syms[*e].kind == Kind::Entity);
        let family = entities.filter(|e| self.is_subtype(*e, id));
        let mut heirs: Vec<Id> = family.filter(|e| !self.syms.is_abstract(*e) || self.is_open_family(*e)).collect();
        if heirs.is_empty() {
            heirs.push(id);
        }
        heirs.sort_by_key(|e| *e != id || !self.syms.is_abstract(id));
        heirs
    }

    /// Abstract entities and models that the text of a declaration names.
    pub fn roles_in(&self, scope: Id, walk: impl FnOnce(&mut dyn Visitor)) -> BTreeSet<Id> {
        struct Names<'d, 'a> {
            d: &'d Design<'a>,
            scope: Id,
            found: BTreeSet<Id>,
        }
        impl Names<'_, '_> {
            fn add(&mut self, path: &[&str]) {
                let Some((mut id, mut used)) = self.d.syms.first(self.scope, path) else { return };
                loop {
                    if matches!(self.d.syms.syms[id].kind, Kind::Entity | Kind::Model) && self.d.syms.is_abstract(id) {
                        self.found.insert(id);
                    }
                    let Some(next) = path.get(used).and_then(|n| self.d.syms.member(id, n)) else { return };
                    (id, used) = (next, used + 1);
                }
            }
        }
        impl Visitor for Names<'_, '_> {
            fn path(&mut self, p: &Path) {
                self.add(&p.segments.iter().map(|s| s.text.as_str()).collect::<Vec<_>>())
            }
            fn reference(&mut self, r: &Ref) {
                if let Root::Name(n) = &r.root {
                    let rest = r.members.iter().map(|m| m.text.as_str());
                    self.add(&std::iter::once(n.text.as_str()).chain(rest).collect::<Vec<_>>())
                }
            }
        }
        let mut names = Names { d: self, scope, found: BTreeSet::new() };
        walk(&mut names);
        names.found
    }

    /// Scopes whose text applies to `id`: its lexical containers.
    pub fn scopes(&self, id: Id) -> impl Iterator<Item = Id> + '_ {
        std::iter::successors(Some(id), |id| self.syms.syms[*id].parent)
    }

    /// Abstract models bound to this model anywhere in the design.
    pub fn realizes(&self, model: Id) -> Vec<Id> {
        let bound =
            self.bindings.iter().filter(|b| b.implementation == model && self.syms.syms[b.role].kind == Kind::Model);
        bound.map(|b| b.role).collect::<BTreeSet<_>>().into_iter().collect()
    }
}

impl<'a> Builder<'a, '_> {
    fn error(&mut self, code: &'static str, span: Span, message: String) {
        self.diags.push(Diagnostic::error(code, span, message));
    }

    /// Resolve a path to a declaration of one of the wanted kinds, or report.
    fn resolve(&mut self, scope: Id, path: &Path, wanted: &[Kind]) -> Option<Id> {
        let names: Vec<&str> = path.segments.iter().map(|s| s.text.as_str()).collect();
        let Some(id) = self.d.raw(scope, &names) else {
            self.error(codes::UNRESOLVED_NAME, path.span, format!("no declaration `{path}` is visible here"));
            return None;
        };
        let kind = self.d.syms.syms[id].kind;
        if !wanted.contains(&kind) {
            let wanted: Vec<_> = wanted.iter().map(|k| k.one()).collect();
            let message = format!("`{path}` is {}, but {} is needed here", kind.one(), wanted.join(" or "));
            self.error(codes::WRONG_KIND, path.span, message);
            return None;
        }
        Some(id)
    }

    /// Mark a container with its lexical children and inclusions, each once.
    fn activate(&mut self, id: Id) {
        if std::mem::replace(&mut self.d.active[id], true) {
            return;
        }
        let syms = self.d.syms;
        for e in &syms.syms[id].items {
            if let Some(sym) = e.sym {
                self.activate(sym);
            }
            if let DeclKind::Includes(path) = &e.decl.kind {
                if let Some(target) = self.resolve(id, path, &[Kind::Model]) {
                    self.includes.entry(id).or_default().push((target, path.span));
                    self.activate(target);
                }
            }
        }
    }

    fn inclusion_cycles(&mut self) {
        // 1: on the current path, 2: finished
        fn visit(b: &mut Builder, id: Id, marks: &mut HashMap<Id, u8>) {
            marks.insert(id, 1);
            let nested = b.d.syms.syms[id].items.iter().filter_map(|e| e.sym);
            let nested = nested.filter(|s| b.d.syms.syms[*s].kind == Kind::Model).map(|s| (s, None));
            let included = b.includes.get(&id).into_iter().flatten().map(|(s, span)| (*s, Some(*span)));
            for (next, span) in nested.chain(included).collect::<Vec<_>>() {
                match (marks.get(&next), span) {
                    (Some(1), Some(span)) => {
                        let message =
                            format!("inclusion cycle: `{}` already contains this model", b.d.syms.syms[next].path);
                        b.error(codes::INCLUSION_CYCLE, span, message)
                    }
                    (Some(_), _) => {}
                    (None, _) => visit(b, next, marks),
                }
            }
            marks.insert(id, 2);
        }
        visit(self, self.d.root, &mut HashMap::new());
    }

    /// Resolve parents. Only active entities are checked; the parents of others are recorded so
    /// that role compatibility can be explained.
    fn inheritance(&mut self) {
        let syms = self.d.syms;
        for id in 0..syms.syms.len() {
            if let Some(parent) = syms.undeclared_parent(id) {
                self.d.parents.insert(id, parent);
                continue;
            }
            let Some(entity) = syms.entity(id) else { continue };
            let Some(parent) = &entity.parent else { continue };
            let scope = syms.syms[id].parent.expect("entities are nested");
            if !self.d.active[id] {
                let names: Vec<&str> = parent.segments.iter().map(|s| s.text.as_str()).collect();
                if let Some(p) = self.d.raw(scope, &names).filter(|p| syms.entity(*p).is_some()) {
                    self.d.parents.insert(id, p);
                }
                continue;
            }
            let Some(p) = self.resolve(scope, parent, &[Kind::Entity]) else { continue };
            let of = syms.entity(p).expect("checked kind");
            if of.is_final {
                let message = format!("`{}` is final, so `{}` cannot extend it", syms.syms[p].path, entity.name.text);
                self.diags.push(
                    Diagnostic::error(codes::FINAL_PARENT, parent.span, message)
                        .with_related(syms.syms[p].span, "declared `final` here"),
                );
                continue;
            }
            if of.is_finite != entity.is_finite {
                let message = format!(
                    "finite and ordinary entities cannot extend each other: `{}` and `{parent}`",
                    entity.name.text
                );
                self.error(codes::INVALID_PARENT, parent.span, message);
                continue;
            }
            if !self.d.active[p] {
                self.error(
                    codes::INACTIVE_REFERENCE,
                    parent.span,
                    format!("parent `{parent}` is not active in this design"),
                );
                continue;
            }
            self.d.parents.insert(id, p);
        }
        for id in 0..syms.syms.len() {
            let mut seen = HashSet::from([id]);
            let mut at = id;
            while let Some(p) = self.d.parents.get(&at).copied() {
                if p == id {
                    let span = syms.entity(id).and_then(|e| e.parent.as_ref()).map_or(syms.syms[id].span, |p| p.span);
                    self.d.parents.remove(&id);
                    if self.d.active[id] {
                        self.error(
                            codes::INHERITANCE_CYCLE,
                            span,
                            format!("cyclic inheritance: `{}` is its own ancestor", syms.syms[id].name),
                        );
                    }
                    break;
                }
                if !seen.insert(p) {
                    break;
                }
                at = p;
            }
        }
    }

    fn roles(&mut self) {
        let syms = self.d.syms;
        // Containers of the root and of included models bind roles for them too.
        let mut scopes: BTreeSet<Id> = (0..syms.syms.len()).filter(|i| self.d.active[*i]).collect();
        for id in scopes.clone() {
            scopes.extend(self.d.scopes(id));
        }
        let mut required = vec![];
        for scope in scopes {
            for e in &syms.syms[scope].items {
                let (role, implementation, origin) = match &e.decl.kind {
                    DeclKind::Uses { role, implementation } => (role, implementation, RoleOrigin::Uses),
                    DeclKind::RequiresImplementation(role) if self.d.active[scope] => {
                        if let Some(id) = self.role(scope, role) {
                            required.push((scope, id, role.span));
                        }
                        continue;
                    }
                    _ => continue,
                };
                let role_id = self.role(scope, role);
                let by = self.resolve(scope, implementation, &[Kind::Entity, Kind::Model]);
                if let (Some(role), Some(implementation)) = (role_id, by) {
                    let b = Binding { scope, role, implementation, origin, span: e.decl.header };
                    if self.compatible(&b) {
                        self.explicit.entry(scope).or_default().push(b);
                    }
                }
            }
        }
        // First without defaults and silently, to learn which requirements are already met.
        let quiet = self.diags.len();
        self.spread();
        self.diags.truncate(quiet);
        for (scope, role, span) in required {
            if self.d.envs.get(&scope).is_some_and(|e| e.contains_key(&role)) {
                continue;
            }
            if let Some(implementation) = self.default_choice(role, span) {
                let b = Binding { scope, role, implementation, origin: RoleOrigin::Default, span };
                if self.compatible(&b) {
                    self.explicit.entry(scope).or_default().push(b);
                }
            }
        }
        self.d.envs.clear();
        self.routes.clear();
        self.spread();
        let mut bindings: Vec<Binding> = self.explicit.values().flatten().cloned().collect();
        bindings.sort_by_key(|b| (b.scope, b.span.start, b.role));
        self.d.bindings = bindings;
        self.concrete_roles();
    }

    fn role(&mut self, scope: Id, path: &Path) -> Option<Id> {
        let id = self.resolve(scope, path, &[Kind::Entity, Kind::Model])?;
        if !self.d.syms.is_abstract(id) {
            self.error(
                codes::ROLE_INCOMPATIBLE,
                path.span,
                format!("`{path}` is concrete; only an abstract entity or model is a role"),
            );
            return None;
        }
        Some(id)
    }

    /// Without a binding: the choice that every `uses` in the design agrees on, or else the only
    /// active implementation.
    fn default_choice(&mut self, role: Id, span: Span) -> Option<Id> {
        let syms = self.d.syms;
        let name = &syms.syms[role].path;
        let uses = self.explicit.values().flatten().filter(|b| b.role == role).map(|b| b.implementation);
        let mut options: Vec<Id> = uses.collect::<BTreeSet<_>>().into_iter().collect();
        if options.is_empty() {
            options = match syms.syms[role].kind {
                Kind::Entity => self.d.concrete(role),
                _ => {
                    let models =
                        (0..syms.syms.len()).filter(|m| self.d.active[*m] && syms.syms[*m].kind == Kind::Model);
                    models.filter(|m| !syms.is_abstract(*m) && self.model_fits(role, *m).is_ok()).collect()
                }
            };
        }
        match options.as_slice() {
            [one] => Some(*one),
            [] => {
                self.error(codes::ROLE_UNRESOLVED, span, format!("nothing in this design implements `{name}`"));
                None
            }
            many => {
                let names: Vec<_> = many.iter().map(|m| format!("`{}`", syms.syms[*m].path)).collect();
                let message = format!("`{name}` has several implementations: {}", names.join(", "));
                let help = format!("choose one with `uses … as {name}`");
                self.diags.push(Diagnostic::error(codes::ROLE_UNRESOLVED, span, message).with_help(help));
                None
            }
        }
    }

    fn compatible(&mut self, b: &Binding) -> bool {
        let syms = self.d.syms;
        let (role, by) = (&syms.syms[b.role], &syms.syms[b.implementation]);
        let problem = if role.kind != by.kind {
            Some(format!("`{}` is {} and `{}` {}", role.path, role.kind.one(), by.path, by.kind.one()))
        } else if b.role == b.implementation {
            Some(format!("`{}` cannot implement itself", role.path))
        } else if role.kind == Kind::Entity {
            (!self.d.is_subtype(b.implementation, b.role))
                .then(|| format!("`{}` does not extend `{}`, so it cannot implement it", by.path, role.path))
        } else {
            self.model_fits(b.role, b.implementation).err()
        };
        if let Some(problem) = problem {
            self.error(codes::ROLE_INCOMPATIBLE, b.span, problem);
            return false;
        }
        for scope in [b.role, b.implementation] {
            if self.d.active[b.scope] && !self.d.active[scope] {
                let message = format!("`{}` is not active in this design", syms.syms[scope].path);
                self.error(codes::INACTIVE_REFERENCE, b.span, message);
                return false;
            }
        }
        true
    }

    /// An abstract model is a group of required declarations, matched by name. Signatures are
    /// compared when members are elaborated.
    fn model_fits(&self, role: Id, by: Id) -> Result<(), String> {
        let syms = self.d.syms;
        for member in syms.syms[role].items.iter().filter_map(|e| e.sym) {
            let slot = &syms.syms[member];
            let own = syms.member(by, slot.name);
            match own {
                None if slot.kind != Kind::Claim && syms.is_abstract(member) => {
                    return Err(format!(
                        "`{}` has no {} `{}`, which `{}` requires",
                        syms.syms[by].path,
                        slot.kind.word(),
                        slot.name,
                        syms.syms[role].path
                    ));
                }
                Some(own) if slot.kind != Kind::Claim => {
                    if syms.syms[own].kind != slot.kind {
                        return Err(format!(
                            "`{}` is not {} as `{}` requires",
                            syms.syms[own].path,
                            slot.kind.one(),
                            slot.path
                        ));
                    }
                    match slot.kind {
                        Kind::Entity if syms.is_abstract(member) && !self.d.is_subtype(own, member) => {
                            return Err(format!("`{}` does not extend `{}`", syms.syms[own].path, slot.path));
                        }
                        Kind::Model => self.model_fits(member, own)?,
                        Kind::Attribute if !syms.is_abstract(member) => {
                            return Err(format!("`{}` redefines concrete `{}`", syms.syms[own].path, slot.path));
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Add a binding, and for a model the bindings of its members.
    fn bind(&self, env: &mut Env, role: Id, by: Id) {
        env.insert(role, by);
        let syms = self.d.syms;
        if syms.syms[role].kind == Kind::Model {
            for member in syms.syms[role].items.iter().filter_map(|e| e.sym) {
                if let Some(own) =
                    syms.member(by, syms.syms[member].name).filter(|o| syms.syms[*o].kind == syms.syms[member].kind)
                {
                    if syms.syms[member].kind != Kind::Claim {
                        self.bind(env, member, own);
                    }
                }
            }
        }
    }

    /// Carry bindings from the root through nesting and inclusion.
    fn spread(&mut self) {
        let root = self.d.root;
        let outer = self.outer_env(root, Env::new());
        self.enter(root, outer, self.d.syms.syms[root].span);
        for (id, ..) in &self.d.syms.undeclared {
            if !self.d.envs.contains_key(id) {
                let outer = self.outer_env(*id, Env::new());
                self.enter(*id, outer, self.d.syms.syms[*id].span);
            }
        }
    }

    /// Add what the inactive lexical containers of a root or included model bind.
    fn outer_env(&mut self, id: Id, mut env: Env) -> Env {
        let mut outer: Vec<Id> = self.d.scopes(id).skip(1).collect();
        outer.reverse();
        for scope in outer {
            env = self.extend(scope, env);
        }
        env
    }

    fn extend(&mut self, scope: Id, mut env: Env) -> Env {
        for b in self.explicit.get(&scope).cloned().unwrap_or_default() {
            match env.get(&b.role) {
                Some(old) if *old != b.implementation => {
                    let syms = self.d.syms;
                    let message = format!(
                        "`{}` is already bound to `{}` in this scope and cannot be bound to `{}` below it",
                        syms.syms[b.role].path, syms.syms[*old].path, syms.syms[b.implementation].path
                    );
                    self.error(codes::ROLE_CONFLICT, b.span, message);
                }
                Some(_) => {}
                None => self.bind(&mut env, b.role, b.implementation),
            }
        }
        env
    }

    fn enter(&mut self, id: Id, env: Env, route: Span) {
        let syms = self.d.syms;
        let mut env = self.extend(id, env);
        if syms.syms[id].kind == Kind::Entity {
            env = self.inherit(id, env);
        }
        if let Some(old) = self.d.envs.get(&id).cloned() {
            let used = self.consumed(id, &mut HashSet::new());
            let differs = used.iter().find(|r| Design::substitute(&old, **r) != Design::substitute(&env, **r));
            if let Some(role) = differs {
                let message = format!(
                    "`{}` is reached with different implementations of `{}`: `{}` and `{}`",
                    syms.syms[id].path,
                    syms.syms[*role].path,
                    syms.syms[Design::substitute(&old, *role)].path,
                    syms.syms[Design::substitute(&env, *role)].path
                );
                let first = self.routes.get(&id).copied().unwrap_or(route);
                self.diags
                    .push(Diagnostic::error(codes::ROLE_CONFLICT, route, message).with_related(first, "first route"));
            }
            return;
        }
        self.d.envs.insert(id, Rc::new(env.clone()));
        self.routes.insert(id, route);
        for e in &syms.syms[id].items {
            if let Some(sym) = e.sym.filter(|s| matches!(syms.syms[*s].kind, Kind::Model | Kind::Entity)) {
                self.enter(sym, env.clone(), syms.syms[sym].span);
            }
        }
        for (target, span) in self.includes.get(&id).cloned().unwrap_or_default() {
            let env = self.outer_env(target, env.clone());
            self.enter(target, env, span);
        }
    }

    /// Bindings an entity takes over from its ancestors. Within a realization that was not
    /// selected, the role it realizes means itself: inherited clauses speak about their heir.
    fn inherit(&mut self, id: Id, mut env: Env) -> Env {
        let line: Vec<Id> = self.d.ancestors(id).skip(1).collect();
        for ancestor in &line {
            for b in self.explicit.get(ancestor).cloned().unwrap_or_default() {
                match env.get(&b.role) {
                    Some(old) if *old != b.implementation => {
                        let syms = self.d.syms;
                        let message = format!(
                            "`{}` binds `{}` to `{}`, but its ancestor `{}` binds it to `{}`",
                            syms.syms[id].path,
                            syms.syms[b.role].path,
                            syms.syms[*old].path,
                            syms.syms[*ancestor].path,
                            syms.syms[b.implementation].path
                        );
                        self.error(codes::ROLE_CONFLICT, syms.syms[id].span, message);
                    }
                    Some(_) => {}
                    None => self.bind(&mut env, b.role, b.implementation),
                }
            }
        }
        for ancestor in line {
            let by = Design::substitute(&env, ancestor);
            if by != ancestor && !self.d.is_subtype(id, by) && !self.d.is_subtype(by, id) {
                env.insert(ancestor, id);
            }
        }
        env
    }

    /// Roles named anywhere in a scope, its inclusions and the parents of its entities.
    fn consumed(&self, id: Id, seen: &mut HashSet<Id>) -> BTreeSet<Id> {
        let mut found = BTreeSet::new();
        if !seen.insert(id) {
            return found;
        }
        for e in &self.d.syms.syms[id].items {
            let nested = e.sym.filter(|s| matches!(self.d.syms.syms[*s].kind, Kind::Model | Kind::Entity));
            match nested {
                Some(sym) => found.extend(self.consumed(sym, seen)),
                None => found.extend(self.d.roles_in(id, |v| visit::walk_decl(v, e.decl))),
            }
        }
        for (target, _) in self.includes.get(&id).into_iter().flatten() {
            found.extend(self.consumed(*target, seen));
        }
        if let Some(parent) = self.d.parents.get(&id) {
            found.extend(self.consumed(*parent, seen));
        }
        found
    }

    /// Every binding must end at a concrete implementation.
    fn concrete_roles(&mut self) {
        let syms = self.d.syms;
        for b in self.d.bindings.clone() {
            if !self.d.active[b.scope] {
                continue;
            }
            let env = self.d.env(b.scope);
            let end = Design::substitute(&env, b.role);
            if syms.is_abstract(end) {
                let message = format!(
                    "`{}` is bound to abstract `{}`, and no concrete implementation follows",
                    syms.syms[b.role].path, syms.syms[end].path
                );
                self.error(codes::ROLE_CYCLE, b.span, message);
            }
        }
    }

    fn seals(&mut self) {
        let syms = self.d.syms;
        let mut listed: Vec<(Id, Vec<Id>, Span)> = vec![];
        for scope in 0..syms.syms.len() {
            if !self.d.active[scope] {
                continue;
            }
            for e in &syms.syms[scope].items {
                let (path, members) = match &e.decl.kind {
                    DeclKind::Closes(Inventory { kind: InventoryKind::Descendants(p), .. }) => (p, None),
                    DeclKind::ClosedMembers {
                        inventory: Inventory { kind: InventoryKind::Descendants(p), .. },
                        body,
                    } => (p, Some(body)),
                    _ => continue,
                };
                let Some(family) = self.resolve(scope, path, &[Kind::Entity]) else { continue };
                if !self.d.active[family] {
                    self.error(codes::INACTIVE_REFERENCE, path.span, format!("`{path}` is not active in this design"));
                    continue;
                }
                self.d.sealed.entry(family).or_insert((scope, e.decl));
                if let Some(body) = members {
                    let names = body.iter().filter_map(|m| syms.member(scope, m.name()?.0)).collect();
                    listed.push((family, names, e.decl.header));
                }
            }
        }
        for (family, names, span) in listed {
            for id in self.d.concrete(family) {
                if id != family && !names.contains(&id) {
                    let message = format!(
                        "`{}` extends `{}` outside its closed list",
                        syms.syms[id].path, syms.syms[family].path
                    );
                    self.diags.push(
                        Diagnostic::error(codes::SEAL_VIOLATED, syms.syms[id].span, message)
                            .with_related(span, "the complete list"),
                    );
                }
            }
            for id in names {
                if !self.d.is_subtype(id, family) {
                    let message = format!(
                        "`{}` is listed as a `{}` but does not extend it",
                        syms.syms[id].path, syms.syms[family].path
                    );
                    self.error(codes::SEAL_VIOLATED, syms.syms[id].span, message);
                }
            }
        }
    }
}
