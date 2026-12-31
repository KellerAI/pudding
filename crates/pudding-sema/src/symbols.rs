//! Collects the declarations of all loaded files into one table before any body is read, and
//! checks where each kind of declaration may stand.

use crate::codes;
use crate::loader::Loaded;
use pudding_syntax::ast::*;
use pudding_util::{Diagnostic, FileId, Span};
use std::collections::HashMap;

/// Index into [`Symbols::syms`]. Files come in load order, members in source order.
pub(crate) type Id = usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    File,
    Model,
    Entity,
    Enum,
    Effect,
    Attribute,
    Given,
    State,
    Method,
    Claim,
}

impl Kind {
    pub fn word(self) -> &'static str {
        match self {
            Kind::File => "file",
            Kind::Model => "model",
            Kind::Entity => "entity",
            Kind::Enum => "enum",
            Kind::Effect => "effect",
            Kind::Attribute => "attribute",
            Kind::Given => "given",
            Kind::State => "state",
            Kind::Method => "action",
            Kind::Claim => "claim",
        }
    }

    /// The word with its article.
    pub fn one(self) -> String {
        let word = self.word();
        format!("{} {word}", if word.starts_with(['a', 'e']) { "an" } else { "a" })
    }
}

pub(crate) struct Sym<'a> {
    pub kind: Kind,
    pub name: &'a str,
    /// Of the name; the start of the file for a file.
    pub span: Span,
    pub parent: Option<Id>,
    pub file: FileId,
    /// Canonical path.
    pub path: String,
    pub decl: Option<&'a Decl>,
    /// All declarations of the suite with groups dissolved, named or not.
    pub items: Vec<Entry<'a>>,
}

#[derive(Clone, Copy)]
pub(crate) struct Entry<'a> {
    pub decl: &'a Decl,
    pub sym: Option<Id>,
}

pub(crate) struct Symbols<'a> {
    pub syms: Vec<Sym<'a>>,
    names: HashMap<(Id, &'a str), Id>,
    /// File symbols by file; `None` after a syntax error.
    pub files: Vec<Option<Id>>,
    /// Namespaces bound in a file: the dotted name and the file symbol.
    namespaces: HashMap<Id, Vec<(Vec<&'a str>, Id)>>,
    /// Entities that stand for what nobody has declared, with the ones that they extend. The third part says
    /// that they override every action that they inherit.
    pub undeclared: Vec<(Id, Id, bool)>,
}

impl<'a> Symbols<'a> {
    pub fn collect(loaded: &'a Loaded, diags: &mut Vec<Diagnostic>) -> Symbols<'a> {
        let mut s = Symbols {
            syms: vec![],
            names: HashMap::new(),
            files: vec![],
            namespaces: HashMap::new(),
            undeclared: vec![],
        };
        let entry_names: Vec<&str> = loaded
            .files
            .first()
            .into_iter()
            .flatten()
            .flat_map(|f| &f.decls)
            .filter_map(|d| Some(d.name()?.0))
            .collect();
        for (i, file) in loaded.files.iter().enumerate() {
            let Some(ast) = file else {
                s.files.push(None);
                continue;
            };
            let file = FileId(i as u32);
            let id = s.syms.len();
            s.files.push(Some(id));
            let module = loaded.sources[i].name.trim_end_matches(".pudding").replace('/', ".");
            // Keep paths of the entry and of modules apart in the unlikely case that they meet.
            let clash = entry_names.contains(&module.split('.').next().unwrap_or_default());
            let path = match i {
                0 => String::new(),
                _ if clash => format!("{module}:"),
                _ => module,
            };
            let span = Span::new(file, 0, 0);
            s.syms.push(Sym { kind: Kind::File, name: "", span, parent: None, file, path, decl: None, items: vec![] });
            s.suite(id, &ast.decls, diags);
        }
        s.imports(loaded, diags);
        s.shadowing(diags);
        s
    }

    fn suite(&mut self, owner: Id, decls: &'a [Decl], diags: &mut Vec<Diagnostic>) {
        for d in decls {
            if matches!(d.kind, DeclKind::Pass) {
                continue;
            }
            placement(self.syms[owner].kind, self.syms[owner].decl, d, diags);
            if let DeclKind::ClosedMembers { inventory, body } = &d.kind {
                self.syms[owner].items.push(Entry { decl: d, sym: None });
                for m in body {
                    let fits = match inventory.kind {
                        InventoryKind::Methods => matches!(m.kind, DeclKind::Method(_) | DeclKind::Pass),
                        InventoryKind::Descendants(_) => matches!(m.kind, DeclKind::Entity(_) | DeclKind::Pass),
                    };
                    if !fits {
                        let wanted = if inventory.kind == InventoryKind::Methods { "actions" } else { "entities" };
                        let message = format!("this `closed` group lists {wanted} only");
                        diags.push(Diagnostic::error(codes::MISPLACED, m.header, message));
                    }
                }
                self.suite(owner, body, diags);
                continue;
            }
            let sym = d.name().map(|(name, span)| self.declare(owner, d, name, span, diags));
            self.syms[owner].items.push(Entry { decl: d, sym });
        }
    }

    fn declare(&mut self, owner: Id, d: &'a Decl, name: &'a str, span: Span, diags: &mut Vec<Diagnostic>) -> Id {
        let kind = match &d.kind {
            DeclKind::Model(_) => Kind::Model,
            DeclKind::Entity(_) => Kind::Entity,
            DeclKind::Enum(_) => Kind::Enum,
            DeclKind::Effect(_) => Kind::Effect,
            DeclKind::Attribute(_) => Kind::Attribute,
            DeclKind::Given(_) => Kind::Given,
            DeclKind::State(_) => Kind::State,
            DeclKind::Method(_) => Kind::Method,
            _ => Kind::Claim,
        };
        let id = self.syms.len();
        let (path, file) = (join(&self.syms[owner].path, name), self.syms[owner].file);
        self.syms.push(Sym { kind, name, span, parent: Some(owner), file, path, decl: Some(d), items: vec![] });
        match self.names.get(&(owner, name)) {
            Some(first) => {
                let first = self.syms[*first].span;
                let message = format!("`{name}` is declared twice in this scope; names cannot be overloaded");
                diags.push(
                    Diagnostic::error(codes::DUPLICATE_NAME, span, message).with_related(first, "first declared here"),
                );
            }
            None => {
                self.names.insert((owner, name), id);
            }
        }
        // An enum's variants are its own; they are looked up in the declaration.
        if let DeclKind::Enum(e) = &d.kind {
            for (i, v) in e.variants.iter().enumerate() {
                if e.variants[..i].contains(v) {
                    let message = format!("variant `{}` is listed twice", v.text);
                    diags.push(Diagnostic::error(codes::DUPLICATE_NAME, v.span, message));
                }
            }
        }
        self.suite(id, d.members(), diags);
        id
    }

    /// Add an entity below `parent` that no source has.
    pub fn add_undeclared(&mut self, owner: Id, parent: Id, overrides: bool, d: &'a Decl) {
        let (name, _) = d.name().expect("an entity has a name");
        let (id, file) = (self.syms.len(), self.syms[owner].file);
        let (path, span) = (join(&self.syms[owner].path, name), self.syms[parent].span);
        let kind = Kind::Entity;
        self.syms.push(Sym { kind, name, span, parent: Some(owner), file, path, decl: Some(d), items: vec![] });
        self.syms[owner].items.push(Entry { decl: d, sym: Some(id) });
        self.undeclared.push((id, parent, overrides));
    }

    /// What an entity extends that stands for undeclared ones.
    pub fn undeclared_parent(&self, id: Id) -> Option<Id> {
        self.undeclared.iter().find(|x| x.0 == id).map(|x| x.1)
    }

    /// It stands for undeclared entities that override what they inherit.
    pub fn overrides_all(&self, id: Id) -> bool {
        self.undeclared.iter().any(|x| x.0 == id && x.2)
    }

    fn imports(&mut self, loaded: &'a Loaded, diags: &mut Vec<Diagnostic>) {
        for (i, ast) in loaded.files.iter().enumerate() {
            let (Some(ast), Some(file)) = (ast, self.files[i]) else { continue };
            let mut spaces: Vec<(Vec<&str>, Id)> = vec![];
            let mut wild: Vec<(&str, Id)> = vec![];
            for d in &ast.decls {
                let DeclKind::Import(import) = &d.kind else { continue };
                let Some(Some(target)) = loaded.imports.get(&import.path.span).map(|f| self.files[f.0 as usize]) else {
                    continue;
                };
                let mut collide = |name: &str, span: Span, other: Option<Span>| {
                    let message = format!("this import binds `{name}`, which already names something else here");
                    let mut diag = Diagnostic::error(codes::IMPORT_COLLISION, span, message);
                    if let Some(other) = other {
                        diag = diag.with_related(other, "also bound here");
                    }
                    diags.push(diag);
                };
                let prefix: Vec<&str> = match &import.alias {
                    ImportAlias::None => import.path.segments.iter().map(|s| s.text.as_str()).collect(),
                    ImportAlias::Name(n) => vec![&n.text],
                    ImportAlias::All => {
                        for e in &self.syms[target].items {
                            let Some(sym) = e.sym else { continue };
                            let name = self.syms[sym].name;
                            let local = self.names.get(&(file, name)).copied();
                            let other = wild.iter().find(|(n, s)| *n == name && *s != sym).map(|w| w.1);
                            let space = spaces.iter().any(|(p, _)| p[0] == name);
                            if let Some(other) = local.or(other) {
                                collide(name, import.span, Some(self.syms[other].span));
                            } else if space {
                                collide(name, import.span, None);
                            } else if !wild.contains(&(name, sym)) {
                                wild.push((name, sym));
                            }
                        }
                        continue;
                    }
                };
                let local = self.names.get(&(file, prefix[0])).or(wild.iter().find(|w| w.0 == prefix[0]).map(|w| &w.1));
                if let Some(local) = local {
                    collide(prefix[0], import.span, Some(self.syms[*local].span));
                } else if spaces.iter().any(|(p, t)| *p == prefix && *t != target) {
                    collide(&prefix.join("."), import.span, None);
                } else {
                    spaces.push((prefix, target));
                }
            }
            // `store` and `store.ledger` collide only if `store` declares `ledger` itself.
            for (p, t) in &spaces {
                for (q, _) in &spaces {
                    if q.len() > p.len() && q.starts_with(p) && self.names.contains_key(&(*t, q[p.len()])) {
                        let message =
                            format!("`{}` is both an imported module and a declaration", q[..=p.len()].join("."));
                        diags.push(Diagnostic::error(codes::IMPORT_COLLISION, self.syms[file].span, message));
                    }
                }
            }
            for (name, sym) in wild {
                self.names.insert((file, name), sym);
            }
            self.namespaces.insert(file, spaces);
        }
    }

    /// Nested declarations that can be used by their bare name must not hide an outer one.
    fn shadowing(&self, diags: &mut Vec<Diagnostic>) {
        for (id, s) in self.syms.iter().enumerate() {
            let Some(owner) = s.parent else { continue };
            if self.syms[owner].kind != Kind::Model || s.kind == Kind::Claim {
                continue;
            }
            let mut at = Some(owner);
            while let Some(scope) = at {
                at = self.syms[scope].parent;
                let hidden = if self.syms[scope].name == s.name {
                    Some(self.syms[scope].span)
                } else if let Some(space) =
                    self.namespaces.get(&scope).and_then(|n| n.iter().find(|(p, _)| p[0] == s.name))
                {
                    Some(self.syms[space.1].span)
                } else {
                    self.member(scope, s.name).filter(|o| scope != owner && *o != id).map(|o| self.syms[o].span)
                };
                if let Some(outer) = hidden {
                    let message = format!("`{}` hides an outer declaration of the same name", s.name);
                    diags.push(
                        Diagnostic::error(codes::SHADOWING, s.span, message).with_related(outer, "outer declaration"),
                    );
                    break;
                }
            }
        }
    }

    /// A direct member, without inheritance.
    pub fn member(&self, owner: Id, name: &str) -> Option<Id> {
        self.names.get(&(owner, name)).copied()
    }

    /// Find the declaration that a path starting in `scope` begins with. Also returns how many
    /// segments that took, which is more than one for a dotted namespace.
    pub fn first(&self, scope: Id, path: &[&str]) -> Option<(Id, usize)> {
        let mut at = Some(scope);
        while let Some(scope) = at {
            if let Some(id) = self.member(scope, path[0]) {
                return Some((id, 1));
            }
            // A longer namespace wins over a shorter one.
            let spaces = self.namespaces.get(&scope).into_iter().flatten();
            if let Some((p, id)) = spaces.filter(|(p, _)| path.starts_with(p)).max_by_key(|(p, _)| p.len()) {
                return Some((*id, p.len()));
            }
            at = self.syms[scope].parent;
        }
        None
    }

    /// `id` is `outer` or lies lexically inside it.
    pub fn is_within(&self, id: Id, outer: Id) -> bool {
        let mut at = Some(id);
        while let Some(s) = at {
            if s == outer {
                return true;
            }
            at = self.syms[s].parent;
        }
        false
    }

    /// The innermost entity, model or file around a declaration, itself included.
    pub fn container(&self, mut id: Id) -> Id {
        while !matches!(self.syms[id].kind, Kind::File | Kind::Model | Kind::Entity) {
            id = self.syms[id].parent.expect("only files have no parent");
        }
        id
    }

    pub fn entity(&self, id: Id) -> Option<&'a Entity> {
        match self.syms[id].decl.map(|d| &d.kind) {
            Some(DeclKind::Entity(e)) => Some(e),
            _ => None,
        }
    }

    pub fn is_abstract(&self, id: Id) -> bool {
        match self.syms[id].decl.map(|d| &d.kind) {
            Some(DeclKind::Entity(d)) => d.is_abstract,
            Some(DeclKind::Model(d)) => d.is_abstract,
            Some(DeclKind::Attribute(d)) => d.is_abstract,
            Some(DeclKind::State(d)) => d.is_abstract,
            Some(DeclKind::Method(d)) => d.is_abstract,
            _ => false,
        }
    }

    /// Marked `~`.
    pub fn mutable(&self, id: Id) -> bool {
        match self.syms[id].decl.map(|d| &d.kind) {
            Some(DeclKind::Attribute(d)) => d.name.mutable,
            Some(DeclKind::Given(d)) => d.name.mutable,
            Some(DeclKind::State(d)) => d.name.mutable,
            Some(DeclKind::Claim(d)) => d.name.as_ref().is_some_and(|n| n.mutable),
            _ => false,
        }
    }

    /// `final entity`.
    pub fn is_final(&self, id: Id) -> bool {
        self.entity(id).is_some_and(|e| e.is_final)
    }

    /// Declared `static`.
    pub fn is_static(&self, id: Id) -> bool {
        match self.syms[id].decl.map(|d| &d.kind) {
            Some(DeclKind::Attribute(d)) => d.is_static,
            Some(DeclKind::Given(d)) => d.is_static,
            Some(DeclKind::Method(d)) => d.is_static,
            Some(DeclKind::Claim(d)) => d.is_static,
            _ => false,
        }
    }
}

pub(crate) fn join(owner: &str, name: &str) -> String {
    match owner {
        "" => name.to_string(),
        _ => format!("{owner}.{name}"),
    }
}

/// Check that `d` may stand in `owner`, and rules that need only the declaration itself.
fn placement(owner: Kind, owner_decl: Option<&Decl>, d: &Decl, diags: &mut Vec<Diagnostic>) {
    let mut error = |code, span, message: String| diags.push(Diagnostic::error(code, span, message));
    let finite = matches!(owner_decl.map(|d| &d.kind), Some(DeclKind::Entity(e)) if e.is_finite);
    let abstract_owner = match owner_decl.map(|d| &d.kind) {
        Some(DeclKind::Entity(e)) => e.is_abstract,
        Some(DeclKind::Model(m)) => m.is_abstract,
        _ => false,
    };
    use DeclKind::*;
    use Kind::{Effect as InEffect, Entity as InEntity, File as InFile, Model as InModel, State as InState};
    let what = describe(d);
    let allowed = match &d.kind {
        Import(_) | Checks { .. } => owner == InFile,
        Model(_) | Entity(_) | Enum(_) | Effect(_) | Includes(_) | RequiresImplementation(_) => {
            matches!(owner, InFile | InModel)
        }
        Closes(i) | ClosedMembers { inventory: i, .. } => match i.kind {
            InventoryKind::Methods => matches!(owner, InModel | InEntity),
            InventoryKind::Descendants(_) => matches!(owner, InFile | InModel),
        },
        Uses { .. } | ClosedActions(_) => matches!(owner, InFile | InModel | InEntity),
        Attribute(_) | Method(_) | Given(_) => matches!(owner, InModel | InEntity),
        State(_) => owner == InEntity,
        Policy(_) => true,
        Claim(c) => owner != InEffect || c.kind == ClaimKind::Requires,
        Pass => true,
    };
    if !allowed {
        let place = match (&d.kind, owner) {
            (_, InFile) => "at file level",
            (_, InModel) => "in a model",
            (_, InEntity) => "in an entity",
            (_, InState) => "in a state body",
            _ => "in an effect suite",
        };
        let belongs = match &d.kind {
            Import(_) => "imports are file-level",
            Checks { .. } => "dependency checks stand at file level",
            Model(_) => "models belong to a file or another model",
            Entity(_) | Enum(_) | Effect(_) | Includes(_) | RequiresImplementation(_) => {
                "it belongs to a file or model, not to an entity"
            }
            Closes(_) | ClosedMembers { .. } => {
                "an action seal stands inside its owner, a descendant seal beside the entity family it closes"
            }
            State(_) => "states belong to ordinary entities",
            Claim(_) => "an effect admits policy and `requires` only",
            _ => "it belongs to a model or entity",
        };
        error(codes::MISPLACED, d.header, format!("{what} is not allowed {place}; {belongs}"));
        return;
    }
    if finite {
        let fine = match &d.kind {
            Attribute(a) => a.is_static,
            Given(g) => g.is_static,
            Claim(c) => c.is_static,
            Uses { .. } => true,
            _ => false,
        };
        if !fine {
            let message =
                format!("{what} is not allowed in a finite entity, which has static facts and role bindings only");
            error(codes::MISPLACED, d.header, message);
            return;
        }
    }
    let is_static = match &d.kind {
        Attribute(a) => a.is_static,
        Given(g) => g.is_static,
        Method(m) => m.is_static,
        Claim(c) => c.is_static,
        _ => false,
    };
    if is_static && owner != InEntity {
        error(
            codes::STATIC_MODIFIER,
            d.header,
            format!("`static` is for members of an entity; {what} here has no receiver anyway"),
        );
    }
    let is_abstract = match &d.kind {
        Attribute(a) => a.is_abstract,
        Method(m) => m.is_abstract,
        State(s) => s.is_abstract,
        _ => false,
    };
    if is_abstract && !abstract_owner {
        error(codes::ABSTRACT_OWNER, d.header, format!("abstract {what} needs an abstract owner"));
    }
    match &d.kind {
        Attribute(a) => {
            if a.is_abstract == a.definition.is_some() {
                let message = match a.is_abstract {
                    true => "an abstract attribute has no right side; its realization supplies one",
                    false => "a concrete attribute needs a right side: `:= opaque \"…\"` or a formula",
                };
                error(codes::ATTRIBUTE_FORM, d.header, message.into());
            }
            receiver(d.header, &a.params, owner == InEntity && !a.is_static, "attribute", &mut error);
            for p in &a.params {
                if let ParamKind::Typed { ty: t, .. } = &p.kind {
                    if matches!(t.kind, TypeKind::Set(_)) {
                        error(codes::SET_PARAMETER, t.span, "an attribute cannot take a `Set` parameter".into());
                    }
                }
            }
        }
        State(s) => receiver(d.header, &s.params, true, "state", &mut error),
        Effect(e) => receiver(d.header, &e.params, false, "effect", &mut error),
        Method(m) => {
            receiver(d.header, &m.params, false, "action", &mut error);
            if !m.is_abstract && m.body.is_none() {
                error(
                    codes::METHOD_BODY,
                    d.header,
                    "a concrete action needs a body; use `pass` to promise nothing beyond acceptance".into(),
                );
            }
            if m.is_abstract && m.is_override {
                error(codes::OVERRIDE, d.header, "an action cannot be both abstract and an override".into());
            }
            if owner == InModel && m.is_override {
                error(codes::OVERRIDE, d.header, "a model action has nothing to override".into());
            }
        }
        Given(g) => {
            if let Some(access) = &g.access {
                let message =
                    format!("`{}` on a given: it is local shorthand without an access boundary", access.kind.keyword());
                error(codes::ACCESS_MODIFIER, access.span, message);
            }
        }
        Claim(c) => {
            if let Some(access) = &c.access {
                let message = format!(
                    "`{}` on a claim: claims have no access boundary, neither `guarded` nor `private`",
                    access.kind.keyword()
                );
                error(codes::ACCESS_MODIFIER, access.span, message);
            }
            match (&c.name, owner) {
                (None, InFile | InModel | InEntity) => {
                    let message = format!("{what} at this level needs a name: `{} name := …`", c.kind.keyword());
                    error(codes::UNNAMED_CLAIM, d.header, message)
                }
                (Some(_), InEffect) => {
                    error(codes::MISPLACED, d.header, "requirements in an effect suite are anonymous".into());
                }
                _ => {}
            }
        }
        _ => {}
    }
}

/// Check the position and number of `self` in a parameter list, and that names differ.
fn receiver(
    header: Span,
    params: &[Param],
    wanted: bool,
    what: &str,
    error: &mut dyn FnMut(&'static str, Span, String),
) {
    let first = matches!(params.first().map(|p| &p.kind), Some(ParamKind::Receiver));
    if wanted && !first {
        let message = format!("this {what} belongs to each object, so its first parameter must be `self`");
        error(codes::RECEIVER_PARAMETER, params.first().map_or(header, |p| p.span), message);
    }
    for (i, p) in params.iter().enumerate() {
        match &p.kind {
            ParamKind::Receiver if !wanted => {
                let message = match what {
                    "action" => "an action receives `self` implicitly; do not list it".to_string(),
                    _ => format!("this {what} has no receiver, so `self` cannot be a parameter"),
                };
                error(codes::RECEIVER_PARAMETER, p.span, message)
            }
            ParamKind::Receiver if i > 0 => {
                error(codes::RECEIVER_PARAMETER, p.span, "`self` occurs once, as the first parameter".into())
            }
            ParamKind::Typed { name, .. } => {
                let same = |q: &Param| matches!(&q.kind, ParamKind::Typed { name: n, .. } if n == name);
                if params[..i].iter().any(same) {
                    error(codes::DUPLICATE_NAME, name.span, format!("parameter `{}` is listed twice", name.text));
                }
            }
            ParamKind::Receiver => {}
        }
    }
}

fn describe(d: &Decl) -> String {
    use DeclKind::*;
    let word = match &d.kind {
        Import(_) => "an `imports` line",
        Model(_) => "a model",
        Entity(_) => "an entity",
        Enum(_) => "an enum",
        Effect(_) => "an effect",
        Attribute(_) => "attribute",
        Given(_) => "a `given`",
        State(_) => "state",
        Method(_) => "action",
        Claim(c) => {
            return format!("{} `{}` claim", if c.kind == ClaimKind::Ensures { "an" } else { "a" }, c.kind.keyword())
        }
        Policy(_) => "a policy",
        Includes(_) => "an `includes` line",
        Uses { .. } => "a `uses` line",
        RequiresImplementation(_) => "`requires implementation`",
        Closes(i) | ClosedMembers { inventory: i, .. } => match i.kind {
            InventoryKind::Methods => "an action seal",
            InventoryKind::Descendants(_) => "an entity seal",
        },
        ClosedActions(_) => "a `closed` inventory",
        Checks { .. } => "a `checks` line",
        Pass => "`pass`",
    };
    match d.name() {
        Some((name, _)) if matches!(d.kind, Attribute(_) | State(_) | Method(_)) => format!("{word} `{name}`"),
        _ => word.to_string(),
    }
}
