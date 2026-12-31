//! Descendants that nobody has declared and that lie somewhere else than beside their parent (D94).
//!
//! An undeclared heir can be wherever a declared one could be: `private` and `guarded` say nothing
//! about who extends an entity. Where it lies decides which gates are in front of what it adds, which
//! gates let it through, and which models it is a member of. So the design is read with one more
//! abstract entity for every place that can make a difference, open to further heirs and without a member
//! of its own. The rules for declared entities then say all that there is to say about it.
//!
//! What lies beside its parent, without a gate on the parent, differs in nothing from what the parent's
//! own family has already and gets no entity.

use crate::core::{Access, Model, OwnerKind, Receiver};
use crate::design::Design;
use crate::symbols::{Id, Kind};
use pudding_syntax::ast::{Decl, DeclKind, Entity, Ident, Path, Ref, Root};
use pudding_syntax::visit::{self, Visitor};
use std::collections::BTreeSet;

pub(crate) struct Heir {
    /// Where it lies.
    pub owner: Id,
    pub parent: Id,
    /// It overrides every action that it inherits, instead of none.
    pub overrides: bool,
    pub decl: Decl,
}

impl Heir {
    /// The path of the entity in the extended design.
    pub fn path(&self, d: &Design) -> String {
        let DeclKind::Entity(e) = &self.decl.kind else { unreachable!("an heir is an entity") };
        match d.syms.syms[self.owner].path.as_str() {
            "" => e.name.text.clone(),
            owner => format!("{owner}.{}", e.name.text),
        }
    }
}

pub(crate) fn heirs(d: &Design, m: &Model) -> Vec<Heir> {
    let syms = d.syms;
    let named = named_models(d);
    let gated = |id: Id| syms.syms[id].decl.is_some_and(|x| x.access().is_some());
    // Scopes with a complete list of actions and something behind a gate that is open to their
    // contents, or a name that some rule uses for them.
    let sealed = |id: Id| {
        let by = m.owners.iter().find(|o| o.path == syms.syms[id].path && o.kind != OwnerKind::File);
        by.is_some_and(|o| o.method_seal.is_some())
    };
    let guards = |id: Id| syms.syms[id].items.iter().filter_map(|e| e.sym).any(gated);
    let scopes = (0..syms.syms.len()).filter(|id| d.active[*id]);
    let scopes = scopes.filter(|id| matches!(syms.syms[*id].kind, Kind::Model | Kind::Entity));
    let closed: Vec<Id> = scopes.filter(|id| sealed(*id) && (guards(*id) || named.contains(id))).collect();
    let mut out = vec![];
    for id in (0..syms.syms.len()).filter(|id| d.active[*id]) {
        if syms.entity(id).is_none_or(|e| e.is_finite) {
            continue;
        }
        let around: Vec<Id> = d.scopes(id).skip(1).collect();
        let (file, inner) = around.split_last().expect("a file contains everything");
        let mut places: BTreeSet<Id> = BTreeSet::new();
        if gated(id) {
            places.insert(around[0]);
        }
        if inner.iter().any(|o| gated(*o) || named.contains(o)) || gated(id) {
            places.insert(*file);
        }
        // Inside another scope an heir gets through the gates of its members. If that scope may have actions
        // that nobody has listed, these can do the same.
        for owner in closed.iter().filter(|o| !d.scopes(**o).any(|x| x == id)) {
            places.insert(*owner);
        }
        // A member that one side of the family inherits across a scope is behind the gates of both sides, and
        // only who is inside that scope and an heir as well gets through all of them.
        let line = d.ancestors(id).chain((0..syms.syms.len()).filter(|x| d.active[*x] && d.is_subtype(*x, id)));
        let across = line.flat_map(|x| d.scopes(x).skip(1)).filter(|o| gated(*o) || named.contains(o));
        places.extend(across.filter(|o| !around.contains(o)));
        // One that overrides what it inherits is let through, and lets others in, as its own place and
        // policies have it. That matters beside the parent too if there is a gate on the action.
        let scope = m.owners.iter().find(|o| o.path == syms.syms[id].path && matches!(o.kind, OwnerKind::Entity(_)));
        let actions: Vec<_> = m
            .methods
            .iter()
            .filter(|x| scope.is_some_and(|o| x.owner == o.id) && matches!(x.receiver, Receiver::Instance(_)))
            .collect();
        let mut all: Vec<(Id, bool)> = places.iter().map(|o| (*o, false)).collect();
        if actions.iter().any(|x| x.access != Access::Open) {
            places.insert(around[0]);
        }
        if !actions.is_empty() {
            all.extend(places.iter().map(|o| (*o, true)));
        }
        for (owner, overrides) in all {
            let word = if overrides { "overriding heir" } else { "heir" };
            let name = format!("<{word} of {}>", syms.syms[id].path);
            let span = syms.syms[id].span;
            let decl = Entity {
                access: None,
                is_abstract: true,
                is_final: false,
                is_finite: false,
                name: Ident { text: name, span },
                parent: None,
                body: vec![],
                span,
            };
            let decl = Decl { kind: DeclKind::Entity(decl), notes: vec![], header: span, span };
            out.push(Heir { owner, parent: id, overrides, decl });
        }
    }
    out
}

/// Models that some rule, inventory or formula names. Whether an entity is a member of them matters.
fn named_models(d: &Design) -> BTreeSet<Id> {
    struct Names<'d, 'a> {
        d: &'d Design<'a>,
        scope: Id,
        found: BTreeSet<Id>,
    }
    impl Names<'_, '_> {
        fn add(&mut self, path: &[&str]) {
            let env = self.d.env(self.scope);
            if let Some(id) = self.d.raw(self.scope, path) {
                for id in [id, Design::substitute(&env, id)] {
                    if self.d.syms.syms[id].kind == Kind::Model {
                        self.found.insert(id);
                    }
                }
            }
        }
    }
    impl Visitor for Names<'_, '_> {
        fn decl(&mut self, x: &Decl) {
            // Nested scopes come by themselves.
            if !matches!(x.kind, DeclKind::Model(_) | DeclKind::Entity(_)) {
                visit::walk_decl(self, x)
            }
        }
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
    let mut found = BTreeSet::new();
    for scope in (0..d.syms.syms.len()).filter(|id| d.active[*id]) {
        for e in &d.syms.syms[scope].items {
            let about_design = matches!(
                e.decl.kind,
                DeclKind::Import(_)
                    | DeclKind::Includes(_)
                    | DeclKind::Uses { .. }
                    | DeclKind::RequiresImplementation(_)
            );
            if !about_design {
                let mut names = Names { d, scope, found: std::mem::take(&mut found) };
                names.decl(e.decl);
                found = names.found;
            }
        }
    }
    found
}
