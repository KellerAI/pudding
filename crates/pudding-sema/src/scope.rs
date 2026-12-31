//! `pudding scope` as text: what is in the selected design and what each name turned into.

use crate::core::*;
use std::fmt::Write;

impl Model {
    /// Every section, in a fixed order. Empty sections are left out.
    pub fn scope_text(&self) -> String {
        let root = if self.root_name.is_empty() {
            format!("file {}", self.files.first().map(String::as_str).unwrap_or_default())
        } else {
            format!("model {}", self.root_name)
        };
        let mut out = format!("root: {root}\n");
        for (title, lines) in [
            ("owners", self.owner_lines()),
            ("participants", self.participant_lines()),
            ("role choices", self.role_lines()),
            ("policies", self.policy_lines()),
            ("inventories", self.inventory_lines()),
            ("seals", self.seals.iter().map(|x| format!("{}: {}", x.id, x.text)).collect()),
        ] {
            if !lines.is_empty() {
                let _ = write!(out, "\n{title}:\n");
                lines.iter().for_each(|l| {
                    let _ = writeln!(out, "  {l}");
                });
            }
        }
        out
    }

    fn shown<'a>(&'a self, o: &'a Owner) -> &'a str {
        if o.path.is_empty() {
            &self.files[o.file.0 as usize]
        } else {
            &o.path
        }
    }

    /// Files, models and entities with their gates and methods.
    pub fn owner_lines(&self) -> Vec<String> {
        let line = |o: &Owner| {
            let kind = match o.kind {
                OwnerKind::File => "file",
                OwnerKind::Model => "model",
                OwnerKind::Entity(_) => "entity",
            };
            let gate = if o.access == Access::Open { String::new() } else { format!("{} ", o.access.word()) };
            let mut text = format!("{gate}{kind} {}", self.shown(o));
            if !o.active {
                text += if o.access == Access::Open { " (not active)" } else { " (not active, but its gate counts)" };
            }
            let methods: Vec<_> =
                self.methods.iter().filter(|m| m.owner == o.id).map(|m| self.method_note(m)).collect();
            if !methods.is_empty() {
                text += &format!(": {}", methods.join(", "));
            }
            let may_have_methods = match o.kind {
                OwnerKind::File => false,
                OwnerKind::Model => true,
                OwnerKind::Entity(t) => self.entity(t).is_some_and(|e| !e.is_finite),
            };
            if o.active && may_have_methods && o.method_seal.is_none() {
                text += if methods.is_empty() { ": unknown actions possible" } else { ", and unknown actions" };
            }
            text
        };
        let there = |o: &&Owner| !matches!(o.kind, OwnerKind::Entity(t) if !self.is_there(t));
        self.owners.iter().filter(there).map(line).collect()
    }

    fn method_note(&self, m: &Method) -> String {
        let name = &self.slot(m.slot).name;
        match m.declared_by == m.owner {
            true => name.clone(),
            false => format!("{name} (from {})", self.owner(m.declared_by).path),
        }
    }

    /// Types with their concrete members.
    pub fn participant_lines(&self) -> Vec<String> {
        let line = |t: &TypeDef| match &t.kind {
            TypeKind::Enum(variants) => format!("enum {}: {}", t.path, variants.join(", ")),
            TypeKind::Entity(e) => {
                let kind = match (e.is_abstract, e.is_finite) {
                    _ if e.is_undeclared => {
                        let family = e.parent.map(|p| self.ty(p).path.as_str()).unwrap_or_default();
                        return format!("{}: undeclared descendants of {family} there", t.path);
                    }
                    (true, true) => "abstract finite entity",
                    (true, false) => "abstract entity",
                    (false, true) => "finite entity",
                    (false, false) => "entity",
                };
                let mut members: Vec<_> =
                    e.concrete.iter().filter(|c| **c != t.id).map(|c| self.ty(*c).path.clone()).collect();
                if e.unknown_descendants {
                    members.push("unknown descendants".into());
                }
                let members = if members.is_empty() { String::new() } else { format!(": {}", members.join(", ")) };
                format!("{kind} {}{members}", t.path)
            }
        };
        self.types.iter().filter(|t| self.is_there(t.id)).map(line).collect()
    }

    pub fn role_lines(&self) -> Vec<String> {
        let line = |r: &RoleChoice| {
            let scope = self.shown(self.owner(r.scope));
            format!("{} = {} in {scope} ({})", r.role, r.implementation, r.origin.word())
        };
        self.roles.iter().map(line).collect()
    }

    /// Every policy, those of methods included, with what its selectors cover.
    pub fn policy_lines(&self) -> Vec<String> {
        let mut own: Vec<&Policy> = self.policies.iter().collect();
        for p in self.methods.iter().flat_map(|m| &m.contract.policies) {
            // Heirs repeat inherited policies.
            if !own.iter().any(|o| o.id == p.id) {
                own.push(p);
            }
        }
        let mut out = vec![];
        for p in own {
            let dormant = if p.dormant { " (dormant)" } else { "" };
            out.push(format!("{}: {}{dormant}", p.id, p.text));
            if let Subject::Selector(x) = &p.subject {
                out.push(format!("  actors: {}", self.matches_text(&x.pattern.matches)));
            }
            out.push(format!("  targets: {}", self.matches_text(&p.target.pattern.matches)));
            if !p.unreachable.is_empty() {
                out.push(format!("  not opened: {}", p.unreachable.join(", ")));
            }
            for (what, paths) in p.contribution.iter().map(|c| ("opens", &c.opens)) {
                if !paths.is_empty() {
                    out.push(format!("  {what}: {}", paths.join(", ")));
                }
            }
            if let Some(r) = &p.review {
                let some: Vec<String> = r.covers.iter().filter(|c| c.contains(" on ")).cloned().collect();
                for (what, all) in [
                    ("covered on some objects only", &some),
                    ("`self` is one object for", &r.tied),
                    ("`self` is any object for, since they run on none", &r.untied),
                    ("excepted, and perhaps admitted all the same", &r.unsure),
                ] {
                    if !all.is_empty() {
                        out.push(format!("  {what}: {}", all.join(", ")));
                    }
                }
            }
        }
        out
    }

    pub fn inventory_lines(&self) -> Vec<String> {
        self.inventories.iter().map(|i| format!("{}: {}", i.id, i.text)).collect()
    }

    /// The declarations that a selector expands to.
    pub fn matches_text(&self, m: &Matches) -> String {
        let mut items: Vec<String> = vec![];
        items.extend(m.methods.iter().map(|x| self.method(*x).path.clone()));
        items.extend(m.relations.iter().map(|x| {
            let r = self.relation(*x);
            self.member_text(&r.path, r.mutable, None)
        }));
        items.extend(m.effects.iter().map(|x| self.effect(*x).path.clone()));
        items.extend(m.types.iter().map(|x| self.ty(*x).path.clone()));
        items.extend(m.open_owners.iter().map(|x| format!("unknown actions of {}", self.shown(self.owner(*x)))));
        if m.external {
            items.push("external actors".into());
        }
        if items.is_empty() {
            "nothing".into()
        } else {
            items.join(", ")
        }
    }
}
