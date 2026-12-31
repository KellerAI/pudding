//! A target of `pudding check`: the part of a design whose obligations are asked about.
//!
//! A target never changes the design. Participants, policies, premises, consistency and whether
//! actions can finish are those of the whole design; only what is judged and reported is narrower.

use crate::engine::Stop;
use crate::lookup::pick;
use crate::report::TargetKind;
use pudding_sema::core::*;
use pudding_verify::Outcome;
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Focus {
    pub id: String,
    pub kind: TargetKind,
}

/// Whether `id` is `owner` or something declared in it.
fn beneath(owner: &str, id: &str) -> bool {
    id.strip_prefix(owner).is_some_and(|rest| rest.is_empty() || rest.starts_with(['.', '#']))
}

impl Focus {
    pub fn resolve(m: &Model, asked: &str) -> Result<Focus, Stop> {
        let mut all: Vec<(String, Focus)> = vec![];
        let mut seen = BTreeSet::new();
        let mut add = |id: &str, kind| {
            if !id.is_empty() && seen.insert(id.to_string()) {
                all.push((id.into(), Focus { id: id.into(), kind }));
            }
        };
        let models = m.owners.iter().filter(|o| o.active && o.kind == OwnerKind::Model);
        models.for_each(|o| add(&o.path, TargetKind::Model));
        m.types.iter().filter(|t| m.entity(t.id).is_some()).for_each(|t| add(&t.path, TargetKind::Entity));
        m.methods.iter().for_each(|x| add(&x.path, TargetKind::Action));
        m.claims.iter().for_each(|c| add(&c.declaration, TargetKind::Claim));
        let clauses = m.methods.iter().flat_map(|x| x.contract.requires.iter().chain(&x.contract.ensures));
        clauses.for_each(|c| add(&c.id, TargetKind::Claim));
        // One copy of a claim has the ID of the claim before the `@`, and can only be named in full.
        if let Some(c) = m.claims.iter().find(|c| c.id == asked) {
            return Ok(Focus { id: c.id.clone(), kind: TargetKind::Claim });
        }
        pick("model, entity, action or claim", asked, all)
    }

    /// IDs of the claims, clauses and actions that the target owes. Constraints of its own are listed
    /// with them, as in a whole design.
    fn obligations(&self, m: &Model) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        match self.kind {
            TargetKind::Claim => out.extend([self.id.clone()]),
            TargetKind::Action => {
                m.methods.iter().filter(|x| x.path == self.id).for_each(|x| action(x, &mut out));
            }
            TargetKind::Entity | TargetKind::Model => {
                out.extend(m.claims.iter().filter(|c| beneath(&self.id, &c.declaration)).map(|c| c.id.clone()));
                // An entity also owes what it inherits, wherever that is declared.
                let own: Vec<TypeId> = m.types.iter().filter(|t| beneath(&self.id, &t.path)).map(|t| t.id).collect();
                let inherited = m.claims.iter().filter(|c| c.covers.concrete.iter().any(|t| own.contains(t)));
                out.extend(inherited.map(|c| c.id.clone()));
                m.methods.iter().filter(|x| beneath(&self.id, &x.path)).for_each(|x| action(x, &mut out));
            }
        }
        out
    }

    /// Leave only the target's own results. What concerns the whole design stays.
    pub fn narrow(&self, m: &Model, o: &mut Outcome) {
        if self.kind == TargetKind::Claim {
            return;
        }
        let owed = self.obligations(m);
        let bare = |id: &str| id.split_once('@').map_or(id.to_string(), |(d, _)| d.to_string());
        let declared: BTreeSet<String> = owed.iter().map(|id| bare(id)).collect();
        o.claims.retain(|c| owed.contains(&c.id));
        o.not_applicable.retain(|id| owed.contains(id));
        o.dependency_checks.retain(|c| declared.contains(&bare(&c.claim)));
    }
}

/// An action owes its contract, all of it, and that it can keep it.
fn action(x: &Method, out: &mut BTreeSet<String>) {
    out.insert(x.path.clone());
    out.extend(x.contract.requires.iter().chain(&x.contract.ensures).map(|c| c.id.clone()));
}
