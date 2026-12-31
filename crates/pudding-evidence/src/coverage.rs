//! Which claims have evidence, and which requirements are met.

use crate::pattern::{evidence_text, matches, requirement_text};
use crate::protocol::Coverage;
use crate::subject::{bare, clauses, Selected};
use crate::{Gap, ItemResult, RequirementResult, RequirementStatus, Status};
use pudding_sema::core::*;
use pudding_syntax::ast::{CheckKind, ClaimKind};
use std::collections::{BTreeMap, BTreeSet};

/// A kind of statement that a proof can rest on and that only evidence can connect to a system. A new
/// kind of premise is one more variant here, its row in [`Premise::needs`], and its ids in [`nodes`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Premise {
    /// An `ensures` outside actions.
    Guarantee,
    /// A clause of an action contract.
    Clause,
    /// `permits` or `blocks`.
    Policy,
    /// `closed`: these are all who act directly.
    Inventory,
    /// `closes`: these are all the actions or descendants.
    Seal,
    /// `final entity`: nothing extends it.
    Finality,
    /// `uses C as R`: the design commits to this. There is nothing in the world to check, and receipts are for
    /// the same bindings only.
    Binding,
}

impl Premise {
    /// The least coverage that supports it. A sample cannot show that a list is complete.
    pub fn needs(self) -> Coverage {
        match self {
            Premise::Guarantee | Premise::Clause | Premise::Policy | Premise::Binding => Coverage::Sampled,
            Premise::Inventory | Premise::Seal | Premise::Finality => Coverage::Exhaustive,
        }
    }
    /// Whether `--require-evidence` asks for evidence even if no proof uses it.
    fn stands_alone(self) -> bool {
        !matches!(self, Premise::Policy | Premise::Binding)
    }
}

/// The verified proofs of one goal.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Proofs {
    /// For each proof, the ids it rests on: claims, clauses, policies, inventories and seals. They may
    /// carry `@Heir`. A proof from the declarations alone has an empty list, which says that nothing
    /// external is needed; a goal without proof has no entry in the [`SupportMap`] at all.
    pub verified: Vec<Vec<String>>,
    pub others: Others,
}

/// What is known about proofs that are not listed.
#[derive(Clone, Debug, Default, PartialEq)]
pub enum Others {
    #[default]
    NotSearched,
    /// There is none that does without what lacks evidence.
    None,
    /// The search ended without an answer.
    Unresolved(String),
}

impl From<Vec<String>> for Proofs {
    fn from(one: Vec<String>) -> Proofs {
        Proofs { verified: vec![one], others: Others::NotSearched }
    }
}

/// The goals that were proved, by id. Goals that were not must be absent.
pub type SupportMap = BTreeMap<String, Proofs>;

/// What became of a goal when premises were withdrawn.
#[derive(Clone, Debug, PartialEq)]
pub enum Retry {
    /// Proved without them. The ids that this proof rests on.
    Proof(Vec<String>),
    /// Refuted, so every proof needs one of them.
    NoProof,
    Unresolved(String),
}

/// Prove the goals again without these premises.
pub type Search<'a> = dyn Fn(&[String]) -> BTreeMap<String, Retry> + 'a;

/// A goal that inherits its coverage from a proof.
#[derive(Clone, Debug, PartialEq)]
pub struct Covered {
    pub id: String,
    /// What that proof rests on. Empty if it needs nothing beyond the declarations.
    pub via: Vec<String>,
}

impl Covered {
    pub fn text(&self) -> String {
        match self.via.as_slice() {
            [] => "proved without external premises".into(),
            via => format!("covered via {}", via.join(", ")),
        }
    }
}

/// Something that evidence can cover.
struct Node {
    id: String,
    /// Id that annotations and supports may use instead.
    declaration: String,
    /// `None` for a goal, which can follow from others.
    premise: Option<Premise>,
}

fn nodes(model: &Model) -> Vec<Node> {
    let mut out = vec![];
    let mut seen = BTreeSet::new();
    let mut add = |id: &str, premise| {
        if seen.insert(id.to_string()) {
            out.push(Node { id: id.into(), declaration: bare(id).into(), premise });
        }
    };
    for c in &model.claims {
        add(&c.id, (c.kind != ClaimKind::Requires).then_some(Premise::Guarantee));
    }
    for m in &model.methods {
        let goals: BTreeSet<&str> = m.contract.requires.iter().map(|c| c.id.as_str()).collect();
        for c in clauses(&m.contract) {
            add(c.id, (!goals.contains(c.id)).then_some(Premise::Clause));
        }
    }
    model.inventories.iter().for_each(|i| add(&i.id, Some(Premise::Inventory)));
    model.roles.iter().for_each(|r| add(&r.id, Some(Premise::Binding)));
    for s in &model.seals {
        add(&s.id, Some(if s.kind.is_inventory() { Premise::Seal } else { Premise::Finality }));
    }
    let own = model.methods.iter().flat_map(|m| &m.contract.policies);
    model.policies.iter().chain(own).for_each(|p| add(&p.id, Some(Premise::Policy)));
    out
}

/// Ids of everything that wants evidence, in source order.
pub(crate) fn claim_ids(model: &Model) -> Vec<String> {
    let wanted = nodes(model).into_iter().filter(|n| n.premise.is_none_or(Premise::stands_alone));
    wanted.map(|n| n.id).collect()
}

/// Which claims the evidence of a run covers, directly or through proofs.
pub(crate) struct Cover<'a> {
    model: &'a Model,
    nodes: Vec<Node>,
    results: Vec<ItemResult>,
    proofs: SupportMap,
    /// For what is covered through a proof, that proof.
    covered: BTreeMap<String, Option<Vec<String>>>,
}

impl<'a> Cover<'a> {
    pub fn new(model: &'a Model, results: &[ItemResult], proofs: &SupportMap) -> Cover<'a> {
        let mut out = Cover {
            model,
            nodes: nodes(model),
            results: results.to_vec(),
            proofs: proofs.clone(),
            covered: BTreeMap::new(),
        };
        for n in &out.nodes {
            let enough = |c| c == Coverage::Exhaustive || n.premise.is_none_or(|p| p.needs() == Coverage::Sampled);
            if n.premise == Some(Premise::Binding) || out.evidence(n).is_some_and(enough) {
                out.covered.insert(n.id.clone(), None);
            }
        }
        // Least fixed point: claims that only support each other stay uncovered. A proof counts if
        // everything it rests on is covered at once.
        loop {
            let mut new = vec![];
            for n in out.nodes.iter().filter(|n| n.premise.is_none() && !out.covered.contains_key(&n.id)) {
                let full = |p: &&Vec<String>| p.iter().all(|id| out.has(id));
                if let Some(p) = out.known(n).into_iter().flat_map(|k| &k.verified).find(full) {
                    new.push((n.id.clone(), Some(p.clone())));
                }
            }
            if new.is_empty() {
                return out;
            }
            out.covered.extend(new);
        }
    }

    /// The best coverage among the passing checks attached to it.
    fn evidence(&self, n: &Node) -> Option<Coverage> {
        let header = Self::header(n);
        let at = |id: &str| {
            let own = self.results.iter().filter(|i| i.id == id && i.status == Status::Passed);
            let found: Vec<Coverage> = own.filter_map(|i| i.coverage).collect();
            found.iter().copied().find(|c| *c == Coverage::Exhaustive).or(found.first().copied())
        };
        at(&n.declaration).or_else(|| at(header?))
    }

    /// The declaration whose evidence speaks for a node that has no line of its own: a singular `given` for
    /// its uniqueness (Q17e), the header of a final entity for finality (D94).
    fn header(n: &Node) -> Option<&str> {
        n.declaration.strip_suffix("#given").or_else(|| n.declaration.strip_suffix("#final"))
    }

    fn known(&self, n: &Node) -> Option<&Proofs> {
        self.proofs.get(&n.id).or_else(|| self.proofs.get(&n.declaration))
    }

    /// Whether an id in a proof is covered. An id without `@Heir` stands for all its copies. One that
    /// this layer does not know never is.
    fn has(&self, id: &str) -> bool {
        if self.nodes.iter().any(|n| n.id == id) {
            return self.covered.contains_key(id);
        }
        let mut copies = self.nodes.iter().filter(|n| n.declaration == bare(id)).peekable();
        copies.peek().is_some() && copies.all(|n| self.covered.contains_key(&n.id))
    }

    /// Goals in the selection that were proved from something without evidence.
    pub fn unsupported(&self, selected: &Selected) -> Vec<String> {
        let open = |n: &&Node| {
            let known = self.known(n).is_some_and(|k| !k.verified.is_empty() && k.others != Others::None);
            n.premise.is_none() && known && selected.has(&n.id) && !self.covered.contains_key(&n.id)
        };
        self.nodes.iter().filter(open).map(|n| n.id.clone()).collect()
    }

    pub fn uncovered_premises(&self) -> impl Iterator<Item = String> + '_ {
        let open = self.nodes.iter().filter(|n| n.premise.is_some() && !self.covered.contains_key(&n.id));
        open.map(|n| n.declaration.clone())
    }

    /// The proofs that count: for a covered goal the one that covers it, for another all of them.
    pub fn relied_on(&self) -> SupportMap {
        let one = |(id, all): (&String, &Proofs)| match self.covered.get(id) {
            Some(Some(proof)) => (id.clone(), Proofs::from(proof.clone())),
            _ => (id.clone(), all.clone()),
        };
        self.proofs.iter().map(one).collect()
    }

    pub fn covered(&self, selected: &Selected) -> Vec<Covered> {
        let one = |n: &Node| {
            let via = self.covered.get(&n.id)?.clone()?;
            selected.has(&n.id).then(|| Covered { id: n.id.clone(), via })
        };
        self.nodes.iter().filter_map(one).collect()
    }

    pub fn gaps(&self, selected: &Selected) -> Vec<Gap> {
        let alone = |n: &&Node| n.premise.is_none_or(Premise::stands_alone);
        let open = |n: &&Node| selected.has(&n.id) && !self.covered.contains_key(&n.id);
        let gap = |n: &Node| Gap { id: n.id.clone(), required: false, detail: self.detail(n) };
        self.nodes.iter().filter(alone).filter(open).map(gap).collect()
    }

    fn detail(&self, n: &Node) -> String {
        let of = |r: &&ItemResult| r.id == n.declaration || Self::header(n) == Some(&r.id);
        let complete = n.premise.is_some_and(|p| p.needs() == Coverage::Exhaustive);
        if complete && self.evidence(n).is_some() {
            return match n.premise {
                Some(Premise::Finality) => "sampled evidence cannot show that nothing extends it",
                _ => "sampled evidence cannot show that the list is complete",
            }
            .to_string();
        }
        let bad = |r: &&ItemResult| r.kind == CheckKind::Shell && r.status != Status::Passed;
        if let Some(r) = self.results.iter().filter(of).find(bad) {
            return format!("its evidence is {}", r.status.name());
        }
        if self.results.iter().any(|r| of(&r)) {
            return "a citation shows only that text is present".into();
        }
        if n.premise.is_none() {
            return self.without_support(n);
        }
        let assumed = |a: &Annotation| a.target == n.declaration && matches!(a.kind, AnnotationKind::Assumption(_));
        if self.model.annotations.iter().any(assumed) {
            return "an assumption supplies no evidence".into();
        }
        if complete {
            match n.premise {
                Some(Premise::Finality) => "no receipt for the entity header".into(),
                _ => "no receipt for this inventory".into(),
            }
        } else {
            "no evidence supplied".into()
        }
    }

    /// Why no proof covers a goal.
    fn without_support(&self, n: &Node) -> String {
        let Some(known) = self.known(n).filter(|k| !k.verified.is_empty()) else {
            return "no evidence supplied, and no proof is known that could stand for it".into();
        };
        let missing = |p: &Vec<String>| {
            let list: Vec<&str> = p.iter().filter(|id| !self.has(id)).map(String::as_str).collect();
            list.join(", ")
        };
        let mut out = format!("rests on {} without evidence", missing(&known.verified[0]));
        for p in &known.verified[1..] {
            out += &format!("; another proof rests on {}", missing(p));
        }
        match &known.others {
            Others::NotSearched => {}
            Others::None => out += "; it is refuted once everything without evidence is withdrawn",
            Others::Unresolved(why) => out += &format!("; unresolved whether it can be proved without: {why}"),
        }
        out
    }
}

/// A requirement with the declarations that owe the evidence.
pub(crate) struct Requirement<'a> {
    annotation: &'a Annotation,
    any_of: &'a [EvidenceCheck],
    pub providers: BTreeSet<String>,
}

impl Requirement<'_> {
    pub fn target(&self) -> &str {
        &self.annotation.target
    }
}

pub(crate) fn requirements(model: &Model) -> Vec<Requirement<'_>> {
    let mut out = vec![];
    for a in &model.annotations {
        let AnnotationKind::RequiresEvidence { any_of, providers } = &a.kind else { continue };
        let mut owed: BTreeSet<String> = providers.iter().cloned().collect();
        let mut elsewhere = !owed.is_empty();
        // The methods that objects run owe what the declarations they override owe. A method that
        // every concrete heir overrides runs nowhere and owes nothing.
        for m in model.methods.iter().filter(|m| m.declaration == a.target) {
            elsewhere = true;
            let runs = |h: &&Method| {
                let ty = h.ty.and_then(|t| model.entity(t));
                h.lineage.contains(&m.declared_by) && !h.is_abstract && ty.is_none_or(|e| !e.is_abstract)
            };
            let heirs = model.slot(m.slot).implementations.iter().map(|h| model.method(*h));
            owed.extend(heirs.filter(runs).map(|h| h.declaration.clone()));
        }
        let entity = model.types.iter().find(|t| t.path == a.target).and_then(|t| model.entity(t.id));
        if let Some(e) = entity {
            elsewhere |= e.is_abstract;
            owed.extend(e.concrete.iter().map(|t| model.ty(*t).path.clone()));
        }
        let relation = model.relations.iter().find(|r| r.path == a.target);
        elsewhere |= relation.is_some_and(|r| matches!(r.definition, Definition::Abstract));
        if !elsewhere {
            owed.insert(a.target.clone());
        }
        out.push(Requirement { annotation: a, any_of, providers: owed });
    }
    out
}

/// Compare requirements with supplied evidence. `results` holds the items that were evaluated.
pub(crate) fn check(model: &Model, requirement: &Requirement, results: &[ItemResult]) -> Vec<RequirementResult> {
    let text = requirement_text(requirement.any_of);
    let target = requirement.target().to_string();
    let result = |provider: Option<&String>, status, detail| RequirementResult {
        id: target.clone(),
        provider: provider.cloned(),
        requirement: text.clone(),
        status,
        detail,
        span: requirement.annotation.span,
    };
    if requirement.providers.is_empty() {
        let detail = "nothing in this design implements it".to_string();
        return vec![result(None, RequirementStatus::NoProvider, detail)];
    }
    let one = |provider: &String| {
        let supplied = model.annotations.iter().filter(|a| a.target == *provider);
        let matching: Vec<String> = supplied
            .filter_map(|a| match &a.kind {
                AnnotationKind::Evidence { exhaustive, check }
                    if requirement.any_of.iter().any(|p| matches(p, check)) =>
                {
                    Some(evidence_text(*exhaustive, check))
                }
                _ => None,
            })
            .collect();
        if matching.is_empty() {
            let detail = format!("needs {text}, required by {target}");
            return result(Some(provider), RequirementStatus::Unmet, detail);
        }
        let found = results.iter().filter(|r| r.id == *provider && matching.contains(&r.annotation));
        let states: Vec<Status> = found.map(|r| r.status).collect();
        if states.contains(&Status::Passed) {
            return result(Some(provider), RequirementStatus::Met, matching.join(", "));
        }
        let state = states.first().map_or("not evaluated", |s| s.name());
        result(Some(provider), RequirementStatus::Unpassed, format!("{} is {state}", matching[0]))
    };
    requirement.providers.iter().map(one).collect()
}
