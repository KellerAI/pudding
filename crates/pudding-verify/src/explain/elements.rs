//! The declarations that a proof can rest on and that can be withdrawn one by one.

use crate::judge::withdrawn;
use crate::result::{Options, VerifyError};
use pudding_sema::core::*;
use pudding_util::Span;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Sort {
    /// An `ensures` outside methods.
    Guarantee,
    /// `accepts if` in a method.
    Acceptance,
    /// `rejects if` in a method.
    Guard,
    Promise,
    Result,
    Call,
    Delivery,
    /// `V only …` or `never V …` in a method.
    Bound,
    Frame,
    Block,
    Grant,
    Inventory,
    MethodSeal,
    DescendantSeal,
    /// `final entity`.
    Finality,
    /// `uses C as R`, or the only choice.
    Binding,
}

impl Sort {
    pub fn word(self) -> &'static str {
        match self {
            Sort::Guarantee => "guarantee",
            Sort::Acceptance => "acceptance",
            Sort::Guard => "refusal",
            Sort::Promise => "action guarantee",
            Sort::Result => "result",
            Sort::Call => "required call",
            Sort::Delivery => "required delivery",
            Sort::Bound => "action bound",
            Sort::Frame => "frame",
            Sort::Block => "block",
            Sort::Grant => "grant",
            Sort::Inventory => "direct inventory",
            Sort::MethodSeal => "action seal",
            Sort::DescendantSeal => "descendant seal",
            Sort::Finality => "final entity",
            Sort::Binding => "role binding",
        }
    }

    /// The heading under which explanations list it.
    pub fn group(self) -> &'static str {
        match self {
            Sort::Guarantee => "guarantees",
            Sort::Acceptance
            | Sort::Guard
            | Sort::Promise
            | Sort::Result
            | Sort::Call
            | Sort::Delivery
            | Sort::Bound => "contracts",
            Sort::Frame => "frames",
            Sort::Block | Sort::Grant => "policies",
            Sort::Inventory => "inventories",
            Sort::MethodSeal | Sort::DescendantSeal | Sort::Finality => "seals",
            Sort::Binding => "role bindings",
        }
    }

    /// Withdrawing it can only allow more behavior. A grant is the exception: it is never a
    /// support, and withdrawing one allows less. A binding says what the text means, and another text is
    /// another design.
    pub fn restricts(self) -> bool {
        !matches!(self, Sort::Grant | Sort::Binding)
    }

    /// A bound on what the design contains, as opposed to a rule or a promise.
    pub fn closes(self) -> bool {
        matches!(self, Sort::Inventory | Sort::MethodSeal | Sort::DescendantSeal | Sort::Finality)
    }
}

#[derive(Clone, Debug)]
pub struct Element {
    /// As `--without` takes it. A guarantee with a copy per heir is one element.
    pub id: String,
    pub sort: Sort,
    pub text: String,
    pub assumption: Option<String>,
    pub span: Span,
}

/// Every element once, in the order of the model. Dormant policies are left out.
pub fn elements(m: &Model) -> Vec<Element> {
    let mut seen = BTreeSet::new();
    let mut out = vec![];
    let mut add = |id: &str, sort, text: &str, assumption: Option<&String>, span| {
        if seen.insert(id.to_string()) {
            out.push(Element { id: id.into(), sort, text: text.into(), assumption: assumption.cloned(), span });
        }
    };
    for c in m.claims.iter().filter(|c| c.kind == ClaimKind::Ensures) {
        add(&c.declaration, Sort::Guarantee, &c.text, c.assumption.as_ref(), c.span);
    }
    let policy = |p: &Policy| if p.kind == PolicyKind::Blocks { Sort::Block } else { Sort::Grant };
    for k in m.methods.iter().map(|x| &x.contract) {
        k.accepts.iter().for_each(|c| add(&c.id, Sort::Acceptance, &c.text, c.assumption.as_ref(), c.span));
        k.rejects.iter().for_each(|c| add(&c.id, Sort::Guard, &c.text, c.assumption.as_ref(), c.span));
        k.ensures.iter().for_each(|c| add(&c.id, Sort::Promise, &c.text, c.assumption.as_ref(), c.span));
        k.returns.iter().for_each(|c| add(&c.id, Sort::Result, &c.text, c.assumption.as_ref(), c.span));
        k.frames.iter().for_each(|c| add(&c.id, Sort::Frame, &c.text, c.assumption.as_ref(), c.span));
        k.calls.iter().for_each(|c| add(&c.id, Sort::Call, &c.text, c.assumption.as_ref(), c.span));
        k.emissions.iter().for_each(|c| add(&c.id, Sort::Delivery, &c.text, c.assumption.as_ref(), c.span));
        k.bounds.iter().for_each(|c| add(&c.id, Sort::Bound, &c.text, c.assumption.as_ref(), c.span));
        k.restrictions.iter().for_each(|c| add(&c.id, Sort::Bound, &c.text, c.assumption.as_ref(), c.span));
        k.policies
            .iter()
            .filter(|p| !p.dormant)
            .for_each(|p| add(&p.id, policy(p), &p.text, p.assumption.as_ref(), p.span));
    }
    m.policies
        .iter()
        .filter(|p| !p.dormant)
        .for_each(|p| add(&p.id, policy(p), &p.text, p.assumption.as_ref(), p.span));
    m.inventories.iter().for_each(|i| add(&i.id, Sort::Inventory, &i.text, i.assumption.as_ref(), i.span));
    for r in &m.roles {
        let text = format!("uses {} as {}", r.implementation, r.role);
        add(&r.id, Sort::Binding, &text, None, r.span);
    }
    for s in &m.seals {
        let sort = match s.kind {
            SealKind::Methods { .. } => Sort::MethodSeal,
            SealKind::Descendants { .. } => Sort::DescendantSeal,
            SealKind::Final { .. } => Sort::Finality,
            SealKind::Bound { .. } => Sort::Binding,
        };
        add(&s.id, sort, &s.text, s.assumption.as_ref(), s.span);
    }
    out
}

/// The element that a premise in a proof belongs to: the same id without `@Heir`.
pub fn element_id<'a>(m: &'a Model, premise: &'a str) -> &'a str {
    m.claims.iter().find(|c| c.id == premise).map_or(premise, |c| &c.declaration)
}

/// The same run with everything that is withdrawn named in `without`, by element. It does not know of marked
/// clauses that stay and do not count, so it can prove what `--no-assumptions` refuses.
pub fn explicit(m: &Model, options: &Options) -> Result<Options, VerifyError> {
    let off: BTreeSet<String> = withdrawn(m, options)?.iter().map(|id| element_id(m, id).to_string()).collect();
    Ok(Options {
        without: off.into_iter().collect(),
        no_assumptions: false,
        open_inventories: false,
        ..options.clone()
    })
}
