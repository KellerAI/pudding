//! Which operations somebody can use (D61, answers 1 and 19).
//!
//! An operation begins with an external actor who may invoke a method, declared or not, or who acts
//! directly. A goal about steps may hold because nothing can begin. That is a proof, but it shows no
//! service that works, so it is said apart from the verdicts. What is excluded here is excluded whatever
//! the state is; what is not may still never happen.

use crate::acts::target_actor;
use crate::induct::outer_actors;
use crate::layout::Layout;
use crate::observe::dependencies;
use crate::result::{ClaimResult, Kind, Limit};
use pudding_sema::authority::{Actor, Authority, Direct, PlaceKind};
use pudding_sema::core::*;
use std::collections::BTreeSet;

/// Everybody who may act in some step.
fn active(auth: &Authority) -> BTreeSet<Actor> {
    let mut out: BTreeSet<Actor> = outer_actors(auth).into_iter().collect();
    let mut open: Vec<Actor> = out.iter().copied().filter(|a| *a != Actor::External).collect();
    while let Some(a) = open.pop() {
        for b in auth.calls(a).iter().filter_map(|c| target_actor(c.callee)) {
            if out.insert(b) {
                open.push(b);
            }
        }
    }
    out
}

/// What nobody can use or change.
pub(crate) fn unused(m: &Model, auth: &Authority) -> Vec<String> {
    let mut out = vec![];
    let active = active(auth);
    let callable = outer_actors(auth).iter().any(|a| *a != Actor::External);
    let direct = |a: Actor| !auth.changes(a).is_empty() || !auth.creates(a).is_empty() || !auth.emits(a).is_empty();
    if !callable && !m.owners.iter().all(|o| matches!(o.kind, OwnerKind::File)) {
        let rest = if direct(Actor::External) {
            "only direct acts of external actors remain"
        } else {
            "nothing can ever happen after the start"
        };
        out.push(format!("no usable operations: no external actor may invoke any action, declared or not, and {rest}"));
    }
    for x in &m.methods {
        let runs = |id: MethodId| active.contains(&Actor::Method(id));
        if callable && auth.is_runnable(x.id) && !runs(x.id) && !m.is_of_undeclared(x) {
            out.push(format!("unusable: {} can never be invoked", x.path));
        }
    }
    let (mut asked, mut types) = (BTreeSet::new(), BTreeSet::new());
    let goals = m.claims.iter().filter(|c| c.kind == ClaimKind::Requires && c.timing != Timing::World);
    for c in goals {
        dependencies(m, &c.formula, &mut asked, &mut types);
    }
    let relation = |d: Direct| if let PlaceKind::Relation(r) = d.place.kind { Some(r) } else { None };
    let written: BTreeSet<RelId> = active.iter().flat_map(|a| auth.changes(*a)).filter_map(relation).collect();
    for r in asked {
        let stored = !matches!(m.relation(r).definition, Definition::Abstract);
        if stored && auth.is_changeable(r) && !written.contains(&r) {
            let how = "no invocation that an external actor can start, and no external act, changes";
            out.push(format!("constant: {how} {}", m.relation(r).path));
        }
    }
    out
}

/// Say of goals that were not decided whether they depend on an abstract relation that a type nobody
/// declared may implement (D61, answer 2). Its actions may change it, so proofs leave it open. But no
/// such implementation exists, so no history shows one, and nobody is blamed for a change.
pub(crate) fn label_gaps(m: &Model, claims: &mut [ClaimResult]) {
    let layout = Layout::new(m);
    // Implementations to come that may call more than what can be shown.
    let known = Authority::new(m);
    let all = Authority::with(m, known.options().clone().for_proofs());
    let more = |x: &&Method| {
        let a = Actor::Method(x.id);
        known.to_come(a).is_some() && known.is_runnable(x.id) && known.calls(a).len() < all.calls(a).len()
    };
    let to_come: Vec<&str> = m.methods.iter().filter(more).map(|x| x.path.as_str()).collect();
    for r in claims.iter_mut().filter(|r| r.kind != Kind::Method) {
        let Some(gap) = r.limitation.as_mut().filter(|l| l.code == Limit::Induction) else { continue };
        let own = m.claims.iter().filter(|c| c.id == r.id).map(|c| &c.formula);
        if let Some(path) = to_come.iter().find(|path| gap.text.contains(&format!("by {path} "))) {
            gap.text += &format!(
                "; {path} is abstract, and what an undeclared heir that implements it might override or add besides is left open"
            );
        }
        let goals = m.methods.iter().flat_map(|x| &x.contract.requires).filter(|g| g.id == r.id).map(|g| &g.body);
        let (mut read, mut types) = (BTreeSet::new(), BTreeSet::new());
        own.chain(goals).for_each(|e| dependencies(m, e, &mut read, &mut types));
        let open: Vec<&str> =
            read.iter().filter(|r| layout.is_left_open(**r)).map(|r| m.relation(*r).path.as_str()).collect();
        if !open.is_empty() {
            let names = open.join(", ");
            gap.text += &format!(
                "; {names} is abstract, and what an undeclared implementation of it might store and change is left open"
            );
        }
    }
}
