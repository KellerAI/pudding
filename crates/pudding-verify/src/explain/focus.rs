//! What a history is about, read from its worlds and from the text of its steps.

use crate::replay::StepText;
use crate::search::Counterexample;
use pudding_sema::authority::Actor;
use pudding_sema::core::*;
use std::collections::BTreeSet;

/// The decisive action of a counterexample.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Focus {
    /// Who runs in the last step, the outer actor first. Empty at a start.
    pub actors: Vec<Actor>,
    /// Relations that the last step changes for objects that were there before.
    pub written: Vec<RelId>,
    /// Types of the objects it introduces.
    pub born: Vec<TypeId>,
}

/// One line of a step.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum Line {
    Runs(Actor),
    Other(String),
}

/// The lines of a step with their depth. The outer invocation has depth 0.
pub(super) fn lines(m: &Model, s: &StepText) -> Vec<(usize, Line)> {
    let one = |text: &str| actor_in(m, text).map_or_else(|| Line::Other(text.into()), Line::Runs);
    let inner = s.events.iter().map(|e| {
        let text = e.trim_start();
        (1 + (e.len() - text.len()) / 2, one(text))
    });
    std::iter::once((0, one(&s.title))).chain(inner).collect()
}

/// The actor whose invocation a line announces.
fn actor_in(m: &Model, text: &str) -> Option<Actor> {
    if text.contains(" := ") || text.starts_with("introduces ") {
        return None;
    }
    if text.starts_with("an external actor") {
        return Some(Actor::External);
    }
    if let Some(rest) = text.strip_prefix("an undeclared action of ") {
        let owner = rest.split(" on ").next().and_then(|r| r.split(" returns ").next())?;
        let path = if owner == "the file" { "" } else { owner };
        return m.owners.iter().find(|o| o.path == path).map(|o| Actor::Unknown(o.id));
    }
    let named = |x: &&Method| {
        text.strip_prefix(x.path.as_str()).is_some_and(|rest| rest.starts_with(" on ") || rest.starts_with('('))
    };
    m.methods.iter().find(named).map(|x| Actor::Method(x.id))
}

/// The last step of a counterexample, or nothing for a single world.
pub fn focus(m: &Model, x: &Counterexample) -> Focus {
    let mut out = Focus::default();
    let (Some(step), [.., before, after]) = (x.steps.last(), x.worlds.as_slice()) else { return out };
    for (_, line) in lines(m, step) {
        if let Line::Runs(a) = line {
            if !out.actors.contains(&a) {
                out.actors.push(a);
            }
        }
    }
    let changed = before.facts.iter().filter(|(k, v)| after.facts.get(*k).is_some_and(|now| now != *v));
    out.written = changed.map(|((r, _), _)| *r).collect::<BTreeSet<_>>().into_iter().collect();
    // Without this, a value that is written and restored would be lost.
    for r in m.relations.iter().filter(|r| {
        step.events.iter().any(|e| {
            e.trim_start().strip_prefix(r.path.as_str()).is_some_and(|t| t.starts_with('(') && t.contains(" := "))
        })
    }) {
        if !out.written.contains(&r.id) {
            out.written.push(r.id);
        }
    }
    let born = after.objects.iter().filter(|o| !before.objects.iter().any(|b| b.elem == o.elem));
    let types: BTreeSet<TypeId> =
        born.filter_map(|o| m.types.iter().find(|t| t.path == o.entity)).map(|t| t.id).collect();
    out.born = types.into_iter().collect();
    out
}

/// Actors that a text names, as in "one step by Queue.push may break it".
pub fn mentioned(m: &Model, text: &str) -> Vec<Actor> {
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '.';
    let named = |path: &str| {
        !path.is_empty()
            && text.match_indices(path).any(|(i, _)| {
                let rest = &text[i + path.len()..];
                !text[..i].ends_with(word)
                    && !rest.starts_with(|c: char| word(c) && c != '.')
                    && !rest.strip_prefix('.').is_some_and(|r| r.starts_with(word))
            })
    };
    let methods = m.methods.iter().filter(|x| named(&x.path)).map(|x| Actor::Method(x.id));
    let unknown =
        m.owners.iter().filter(|o| named(&format!("unknown actions of {}", o.path))).map(|o| Actor::Unknown(o.id));
    let external = text.contains("external actor").then_some(Actor::External);
    methods.chain(unknown).chain(external).collect()
}
