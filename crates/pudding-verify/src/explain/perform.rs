//! Whether some bounded history takes a route: these actors, each invoked directly by the one
//! before, and the last one performs the action itself.

use super::focus::{lines, Line};
use crate::encode::{Encoding, Res};
use crate::engine::Engine;
use crate::judge::{withdrawn, Run};
use crate::patience;
use crate::replay::StepText;
use crate::result::{Limit, Limitation, Options, Outcome, Status, VerifyError};
use crate::search::Counterexample;
use crate::trace::{History, Hunt, Hunted, Setting};
use pudding_sema::authority::{Actor, Target};
use pudding_sema::core::*;
use pudding_smt::Term;
use std::collections::BTreeMap;

/// The result of looking for a route.
#[derive(Clone, Debug, PartialEq)]
pub enum Performed {
    /// A history from an admitted start, checked by replay, whose last step takes the route.
    Seen(Box<Counterexample>),
    /// The reason. Never a proof that no history does.
    NotSeen(String),
}

pub struct Performer<'m> {
    m: &'m Model,
    hunt: Hunt<'m>,
    /// Constraints that could not be used.
    omitted: Vec<String>,
    /// The search failed internally and its state is not to be used again.
    failed: Option<Limitation>,
}

impl<'m> Performer<'m> {
    /// `options` has to outlive the search.
    pub fn new(m: &'m Model, options: &'m Options) -> Result<Performer<'m>, VerifyError> {
        let made = crate::shield::shielded(|| patience::with(options.timeout, || Performer::prepared(m, options)));
        made.unwrap_or_else(|why| Err(VerifyError::Limit(why)))
    }

    fn prepared(m: &'m Model, options: &'m Options) -> Result<Performer<'m>, VerifyError> {
        let engine = Engine::new(m, options, withdrawn(m, options)?)?;
        let mut run = Run { engine, steps: &crate::steps::Steps::default(), results: BTreeMap::new() };
        let bindings: Vec<&Claim> = m.claims.iter().filter(|c| matches!(c.scope, ClaimScope::Given(_))).collect();
        run.judge(&bindings)?;
        let (_, omitted) = run.engine.constraints();
        Ok(Performer { m, hunt: Hunt::new(crate::steps::setting(&run.engine)), omitted, failed: None })
    }

    /// Run a search. After a defect that panics, nothing is found any more.
    fn shielded<T>(
        &mut self,
        search: impl FnOnce(&mut Self) -> Result<T, VerifyError>,
        lost: impl FnOnce(&Limitation) -> T,
    ) -> Result<T, VerifyError> {
        if self.failed.is_none() {
            match crate::shield::shielded(|| patience::with(self.hunt.set.timeout, || search(self))) {
                Ok(out) => return out,
                Err(why) => self.failed = Some(why),
            }
        }
        Ok(lost(self.failed.as_ref().expect("it failed")))
    }

    /// Look for a history whose last step takes the route.
    pub fn route(&mut self, actors: &[Actor], target: Target) -> Result<Performed, VerifyError> {
        let lost = |why: &Limitation| Performed::NotSeen(format!("{} ({})", why.text, why.code.code()));
        self.shielded(|s| s.search(actors, target), lost)
    }

    fn search(&mut self, actors: &[Actor], target: Target) -> Result<Performed, VerifyError> {
        if !self.omitted.is_empty() {
            let why = format!(
                "not all constraints could be used: {} ({})",
                self.omitted.join(", "),
                Limit::Constraint.code()
            );
            return Ok(Performed::NotSeen(why));
        }
        let mut methods: Vec<MethodId> =
            actors.iter().filter_map(|a| if let Actor::Method(x) = a { Some(*x) } else { None }).collect();
        if let Target::Method(x) = target {
            methods.push(x);
        }
        let wanted = |h: &History<'m>, set: &Setting<'m>, k: usize| -> Res<Term> {
            let mut all = methods.iter().map(|x| h.some_visit(set, k, &[*x], None, false)).collect::<Res<Vec<_>>>()?;
            all.push(changes(h, k, target));
            Ok(Term::and(all))
        };
        let found = self.hunt.find(1, &wanted)?;
        let left = self.hunt.left_out();
        let left = if left.is_empty() { String::new() } else { format!("; not tried: {}", left.join(", ")) };
        Ok(Performed::NotSeen(match found {
            Hunted::Found(h) => {
                if takes(self.m, h.steps().last().expect("at least one step"), actors, target) {
                    let shown = Counterexample {
                        bindings: vec![],
                        worlds: h.worlds().to_vec(),
                        steps: h.steps().to_vec(),
                        note: None,
                    };
                    return Ok(Performed::Seen(Box::new(shown)));
                }
                format!("the search ends with the first history it finds, and that one takes another route{left}")
            }
            Hunted::Nothing(k) => {
                format!(
                    "no history of up to {k} steps and {} objects per type does so ({}){left}",
                    self.hunt.set.scope,
                    Limit::Bound.code()
                )
            }
            Hunted::Unknown(why) => format!("the search was not finished: {why} ({})", Limit::Solver.code()),
            Hunted::Broken(why) => {
                format!("a history was found, but running it failed: {why} ({})", Limit::Replay.code())
            }
            Hunted::Blocked(why) => format!("cannot be searched for: {}", crate::engine::blocked_text(self.m, &why)),
        }))
    }

    /// Whether some history has a successful invocation of the method.
    pub fn succeeds(&mut self, x: MethodId) -> Result<bool, VerifyError> {
        if !self.omitted.is_empty() {
            return Ok(false);
        }
        let search = |s: &mut Self| {
            Ok(matches!(s.hunt.find(1, &|h, set, k| h.some_visit(set, k, &[x], None, false))?, Hunted::Found(_)))
        };
        self.shielded(search, |_| false)
    }
}

/// Step `k` leaves a trace of the action, as far as worlds show one.
fn changes(h: &History, k: usize, target: Target) -> Term {
    let (before, after) = (h.world(k - 1), h.world(k));
    match target {
        Target::Relation(r) => Term::or(h.enc.rows(r).into_iter().map(|row| {
            let xs: Vec<_> = row.iter().map(|e| h.enc.element(*e)).collect();
            // Facts about what does not exist may differ freely and mean nothing.
            let mut all: Vec<Term> = xs.iter().map(|x| h.enc.live(before, x)).collect();
            all.push(Term::not(Term::iff(h.enc.tuple(r, before, &xs), h.enc.tuple(r, after, &xs))));
            Term::and(all)
        })),
        Target::New(t) => {
            let own =
                h.enc.all_slots().into_iter().filter(|e| matches!(e, crate::encode::Elem::Object(c, _) if c.ty() == t));
            Term::or(own.map(|e| {
                let x = h.enc.element(e);
                Term::and([h.enc.live(after, &x), Term::not(h.enc.live(before, &x))])
            }))
        }
        Target::Method(_) | Target::Unknown(_) | Target::Effect(_) => Term::tru(),
    }
}

/// The step has the actors nested directly in each other, and the action directly in the last.
fn takes(m: &Model, step: &StepText, actors: &[Actor], target: Target) -> bool {
    let all = lines(m, step);
    // Lines directly inside line `i`.
    let inside = |i: usize| {
        let depth = all[i].0;
        let own = all[i + 1..].iter().take_while(move |(d, _)| *d > depth).enumerate();
        own.filter(move |(_, (d, _))| *d == depth + 1).map(move |(j, (_, line))| (i + 1 + j, line))
    };
    // Whatever starts a step is invoked from outside. A step that combines several starts them all.
    let outer: Vec<usize> =
        if all[0].1 == Line::Runs(Actor::External) { inside(0).map(|(i, _)| i).collect() } else { vec![0] };
    let started = |a: Actor| outer.iter().any(|i| all[*i].1 == Line::Runs(a));
    match (actors, target) {
        ([Actor::External], Target::Method(x)) => return started(Actor::Method(x)),
        ([Actor::External], Target::Unknown(o)) => return started(Actor::Unknown(o)),
        _ => {}
    }
    let outside = actors.len() > 1 && actors[0] == Actor::External;
    let actors = &actors[usize::from(outside)..];
    let from = if outside { outer.clone() } else { (0..all.len()).collect() };
    let mut at: Vec<usize> = from.into_iter().filter(|i| all[*i].1 == Line::Runs(actors[0])).collect();
    for a in &actors[1..] {
        at = at.iter().flat_map(|i| inside(*i)).filter(|(_, line)| **line == Line::Runs(*a)).map(|(j, _)| j).collect();
    }
    let last = *actors.last().expect("a route has an actor");
    let acts = |line: &Line| match (target, line) {
        (Target::Method(x), Line::Runs(a)) => *a == Actor::Method(x),
        (Target::Unknown(o), Line::Runs(a)) => *a == Actor::Unknown(o),
        (Target::Relation(r), Line::Other(t)) => {
            t.starts_with(&format!("{}(", m.relation(r).path)) && t.contains(" := ")
        }
        // The worlds already show that an object of the type is new; this shows by whom.
        (Target::New(_), Line::Other(t)) => t.starts_with("introduces "),
        (Target::Effect(e), Line::Other(t)) => t.contains(&format!("{}(", m.effect(e).path)),
        _ => false,
    };
    // A successful invocation made every delivery that it owes unconditionally.
    let owed = matches!((last, target), (Actor::Method(x), Target::Effect(e)) if m.method(x).contract.emissions.iter().any(|c| c.body.effect == e && c.body.condition.is_none()));
    at.iter().any(|i| owed || inside(*i).any(|(_, line)| acts(line)))
}

/// What a finished run says about whether a method can keep its contract.
#[derive(Clone, Debug, PartialEq)]
pub enum Ability {
    /// It has a legal outcome for every input.
    Feasible,
    /// Some reachable input leaves it without a legal result.
    Stuck,
    /// Its contract cannot be met.
    Conflicted(String),
    /// It can never succeed.
    NeverSucceeds,
    Undecided(String),
}

pub fn ability(o: &Outcome, x: &Method) -> Ability {
    if let Some(c) = o.claims.iter().find(|c| c.id == x.path && c.kind == crate::result::Kind::Method) {
        if let Some(l) = c.limitation.as_ref().filter(|l| l.code == crate::result::Limit::Assumption) {
            return Ability::Undecided(format!("{} ({})", l.text, l.code.code()));
        }
        let why =
            c.judgments.iter().filter(|j| j.check.status == Status::Failed).filter_map(|j| j.check.detail.clone());
        return Ability::Conflicted(why.collect::<Vec<_>>().join("; "));
    }
    if o.no_success.contains(&x.path) {
        return Ability::NeverSucceeds;
    }
    if o.stuck.contains(&x.path) {
        return Ability::Stuck;
    }
    let detail = o.feasibility.detail.as_deref().unwrap_or("nothing is known about it");
    let about = |part: &&str| part.strip_prefix(x.path.as_str()).is_some_and(|r| r.starts_with([':', ' ']));
    match (o.feasibility.status, detail.split("; ").find(about)) {
        (Status::Passed, _) => Ability::Feasible,
        (_, Some(part)) => Ability::Undecided(part.into()),
        // Conflicts of other methods, or undecided ones that are named.
        (Status::Failed | Status::Inconclusive, None) if !x.is_abstract => Ability::Feasible,
        _ => Ability::Undecided(detail.into()),
    }
}
