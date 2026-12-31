//! Minimal supports of a claim.
//!
//! One proof consists of many queries: the start, every action of every actor, and the same for
//! each lemma. Its support is the union over all of them, so the minimal cores of single queries
//! say little about it. This module asks the whole question instead: is the claim still proved
//! when this set of elements is withdrawn?
//!
//! Withdrawing a restriction only allows more behavior, so whatever supports a claim still does
//! when more is in force. Hence the enumeration is complete once every minimal way to hit all
//! known supports has been withdrawn and refuted: a further support would survive one of these.

use super::elements::{element_id, elements, explicit};
use crate::judge::{judge_goal, verify};
use crate::result::{ClaimResult, Options, Outcome, Verdict, VerifyError};
use pudding_sema::core::Model;
use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

type Ids = BTreeSet<String>;

/// Whether a claim holds under some premises.
#[derive(Clone, Debug, PartialEq)]
pub enum Proves {
    /// With the restrictions that this proof uses.
    Yes(BTreeSet<String>),
    /// There is a counterexample.
    No,
    /// Neither a proof nor a counterexample.
    Open(String),
}

#[derive(Clone, Debug)]
pub struct Limits {
    pub supports: usize,
    /// Runs of the verifier.
    pub runs: usize,
    pub time: Duration,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits { supports: 32, runs: 600, time: Duration::from_secs(180) }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Support {
    pub ids: Vec<String>,
    /// Members whose withdrawal gives no proof, but no counterexample either. When there are
    /// none, the support is minimal.
    pub unsure: Vec<String>,
    /// A limit stopped the shrinking, so more members may be superfluous.
    pub cut: bool,
}

impl Support {
    pub fn is_minimal(&self) -> bool {
        self.unsure.is_empty() && !self.cut
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Supports {
    /// Smallest first, then by id.
    pub found: Vec<Support>,
    /// Why there may be others. Empty when `found` is all of them.
    pub incomplete: Vec<String>,
    /// Restrictions that were in force.
    pub considered: usize,
    pub runs: usize,
}

/// Asks about one claim under varying premises, and remembers the answers.
pub struct Prober<'m> {
    m: &'m Model,
    options: Options,
    claim: String,
    known: BTreeMap<Ids, Proves>,
    limits: Limits,
    deadline: Instant,
    /// The goal was once not proved without the others, so it will not be when less is in force.
    needs_others: bool,
    pub runs: usize,
}

impl<'m> Prober<'m> {
    /// `claim` is the id of a claim, a method clause or, for feasibility, a method.
    pub fn new(m: &'m Model, options: &Options, claim: &str, limits: Limits) -> Result<Prober<'m>, VerifyError> {
        let options = Options { claim: Some(claim.into()), ..explicit(m, options)? };
        let deadline = Instant::now() + limits.time;
        Ok(Prober {
            m,
            options,
            claim: claim.into(),
            known: BTreeMap::new(),
            limits,
            deadline,
            needs_others: false,
            runs: 0,
        })
    }

    /// Take over what a run with the same options found.
    pub fn knows(&mut self, o: &Outcome) {
        self.known.insert(Ids::new(), proves(self.m, o, &self.claim));
    }

    /// The restrictions in force.
    pub fn universe(&self) -> Ids {
        let all = elements(self.m).into_iter().filter(|e| e.sort.restricts()).map(|e| e.id);
        all.filter(|id| !self.options.without.contains(id)).collect()
    }

    fn spent(&self) -> Option<String> {
        if self.runs >= self.limits.runs {
            return Some(format!("the limit of {} runs of the verifier was reached", self.limits.runs));
        }
        (Instant::now() >= self.deadline)
            .then(|| format!("the time limit of {} s was reached", self.limits.time.as_secs()))
    }

    /// Whether the claim is proved with these restrictions also withdrawn. `None` when a limit is
    /// reached.
    pub fn without(&mut self, off: &Ids) -> Result<Option<Proves>, VerifyError> {
        if let Some(known) = self.known.get(off) {
            return Ok(Some(known.clone()));
        }
        if self.spent().is_some() {
            return Ok(None);
        }
        self.runs += 1;
        let mut options = self.options.clone();
        options.without.extend(off.iter().cloned());
        let answer = self.ask(&options)?;
        self.known.insert(off.clone(), answer.clone());
        Ok(Some(answer))
    }

    fn ask(&mut self, options: &Options) -> Result<Proves, VerifyError> {
        if !self.needs_others {
            if let Some(found) = judge_goal(self.m, options, &self.claim, true)? {
                return Ok(answer(self.m, &found, &self.claim));
            }
        }
        if let Some(found) = judge_goal(self.m, options, &self.claim, false)? {
            self.needs_others |= matches!(answer(self.m, &found, &self.claim), Proves::Yes(_));
            return Ok(answer(self.m, &found, &self.claim));
        }
        Ok(proves(self.m, &verify(self.m, options)?, &self.claim))
    }
}

/// The answer of a finished run for a claim in all its copies.
pub fn proves(m: &Model, o: &Outcome, claim: &str) -> Proves {
    answer(m, &o.claims, claim)
}

fn answer(m: &Model, claims: &[ClaimResult], claim: &str) -> Proves {
    let copies: Vec<_> = claims.iter().filter(|r| r.id == claim || element_id(m, &r.id) == claim).collect();
    let mut used = Ids::new();
    let mut open = copies.is_empty().then(|| "it was not judged".to_string());
    for r in copies {
        match &r.verdict {
            Some(Verdict::Satisfied(_)) => used.extend(r.supports.iter().map(|s| element_id(m, s).to_string())),
            Some(Verdict::Violated(_)) => return Proves::No,
            Some(Verdict::Conflicted) => open = Some("the premises contradict each other".into()),
            _ => {
                let why = r.limitation.as_ref().map(|l| format!("{} ({})", l.text, l.code.code()));
                open = Some(why.unwrap_or_else(|| format!("it needs {}", r.unestablished.join(", "))));
            }
        }
    }
    open.map_or(Proves::Yes(used), Proves::Open)
}

/// Supports of a proved claim: one, or as many as the limits allow. `None` if it is not proved.
/// `known` is the outcome with the same options, if there is one already.
pub fn supports(
    m: &Model,
    options: &Options,
    claim: &str,
    known: Option<&Outcome>,
    all: bool,
    limits: Limits,
) -> Result<Option<Supports>, VerifyError> {
    let most = limits.supports;
    let mut p = Prober::new(m, options, claim, limits)?;
    known.into_iter().for_each(|o| p.knows(o));
    let universe = p.universe();
    let Some(Proves::Yes(used)) = p.without(&Ids::new())? else { return Ok(None) };
    let mut found = vec![shrink(&mut p, &universe, &universe, &used)?];
    let mut incomplete = vec![];
    if !all {
        incomplete.push("only one support was looked for".to_string());
    }
    // Every path through the body leaves or restarts the loop.
    #[allow(clippy::while_immutable_condition)]
    'search: while all {
        let known: Vec<Ids> = found.iter().map(|s| s.ids.iter().cloned().collect()).collect();
        let Some(hits) = hitting_sets(&known) else {
            incomplete.push(format!("the {} supports overlap in too many ways to try all of them", found.len()));
            break;
        };
        incomplete.clear();
        for off in hits {
            match p.without(&off)? {
                Some(Proves::Yes(used)) => {
                    if found.len() >= most {
                        incomplete.push(format!("the limit of {most} supports was reached"));
                        break 'search;
                    }
                    let kept = universe.difference(&off).cloned().collect();
                    found.push(shrink(&mut p, &universe, &kept, &used)?);
                    continue 'search;
                }
                Some(Proves::No) => {}
                Some(Proves::Open(why)) => {
                    let off = off.into_iter().collect::<Vec<_>>().join(", ");
                    incomplete.push(format!("without {off} there is neither a proof nor a counterexample: {why}"));
                }
                None => {
                    incomplete.push(p.spent().unwrap_or_else(|| "a limit was reached".into()));
                    break 'search;
                }
            }
        }
        break;
    }
    if all && found.iter().any(|s| s.cut) {
        incomplete.push("a limit was reached before every support was minimal".into());
    }
    // One whose shrinking was cut short may contain another.
    let sets: Vec<Vec<String>> = found.iter().map(|s| s.ids.clone()).collect();
    found.retain(|s| !sets.iter().any(|t| t.len() < s.ids.len() && t.iter().all(|id| s.ids.contains(id))));
    found.sort_by(|a, b| (a.ids.len(), &a.ids).cmp(&(b.ids.len(), &b.ids)));
    found.dedup();
    Ok(Some(Supports { found, incomplete, considered: universe.len(), runs: p.runs }))
}

/// A minimal part of `kept`, which proves the claim by means of `used`.
fn shrink(p: &mut Prober, universe: &Ids, kept: &Ids, used: &Ids) -> Result<Support, VerifyError> {
    let rest = |kept: &Ids| -> Ids { universe.difference(kept).cloned().collect() };
    let mut kept = kept.clone();
    let (mut unsure, mut cut) = (vec![], false);
    // What a proof reports is nearly minimal. It counts only if the claim is proved with it alone.
    let mut hint = Some(used.clone());
    let mut settled = Ids::new();
    loop {
        if let Some(used) = hint.take() {
            let smaller: Ids = kept.intersection(&used).cloned().collect();
            if smaller.len() < kept.len() {
                match p.without(&rest(&smaller))? {
                    Some(Proves::Yes(_)) => kept = smaller,
                    Some(_) => {}
                    None => cut = true,
                }
            }
        }
        let Some(next) = kept.iter().find(|id| !settled.contains(*id)).cloned() else { break };
        let mut smaller = kept.clone();
        smaller.remove(&next);
        match p.without(&rest(&smaller))? {
            Some(Proves::Yes(used)) => {
                kept = smaller;
                hint = Some(used);
                continue;
            }
            Some(Proves::No) => {}
            Some(Proves::Open(_)) => unsure.push(next.clone()),
            None => {
                cut = true;
                break;
            }
        }
        settled.insert(next);
    }
    unsure.retain(|id| kept.contains(id));
    Ok(Support { ids: kept.into_iter().collect(), unsure, cut })
}

/// More of them are not tried.
const HITS: usize = 2000;

/// All minimal sets that share a member with every one of `sets`, smallest first. There are none
/// if a set is empty.
fn hitting_sets(sets: &[Ids]) -> Option<Vec<Ids>> {
    let mut out: Vec<Ids> = vec![Ids::new()];
    for s in sets {
        let (hit, miss): (Vec<Ids>, Vec<Ids>) = out.into_iter().partition(|h| !h.is_disjoint(s));
        let mut next = hit.clone();
        for h in &miss {
            for id in s {
                let mut larger = h.clone();
                larger.insert(id.clone());
                if !hit.iter().any(|x| x.is_subset(&larger)) {
                    next.push(larger);
                }
            }
            if next.len() > HITS {
                return None;
            }
        }
        out = next;
    }
    out.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
    out.dedup();
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(ids: &str) -> Ids {
        ids.chars().map(String::from).collect()
    }

    #[test]
    fn minimal_hitting_sets() {
        let hits = |sets: &[&str]| hitting_sets(&sets.iter().map(|s| set(s)).collect::<Vec<_>>()).unwrap();
        assert_eq!(hits(&["cdr", "cdf"]), [set("c"), set("d"), set("fr")]);
        assert_eq!(hits(&["ab", "bc", "ca"]), [set("ab"), set("ac"), set("bc")]);
        assert_eq!(hits(&["a", ""]), [] as [Ids; 0]);
    }
}
