//! Minimal unsatisfiable subsets of selector literals.
//!
//! Each constraint `C` of interest is asserted as `selector => C`; a subset of selectors
//! is unsatisfiable when assuming them contradicts the assertions in the solver. Cores
//! are found by the MARCO scheme: a small propositional search proposes a subset not yet
//! covered, which is grown to a maximal satisfiable set or shrunk to a minimal core.

use std::time::{Duration, Instant};

use crate::solver::{SatResult, SmtError, Solver, UnknownReason};
use crate::term::Term;

/// An unsatisfiable subset of the selectors, in the order they were given.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Core {
    pub selectors: Vec<Term>,
    /// Every proper subset was shown satisfiable. False when a check came back unknown or
    /// time ran out while shrinking.
    pub minimal: bool,
}

#[derive(Clone, Debug)]
pub struct CoreLimits {
    pub max_cores: usize,
    /// Checked between solver calls. A single call is bounded only by the solver's own
    /// timeout.
    pub max_time: Option<Duration>,
}

impl Default for CoreLimits {
    fn default() -> CoreLimits {
        CoreLimits { max_cores: 64, max_time: None }
    }
}

/// Why an enumeration may be missing cores.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stop {
    MaxCores,
    MaxTime,
    /// Some check was undecided; the search went on past it.
    Unknown(UnknownReason),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreEnumeration {
    /// Smallest first, then by selector order.
    pub cores: Vec<Core>,
    /// `None` when `cores` is exactly the set of all minimal cores.
    pub incomplete: Option<Stop>,
}

/// Enumerate the minimal subsets of `selectors` that contradict the solver's current
/// assertions. Selectors must be literals. If the assertions are contradictory by
/// themselves the only core is empty; if nothing is contradictory there are none.
pub fn minimal_cores(
    solver: &mut dyn Solver,
    selectors: &[Term],
    limits: &CoreLimits,
) -> Result<CoreEnumeration, SmtError> {
    let selectors = unique(selectors);
    let mut search = Search::new(solver, &selectors, limits.max_time);
    let mut found: Vec<(Vec<usize>, bool)> = Vec::new();
    let mut map = Map { size: selectors.len(), clauses: Vec::new() };
    let mut stop = None;
    while let Some(seed) = map.next_subset() {
        if found.len() >= limits.max_cores {
            stop = Some(Stop::MaxCores);
            break;
        }
        if search.out_of_time() {
            break;
        }
        match search.check(&seed)? {
            Some(true) => {
                let grown = search.grow(seed)?;
                // Subsets of a satisfiable set are satisfiable: demand something outside it.
                map.clauses.push((0..selectors.len()).filter(|i| !grown.contains(i)).map(|i| (i, true)).collect());
            }
            Some(false) => {
                let seed = search.reported_core(&seed)?;
                let (core, minimal) = search.shrink(seed)?;
                map.clauses.push(core.iter().map(|i| (*i, false)).collect());
                found.push((core, minimal));
            }
            // Undecided: rule out exactly this subset.
            None => map.clauses.push((0..selectors.len()).map(|i| (i, !seed.contains(&i))).collect()),
        }
    }
    let incomplete = search.stop.or(stop);
    // A core whose shrinking was cut short may contain one found later.
    let all: Vec<Vec<usize>> = found.iter().map(|(c, _)| c.clone()).collect();
    found.retain(|(c, _)| !all.iter().any(|d| d.len() < c.len() && d.iter().all(|i| c.contains(i))));
    found.sort_by(|(a, _), (b, _)| (a.len(), a).cmp(&(b.len(), b)));
    let cores = found.into_iter().map(|(c, minimal)| Core { selectors: pick(&selectors, &c), minimal }).collect();
    Ok(CoreEnumeration { cores, incomplete })
}

/// Shrink `selectors` to one minimal core by deletion, or return `None` if assuming all of
/// them is not known to be contradictory.
pub fn minimize_core(
    solver: &mut dyn Solver,
    selectors: &[Term],
    max_time: Option<Duration>,
) -> Result<Option<Core>, SmtError> {
    let selectors = unique(selectors);
    let mut search = Search::new(solver, &selectors, max_time);
    let all: Vec<usize> = (0..selectors.len()).collect();
    if search.check(&all)? != Some(false) {
        return Ok(None);
    }
    let start = search.reported_core(&all)?;
    let (core, minimal) = search.shrink(start)?;
    Ok(Some(Core { selectors: pick(&selectors, &core), minimal }))
}

/// Shrink `core` by deletion. It has to be contradictory, as after an unsatisfiable check.
pub fn shrink_core(solver: &mut dyn Solver, core: &[Term], max_time: Option<Duration>) -> Result<Core, SmtError> {
    let selectors = unique(core);
    let (core, minimal) = Search::new(solver, &selectors, max_time).shrink((0..selectors.len()).collect())?;
    Ok(Core { selectors: pick(&selectors, &core), minimal })
}

fn unique(terms: &[Term]) -> Vec<Term> {
    let mut seen = std::collections::HashSet::new();
    terms.iter().filter(|t| seen.insert(*t)).cloned().collect()
}

fn pick(selectors: &[Term], subset: &[usize]) -> Vec<Term> {
    subset.iter().map(|i| selectors[*i].clone()).collect()
}

/// Solver calls over subsets of selector indices, which are kept sorted.
struct Search<'a> {
    solver: &'a mut dyn Solver,
    selectors: &'a [Term],
    deadline: Option<Instant>,
    stop: Option<Stop>,
}

impl<'a> Search<'a> {
    fn new(solver: &'a mut dyn Solver, selectors: &'a [Term], limit: Option<Duration>) -> Search<'a> {
        Search { solver, selectors, deadline: limit.map(|l| Instant::now() + l), stop: None }
    }

    fn out_of_time(&mut self) -> bool {
        let out = self.deadline.is_some_and(|d| Instant::now() >= d);
        if out {
            self.stop = Some(Stop::MaxTime);
        }
        out
    }

    /// Is the subset satisfiable? `None` when undecided.
    fn check(&mut self, subset: &[usize]) -> Result<Option<bool>, SmtError> {
        match self.solver.check_sat_assuming(&pick(self.selectors, subset))? {
            SatResult::Sat => Ok(Some(true)),
            SatResult::Unsat => Ok(Some(false)),
            SatResult::Unknown(reason) => {
                self.stop.get_or_insert(Stop::Unknown(reason));
                Ok(None)
            }
        }
    }

    /// After an unsatisfiable check of `subset`: the part of it in the solver's core.
    fn reported_core(&mut self, subset: &[usize]) -> Result<Vec<usize>, SmtError> {
        let core = self.solver.get_unsat_literals(&pick(self.selectors, subset))?;
        Ok(subset.iter().copied().filter(|i| core.contains(&self.selectors[*i])).collect())
    }

    /// Extend a satisfiable subset with everything that keeps it satisfiable.
    fn grow(&mut self, mut subset: Vec<usize>) -> Result<Vec<usize>, SmtError> {
        for i in 0..self.selectors.len() {
            if subset.contains(&i) || self.out_of_time() {
                continue;
            }
            let mut larger = subset.clone();
            larger.push(i);
            if self.check(&larger)? == Some(true) {
                subset = larger;
            }
        }
        Ok(subset)
    }

    /// Remove members of an unsatisfiable subset while it stays unsatisfiable. The flag
    /// says whether every member that remains was shown necessary.
    fn shrink(&mut self, mut subset: Vec<usize>) -> Result<(Vec<usize>, bool), SmtError> {
        let mut minimal = true;
        let mut next = 0;
        while next < subset.len() {
            if self.out_of_time() {
                return Ok((subset, false));
            }
            let mut smaller = subset.clone();
            smaller.remove(next);
            match self.check(&smaller)? {
                // Members before `next` stay necessary: removing one was satisfiable even
                // with more members present. The solver's core therefore keeps them.
                Some(false) => subset = self.reported_core(&smaller)?,
                Some(true) => next += 1,
                None => {
                    minimal = false;
                    next += 1;
                }
            }
        }
        Ok((subset, minimal))
    }
}

/// The subsets not yet covered, as clauses over "selector i is in the subset".
struct Map {
    size: usize,
    clauses: Vec<Vec<(usize, bool)>>,
}

impl Map {
    /// A subset satisfying every clause, preferring larger ones.
    fn next_subset(&self) -> Option<Vec<usize>> {
        let mut assignment = vec![None; self.size];
        // Decisions, each with the trail length before it.
        let mut trail: Vec<usize> = Vec::new();
        let mut decisions: Vec<usize> = Vec::new();
        loop {
            if self.propagate(&mut assignment, &mut trail) {
                let Some(free) = assignment.iter().position(Option::is_none) else {
                    return Some((0..self.size).filter(|i| assignment[*i] == Some(true)).collect());
                };
                decisions.push(trail.len());
                assignment[free] = Some(true);
                trail.push(free);
            } else {
                // Flip the last decision; it then belongs to the level below.
                let start = decisions.pop()?;
                let decided = trail[start];
                for i in trail.drain(start..) {
                    assignment[i] = None;
                }
                assignment[decided] = Some(false);
                trail.push(decided);
            }
        }
    }

    /// Unit propagation; false on a conflict.
    fn propagate(&self, assignment: &mut [Option<bool>], trail: &mut Vec<usize>) -> bool {
        loop {
            let mut changed = false;
            for clause in &self.clauses {
                if clause.iter().any(|(i, want)| assignment[*i] == Some(*want)) {
                    continue;
                }
                let mut open = clause.iter().filter(|(i, _)| assignment[*i].is_none());
                match (open.next(), open.next()) {
                    (None, _) => return false,
                    (Some((i, want)), None) => {
                        assignment[*i] = Some(*want);
                        trail.push(*i);
                        changed = true;
                    }
                    _ => {}
                }
            }
            if !changed {
                return true;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Enumerate every subset of four elements by excluding each exactly.
    #[test]
    fn map_visits_every_subset_once() {
        let mut map = Map { size: 4, clauses: Vec::new() };
        let mut seen = std::collections::HashSet::new();
        while let Some(s) = map.next_subset() {
            map.clauses.push((0..4).map(|i| (i, !s.contains(&i))).collect());
            assert!(seen.insert(s));
        }
        assert_eq!(seen.len(), 16);
    }

    #[test]
    fn empty_clause_ends_the_search() {
        let map = Map { size: 2, clauses: vec![vec![]] };
        assert_eq!(map.next_subset(), None);
        assert_eq!(Map { size: 0, clauses: vec![] }.next_subset(), Some(vec![]));
    }
}
