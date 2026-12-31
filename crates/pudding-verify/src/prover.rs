//! Proofs, from the unbounded encoding only.

use crate::encode::{Encoding, World};
use crate::patience;
use crate::session::{undecided, Answer, Kind, Session, Trouble};
use crate::small;
use crate::unbounded::Unbounded;
use pudding_sema::core::Model;
use pudding_smt::Term;
use pudding_util::profile;
use std::collections::BTreeSet;
use std::time::{Duration, Instant};

/// Most queries take a few milliseconds.
const AT_ONCE: Duration = Duration::from_millis(250);

/// The limit for a small countermodel. Where one is found, that takes much less.
const SMALL: Duration = Duration::from_millis(1000);

/// Evidence that something holds without a bound on the number of objects. Only [`Prover`] makes
/// one, from an `unsat` answer, so a search that found nothing cannot pass for a proof.
#[derive(Clone, Debug, PartialEq)]
pub struct Proof {
    premises: Vec<String>,
}

/// Why some replayed histories are enough: which kinds of choice were left out, and by what right.
#[derive(Clone, Debug, Default)]
pub(crate) struct Coverage {
    /// Seals without which there would be more kinds of identities, or without which a history would
    /// depend on the absence of an undeclared participant, and rules without which there could be
    /// more objects than those observed.
    pub rests_on: BTreeSet<String>,
    /// Facts that never change and of which each value has a history, or is excluded by a proof of
    /// its own, for people.
    pub facts: BTreeSet<String>,
}

impl Proof {
    /// A claim that some history exists for every choice of identities, from replayed histories. They
    /// stand for all choices only by an argument about which kinds of choice there are, and what
    /// that rests on is a premise like any other. See [`crate::steps`].
    pub(crate) fn by_witnesses(_: &[crate::replay::Confirmed], coverage: Coverage) -> Proof {
        Proof { premises: coverage.rests_on.into_iter().collect() }
    }

    /// Ids of the premises that suffice: constraints, seals and established bindings.
    pub fn premises(&self) -> &[String] {
        &self.premises
    }

    /// The same conclusion, with the premises renamed or replaced by what they rest on. `with` may
    /// only drop a premise that is itself proved from what it returns.
    pub(crate) fn resting_on(self, with: &dyn Fn(&str) -> Vec<String>) -> Proof {
        let all: BTreeSet<String> = self.premises.iter().flat_map(|p| with(p)).collect();
        Proof { premises: all.into_iter().collect() }
    }

    /// The same conclusion, which also needs `ids`: premises that shape the obligations rather than
    /// being assumed in them.
    pub(crate) fn and_on(mut self, ids: impl IntoIterator<Item = String>) -> Proof {
        self.premises.extend(ids);
        self.premises.sort();
        self.premises.dedup();
        self
    }

    /// A conclusion that needs all of these.
    pub fn joint(proofs: impl IntoIterator<Item = Proof>) -> Option<Proof> {
        let mut any = false;
        let mut all = BTreeSet::new();
        for p in proofs {
            any = true;
            all.extend(p.premises);
        }
        any.then(|| Proof { premises: all.into_iter().collect() })
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Attempt {
    Proved(Proof),
    /// The solver found a countermodel. It may be of any size and need not be reachable.
    Refuted,
    /// The solver's reason.
    Unknown(String),
}

/// A solver session over the unbounded encoding. Premises are added once, each under its id.
pub struct Prover<'m> {
    pub enc: Unbounded<'m>,
    pub session: Session,
    /// Premises that are withdrawn.
    pub off: BTreeSet<String>,
}

impl<'m> Prover<'m> {
    pub fn new(
        m: &'m Model,
        off: BTreeSet<String>,
        timeout: Duration,
        seed: Option<u32>,
    ) -> Result<Prover<'m>, Trouble> {
        let mut p = Prover { enc: Unbounded::new(m), session: Session::new(Kind::Proofs, timeout, seed)?, off };
        for a in p.enc.background() {
            p.session.assert(&a.term)?;
        }
        Ok(p)
    }

    /// Add a world copy with its axioms.
    pub fn world(&mut self, name: &str, prior: Option<World>) -> Result<World, Trouble> {
        let w = self.enc.world(name, prior);
        for a in self.enc.world_axioms(w) {
            match a.selector {
                None => self.session.assert(&a.term)?,
                Some(id) => self.session.assert_for(&id, &a.term)?,
            }
        }
        Ok(w)
    }

    /// Try to derive `goal` from the premises and `given`. `avoid` names premises that a proof
    /// should do without if it can, such as assumptions.
    pub fn entails(&mut self, given: &[Term], goal: &Term, avoid: &dyn Fn(&str) -> bool) -> Result<Attempt, Trouble> {
        self.session.push()?;
        let result = undecided(self.attempt(given, goal, avoid), Attempt::Unknown);
        self.session.pop()?;
        result
    }

    fn attempt(&mut self, given: &[Term], goal: &Term, avoid: &dyn Fn(&str) -> bool) -> Result<Attempt, Trouble> {
        for t in given {
            self.session.assert(t)?;
        }
        self.session.assert(&Term::not(goal.clone()))?;
        let withdrawn = self.off.clone();
        let off = |id: &str| withdrawn.contains(id);
        // Most queries are answered at once. One that is not probably has a countermodel, but a small one.
        let begin = Instant::now();
        let limit = patience::limit(self.session.timeout());
        let mut other = None;
        let answer = match self.session.check_for(limit.min(AT_ONCE), &off, &[])? {
            Answer::Unknown(_) if self.has_small_countermodel(&off, limit)? => Answer::Sat,
            Answer::Unknown(_) if limit > AT_ONCE => {
                // Nor does the state of a solver that has answered much before help it.
                let mut s = self.session.again()?;
                let answer = s.check_for(limit, &off, &[])?;
                other = Some(s);
                answer
            }
            answer => answer,
        };
        match answer {
            Answer::Sat => return Ok(Attempt::Refuted),
            Answer::Unknown(why) => {
                patience::spend(begin.elapsed());
                return Ok(Attempt::Unknown(why));
            }
            Answer::Unsat => {}
        }
        if let Some(s) = &mut other {
            profile::add("proofs by a new process", 1);
            self.session.checks += s.checks;
        }
        let mut premises = other.as_mut().unwrap_or(&mut self.session).core(&off)?;
        if premises.iter().any(|p| avoid(p)) {
            let fewer = |id: &str| withdrawn.contains(id) || avoid(id);
            if self.session.check(&fewer, &[])? == Answer::Unsat {
                premises = self.session.core(&fewer)?;
            }
        }
        Ok(Attempt::Proved(Proof { premises }))
    }

    /// See [`small`]. `false` says nothing.
    fn has_small_countermodel(&mut self, off: &dyn Fn(&str) -> bool, limit: Duration) -> Result<bool, Trouble> {
        let _phase = profile::span("small countermodel");
        let Some(formulas) = small::confined(&self.session.formulas(off)) else {
            profile::add("small countermodels: too large to look for", 1);
            return Ok(false);
        };
        let mut s = Session::new(Kind::Small, limit.min(SMALL), None)?;
        let found = (|| {
            for t in &formulas {
                s.assert(t)?;
            }
            s.check_for(limit.min(SMALL), &|_| false, &[])
        })();
        self.session.checks += 1;
        let found = undecided(found, Answer::Unknown)? == Answer::Sat;
        profile::add(if found { "small countermodels: found" } else { "small countermodels: none" }, 1);
        Ok(found)
    }
}
