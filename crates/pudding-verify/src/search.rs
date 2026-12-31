//! Concrete worlds, from the bounded encoding.

use crate::behavior::{as_formula, Film};
use crate::bounded::Bounded;
use crate::encode::{Elem, Encoding, Obj, Rep, World};
use crate::layout::{Class, Layout};
use crate::prover::Proof;
use crate::replay::{self, Confirmed, StepText};
use crate::session::{undecided, Answer, Kind, Session, Trouble};
use crate::shield::{give_up, sized};
use crate::world::{Before, Scene, WorldValue};
use pudding_sema::authority::Authority;
use pudding_sema::core::*;
use pudding_smt::Term;
use std::collections::BTreeMap;
use std::time::Duration;

/// Worlds that show a claim to be false, for people.
#[derive(Clone, Debug, PartialEq)]
pub struct Counterexample {
    /// Values of the claim's variables, by name.
    pub bindings: Vec<(String, String)>,
    /// A history from an admitted start; one world is a snapshot. Several worlds without steps are
    /// alternatives: inputs that a method cannot tell apart.
    pub worlds: Vec<WorldValue>,
    /// What leads from each world to the next.
    pub steps: Vec<StepText>,
    pub note: Option<String>,
}

impl Counterexample {
    /// The end of a history, if the claim fails there.
    pub fn at_end(layout: Layout, history: &Confirmed, goal: &Claim) -> Option<Counterexample> {
        let auth = Authority::new(layout.m);
        let (now, _) = history.last();
        let values = Film::scene(&auth, history).violation(&as_formula(layout.m, goal)).ok()??;
        Some(Counterexample {
            bindings: bindings(layout.m, now, &values),
            worlds: history.worlds().to_vec(),
            steps: history.steps().to_vec(),
            note: own_entries(layout.m, history),
        })
    }
}

/// Actions of the last step that did not begin in the committed world before it. Their guards and
/// their `old` read what they found, which no column shows (D51, D52).
fn own_entries(m: &Model, history: &Confirmed) -> Option<String> {
    let last = history.steps().len().checked_sub(1)?;
    let before = &history.worlds()[last];
    let mut names: Vec<&str> = vec![];
    for v in history.visits().iter().filter(|v| v.step == last && v.entry != *before) {
        let x = m.method(v.method);
        let reads = !x.contract.accepts.is_empty()
            || !x.contract.rejects.is_empty()
            || x.contract.ensures.iter().chain(&x.contract.requires).any(|c| c.body.flags.two_state);
        if reads && !names.contains(&x.path.as_str()) {
            names.push(&x.path);
        }
    }
    let column = if last == 0 { "start".to_string() } else { format!("after {last}") };
    let (begins, their) = if names.len() == 1 { ("begins", "its") } else { ("begin", "their") };
    (!names.is_empty()).then(|| {
        let who = names.join(", ");
        format!(
            "{who} {begins} inside step {}, after other changes: {their} guards and `old` read that moment, not `{column}`",
            last + 1
        )
    })
}

/// Evidence that a claim is false. It exists only for a concrete start or a replayed history on
/// which the claim fails when both are evaluated without a solver, or for a proof about every completion of a snapshot.
#[derive(Clone, Debug, PartialEq)]
pub struct Refutation {
    shown: Counterexample,
}

/// Why a candidate counterexample does not count.
#[derive(Clone, Debug, PartialEq)]
pub enum Rejected {
    /// Evaluation disagrees with the encoding on the claim with this id.
    Disagrees(String),
}

impl Refutation {
    pub fn counterexample(&self) -> &Counterexample {
        &self.shown
    }

    /// A start that satisfies `constraints` and breaks `goal`, checked by evaluation.
    pub fn at_start(
        layout: Layout,
        start: WorldValue,
        constraints: &[&Claim],
        goal: &Claim,
    ) -> Result<Refutation, Rejected> {
        let scene = Scene::new(layout, &start, Before::Start);
        for c in constraints {
            if scene.violation(c) != Ok(None) {
                return Err(Rejected::Disagrees(c.id.clone()));
            }
        }
        let Ok(Some(values)) = scene.violation(goal) else { return Err(Rejected::Disagrees(goal.id.clone())) };
        let bindings = bindings(layout.m, &start, &values);
        Ok(Refutation { shown: Counterexample { bindings, worlds: vec![start], steps: vec![], note: None } })
    }

    /// A history from an admitted start that has been run without a solver and at whose end `goal`
    /// fails, also by evaluation.
    pub fn trace(layout: Layout, history: &Confirmed, goal: &Claim) -> Result<Refutation, Rejected> {
        match Counterexample::at_end(layout, history, goal) {
            Some(shown) if history.from_start() => Ok(Refutation { shown }),
            _ => Err(Rejected::Disagrees(goal.id.clone())),
        }
    }

    /// The same for a clause about every successful invocation of a method: one that breaks it.
    pub fn invocation(
        layout: Layout,
        history: &Confirmed,
        methods: &[MethodId],
        goal: &str,
    ) -> Result<Refutation, Rejected> {
        let m = layout.m;
        for v in history.visits().iter().filter(|v| history.from_start() && methods.contains(&v.method)) {
            let x = m.method(v.method);
            let mut scene = Scene { sent: Some(&v.delivered), ..Scene::new(layout, &v.exit, Before::World(&v.entry)) };
            replay::bind(x, v.object, &v.args, &mut scene.vars);
            scene.vars.extend(v.answers.iter().map(|(v, a)| (*v, a.clone())));
            if let (Some(r), Some(value)) = (x.result, &v.result) {
                scene.vars.insert(r, value.clone());
            }
            if scene.truth(&crate::steps::own_goal(x, goal).body) != Ok(false) {
                continue;
            }
            let own = if let Receiver::Instance(r) = x.receiver { Some(r) } else { None };
            let named = own
                .into_iter()
                .chain(x.params.iter().copied())
                .chain(x.result)
                .filter_map(|p| Some((m.var(p).name.clone(), replay::show(m, &v.exit, scene.vars.get(&p)?))));
            let (before, after) = (&history.worlds()[v.step], &history.worlds()[v.step + 1]);
            let inside = v.entry != *before || v.exit != *after;
            let own = if v.entry == *before { "" } else { ", from an entry of its own" };
            let note = inside.then(|| format!("{} runs inside step {}{own}", x.path, v.step + 1));
            let shown = Counterexample {
                bindings: named.collect(),
                worlds: history.worlds().to_vec(),
                steps: history.steps().to_vec(),
                note,
            };
            return Ok(Refutation { shown });
        }
        Err(Rejected::Disagrees(goal.into()))
    }

    /// The claim fails in every completion of the observations. `shown` is only an illustration.
    pub fn in_every_completion(_proof: &Proof, shown: Counterexample) -> Refutation {
        Refutation { shown }
    }
}

pub(crate) fn bindings(m: &Model, w: &WorldValue, values: &[(VarId, Elem)]) -> Vec<(String, String)> {
    let show = |e: Elem| match e {
        // It was introduced and given up again.
        Elem::Object(class, i) if !w.is_live(e) => format!("{}{} (not kept)", Layout::new(m).short_name(class), i + 1),
        _ => w.show(m, e),
    };
    values.iter().map(|(v, e)| (m.var(*v).name.clone(), show(*e))).collect()
}

#[derive(Clone, Debug, PartialEq)]
pub enum Search {
    Found(WorldValue),
    /// None with this many objects. Proves nothing about larger worlds.
    Nothing,
    Unknown(String),
}

/// Rounds spent on making the facts of one example fewer.
const SHRINK: usize = 60;

pub struct Searcher<'m> {
    pub enc: Bounded<'m>,
    pub session: Session,
    pub scope: u32,
}

impl<'m> Searcher<'m> {
    pub fn new(
        m: &'m Model,
        scope: u32,
        open: &dyn Fn(usize) -> bool,
        least: &BTreeMap<Class, u32>,
        timeout: Duration,
        seed: Option<u32>,
    ) -> Result<Searcher<'m>, Trouble> {
        let enc = Bounded::new(m, scope, open, least);
        let session = Session::new(Kind::Finite, timeout, seed)?.with(enc.definitions());
        Ok(Searcher { enc, session, scope })
    }

    pub fn world(&mut self, name: &str, prior: Option<World>) -> Result<World, Trouble> {
        let w = self.enc.world(name, prior);
        for a in self.enc.world_axioms(w) {
            self.session.assert(&a.term)?;
        }
        Ok(w)
    }

    /// A world `w` that satisfies everything asserted and `wanted`, with few objects and facts.
    pub fn find(&mut self, w: World, wanted: &[Term]) -> Result<Search, Trouble> {
        self.session.push()?;
        // If what was found does not fit into memory, the caller may still search for something else.
        let result = sized(|| undecided(self.found(w, wanted), Search::Unknown));
        self.session.pop()?;
        result.unwrap_or_else(|why| give_up(why))
    }

    fn found(&mut self, w: World, wanted: &[Term]) -> Result<Search, Trouble> {
        for t in wanted {
            self.session.assert(t)?;
        }
        match self.session.check(&|_| false, &[])? {
            Answer::Unsat => return Ok(Search::Nothing),
            Answer::Unknown(why) => return Ok(Search::Unknown(why)),
            Answer::Sat => {}
        }
        let mut best = self.enc.extract(&mut self.session, w)?;
        let mut fixed: Vec<Term> = vec![];
        let sizes = (0..self.scope).map(|n| (n, false)).chain((1..=self.scope).map(|n| (n, true)));
        for (n, unknown) in sizes {
            let limit = self.enc.at_most(w, n, unknown);
            if self.session.check(&|_| false, &limit)? == Answer::Sat {
                best = self.enc.extract(&mut self.session, w)?;
                fixed = limit;
                break;
            }
        }
        let mut counts: BTreeMap<Class, u32> = BTreeMap::new();
        for o in best.objects.iter().filter(|o| !o.finite) {
            if let Elem::Object(c, _) = o.elem {
                *counts.entry(c).or_default() += 1;
            }
        }
        for (class, mut n) in counts {
            while n > 0 {
                let trial: Vec<Term> = fixed.iter().cloned().chain(self.enc.at_most_of(w, class, n - 1)).collect();
                if self.session.check(&|_| false, &trial)? != Answer::Sat {
                    break;
                }
                best = self.enc.extract(&mut self.session, w)?;
                (fixed, n) = (trial, n - 1);
            }
        }
        for _ in 0..SHRINK {
            // Everything false stays false; try to make one more thing false.
            let (on, off) = self.atoms(w, &best);
            let off: Vec<Term> = fixed.iter().cloned().chain(off.into_iter().map(Term::not)).collect();
            let mut smaller = None;
            for t in on.into_iter().filter(|t| !fixed.contains(t)).collect::<Vec<_>>() {
                let mut trial = off.clone();
                trial.push(Term::not(t.clone()));
                if self.session.check(&|_| false, &trial)? == Answer::Sat {
                    smaller = Some(self.enc.extract(&mut self.session, w)?);
                    break;
                }
                // Needed as long as what is false stays false, which it does from here on.
                fixed.push(t);
            }
            match smaller {
                Some(next) => best = next,
                None => break,
            }
        }
        Ok(Search::Found(best))
    }

    /// Literals of `w` that are true and not yet known to be needed, and those that are false.
    fn atoms(&self, w: World, value: &WorldValue) -> (Vec<Term>, Vec<Term>) {
        let one = |e: Elem| Obj { rep: Rep::Choice(vec![(Term::tru(), e)]), live: crate::encode::Live::Unknown };
        let (mut on, mut off) = (vec![], vec![]);
        for o in value.objects.iter().rev().filter(|o| !o.finite) {
            on.push(self.enc.live(w, &one(o.elem)));
        }
        for ((r, args), v) in &value.facts {
            let t = self.enc.tuple(*r, w, &args.iter().map(|e| one(*e)).collect::<Vec<_>>());
            match v {
                Some(true) => on.push(t),
                Some(false) => off.push(t),
                None => {}
            }
        }
        // Slots that are not in use stay unused.
        let used: Vec<Elem> = value.objects.iter().map(|o| o.elem).collect();
        off.extend(self.enc.unused(w, &used));
        (on, off)
    }
}
