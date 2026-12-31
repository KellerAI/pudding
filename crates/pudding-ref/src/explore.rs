//! Admitted starts, reachable worlds and the goals tested on the way.

use crate::act::*;
use crate::behavior::*;
use crate::eval::*;
use crate::exec::*;
use crate::layout::*;
use crate::observe::Facts;
use pudding_sema::authority::Actor;
use pudding_sema::core::*;
use std::collections::{HashMap, HashSet};

/// The `ensures` of the model outside methods, tested at committed worlds.
///
/// A guarantee without a value excludes nothing. The cause, a `given` without one match, is a
/// failed goal of its own.
pub struct Constraints<'a, 'm> {
    s: &'a System<'m>,
    worlds: Vec<&'m Claim>,
    steps: Vec<&'m Claim>,
    at_world: HashMap<World, bool>,
    at_step: HashMap<(World, World, u128), bool>,
}

impl<'a, 'm> Constraints<'a, 'm> {
    pub fn new(s: &'a System<'m>) -> Self {
        let all = s.m.claims.iter().filter(|c| c.kind == ClaimKind::Ensures);
        let (worlds, steps) = all.partition(|c| matches!(c.timing, Timing::Stable | Timing::World));
        Constraints { s, worlds, steps, at_world: HashMap::new(), at_step: HashMap::new() }
    }

    fn all(s: &System, claims: &[&Claim], at: &At) -> bool {
        claims.iter().all(|c| !matches!(s.claim(c, at), Ok(Some(_))))
    }

    /// The constraints that need no history.
    pub fn snapshot(&mut self, w: World) -> bool {
        let (s, worlds) = (self.s, &self.worlds);
        *self.at_world.entry(w).or_insert_with(|| Self::all(s, worlds, &At::world(w)))
    }

    pub fn start(&mut self, w: World) -> bool {
        self.snapshot(w) && Self::all(self.s, &self.steps, &At { first: true, ..At::world(w) })
    }

    pub fn step(&mut self, pre: World, post: World, delivered: u128) -> bool {
        if !self.snapshot(post) {
            return false;
        }
        let (s, steps) = (self.s, &self.steps);
        *self
            .at_step
            .entry((pre, post, delivered))
            .or_insert_with(|| Self::all(s, steps, &At { delivered, ..At::pair(pre, post) }))
    }
}

/// Every world within the populations and known rows, live slots first in each group. The second
/// part is false if there were too many to list.
pub fn worlds(l: &Layout, f: &Facts, mut visit: impl FnMut(World) -> bool) -> bool {
    let mut lives = vec![0u64];
    for (g, (least, most)) in l.groups.iter().zip(&f.populations) {
        lives = lives.iter().flat_map(|s| (*least..=*most).map(move |n| s | (low(n) as u64) << g.first)).collect();
    }
    let undeclared = l.undeclared();
    for live in lives.into_iter().filter(|live| (live & undeclared).count_ones() <= 1) {
        let here = |c: &Cell| c.slots & !live == 0;
        let cells = l.cells.iter().enumerate().filter(|(_, c)| here(c)).fold(0u128, |m, (i, _)| m | 1 << i);
        for free in subsets(cells & !f.known) {
            if !visit(World { live, cells: free | (f.values & cells) }) {
                return false;
            }
        }
    }
    true
}

/// First failure and first lack of a value of one goal.
#[derive(Clone, Default)]
pub struct Finding {
    pub failed: Option<(Place, Env)>,
    pub undefined: Option<(Place, Undef)>,
    pub witness: Option<Place>,
}

/// Steps kept before the exploration is cut short.
const MAX_STEPS: usize = 2_000_000;

pub struct Search<'a, 'm> {
    pub e: Engine<'a, 'm>,
    pub constraints: Constraints<'a, 'm>,
    pub x: Explored,
    index: HashMap<World, usize>,
    /// Steps already listed: start, exit, deliveries and, where it matters, the invocation.
    seen: HashSet<(usize, World, u128, Option<Invocation>)>,
    /// By index into [`Model::claims`].
    pub claims: HashMap<usize, Finding>,
    /// By index into [`Engine::goals`].
    pub goals: Vec<Finding>,
    /// Patterns of step variables: steps by such invocations are kept apart.
    pub watch_steps: Vec<&'a Pattern>,
    /// Methods with an outer success in a committed step.
    pub succeeded: HashSet<MethodId>,
    pub complete: bool,
    pub limit: usize,
}

impl<'a, 'm> Search<'a, 'm> {
    pub fn new(e: Engine<'a, 'm>, limit: usize) -> Self {
        let goals = vec![Finding::default(); e.goals.len()];
        let claims = e.s.m.claims.iter().enumerate().filter(|(_, c)| c.kind == ClaimKind::Requires);
        let claims = claims.map(|(i, _)| (i, Finding::default())).collect();
        Search {
            constraints: Constraints::new(e.s),
            e,
            x: Explored::default(),
            index: HashMap::new(),
            seen: HashSet::new(),
            claims,
            goals,
            watch_steps: vec![],
            succeeded: HashSet::new(),
            complete: true,
            limit,
        }
    }

    /// Test the goals of these timings at one point.
    fn test(&mut self, at: &At, place: Place, wanted: impl Fn(Timing) -> bool) {
        let s = self.e.s;
        for (i, found) in &mut self.claims {
            let c = &s.m.claims[*i];
            if found.failed.is_some() || !wanted(c.timing) {
                continue;
            }
            match s.claim(c, at) {
                Ok(None) | Err(Undef::NoPrevious) => {}
                Ok(Some(env)) => found.failed = Some((place, env)),
                Err(u) => found.undefined = found.undefined.take().or(Some((place, u))),
            }
        }
    }

    /// Add a world unless it is known up to renaming.
    fn node(&mut self, w: World, depth: usize, via: Option<usize>) {
        let (world, names) = self.e.s.l.canonical(&w);
        if let Some(i) = self.index.get(&world) {
            // A later pass may find a shorter way.
            let n = &mut self.x.nodes[*i];
            if depth < n.depth {
                (n.depth, n.via) = (depth, via.map(|s| (s, names)));
            }
            return;
        }
        if self.x.nodes.len() >= self.limit {
            self.complete = false;
            return;
        }
        let i = self.x.nodes.len();
        self.index.insert(world, i);
        self.x.nodes.push(Node { world, depth, via: via.map(|s| (s, names)) });
        self.test(&At::world(world), Place::Node(i), |t| matches!(t, Timing::Stable | Timing::World));
        if via.is_none() {
            let at = At { first: true, ..At::world(world) };
            self.test(&at, Place::Node(i), |t| {
                matches!(t, Timing::Start | Timing::Arrival | Timing::StartOrArrival | Timing::Step)
            });
        }
    }

    pub fn starts(&mut self, f: &Facts) {
        let mut seen = 0usize;
        let l = &self.e.s.l;
        let mut all = vec![];
        let listed = worlds(l, f, |w| {
            seen += 1;
            if self.constraints.start(w) {
                all.push(w);
            }
            seen < 1 << 22
        });
        self.complete &= listed;
        all.into_iter().for_each(|w| self.node(w, 0, None));
    }

    /// Explore all histories of this length. Passes with less nesting come first: they are cheap,
    /// give the simplest histories, and leave something to show if the work bound cuts the rest.
    pub fn explore(&mut self, steps: usize) {
        for nesting in 0..=self.e.bounds.depth {
            for depth in 0..steps {
                let here: Vec<usize> = (0..self.x.nodes.len()).filter(|n| self.x.nodes[*n].depth == depth).collect();
                for n in here {
                    self.expand(n, depth + 1, nesting);
                    if self.e.exhausted() || self.x.steps.len() > MAX_STEPS {
                        self.complete = false;
                        return;
                    }
                }
            }
        }
    }

    /// Outer operations that can begin in a world. Someone outside must be allowed to make an
    /// outer call, of an unlisted method like of a declared one (D61).
    fn operations(&mut self, pre: World) -> Vec<Invocation> {
        let outside =
            Active { invocation: Invocation { actor: Actor::External, receiver: None, args: vec![] }, entry: pre };
        let all = self.e.invocations(&pre);
        let allowed = |by: &&Invocation| self.e.p.allows(self.e.s, &outside, &Action::Invoke(by), &pre, None, &[]);
        // Declared methods first: their histories explain more than those of unknown actors.
        let (known, unknown): (Vec<_>, Vec<_>) =
            all.iter().filter(allowed).cloned().partition(|by| matches!(by.actor, Actor::Method(_)));
        known.into_iter().chain([outside.invocation.clone()]).chain(unknown).collect()
    }

    /// The committed steps from every start, without going further.
    pub fn all_steps(&mut self) -> Vec<Step> {
        let limits = self.e.no_limits();
        let mut out = vec![];
        for from in 0..self.x.nodes.len() {
            let pre = self.x.nodes[from].world;
            for by in self.operations(pre) {
                for o in &self.e.run(&by, pre, limits, self.e.bounds.depth).outcomes {
                    if self.constraints.step(pre, o.world, o.delivered) {
                        out.push(Step::new(from, pre, &by, o));
                    }
                }
            }
        }
        out
    }

    fn expand(&mut self, n: usize, depth: usize, nesting: usize) {
        let pre = self.x.nodes[n].world;
        let limits = self.e.no_limits();
        for by in &self.operations(pre) {
            let run = self.e.run(by, pre, limits, nesting);
            for o in &run.outcomes {
                let new_fact = o.fact.is_some_and(|f| !self.e.known[f as usize]);
                if o.fact.is_some() && !new_fact || !self.constraints.step(pre, o.world, o.delivered) {
                    continue;
                }
                if !o.refused {
                    self.succeeded.extend(outer(by, &o.trace));
                }
                let label =
                    (!o.refused && self.watch_steps.iter().any(|p| self.e.s.may_match(p, by))).then(|| by.clone());
                let new_step = self.seen.insert((n, o.world, o.delivered, label));
                if !new_step && !new_fact {
                    continue;
                }
                let i = self.x.steps.len();
                self.x.steps.push(Step::new(n, pre, by, o));
                if new_fact {
                    self.learn(o.fact.expect("checked"), i);
                }
                if new_step {
                    let at = At { delivered: o.delivered, ..At::pair(pre, o.world) };
                    self.test(&at, Place::Step(i), |t| {
                        matches!(t, Timing::Start | Timing::Arrival | Timing::StartOrArrival | Timing::Step)
                    });
                    self.node(o.world, depth, Some(i));
                }
            }
        }
    }

    /// File a fact that a committed step has shown.
    fn learn(&mut self, f: u32, step: usize) {
        self.e.known[f as usize] = true;
        match self.e.facts[f as usize].clone() {
            Fact::Goal { goal, undefined } => {
                let place = Place::Step(step);
                match undefined {
                    None => {
                        self.goals[goal].failed =
                            Some((place, broken(&self.x.steps[step].trace, goal).unwrap_or_default()))
                    }
                    Some(u) => self.goals[goal].undefined = Some((place, u)),
                }
            }
            Fact::Attempt { payload, world } => {
                let (effect, payload) = self.e.s.l.payloads[payload].clone();
                self.x.events.push(Attempt { effect, payload, world, step });
            }
            Fact::Success { invocation, entry, children } => {
                self.x.successes.push(Success { invocation, entry, children, step })
            }
            Fact::Part { invocation, entry, exit, delivered } => {
                self.x.parts.push(Part { invocation, entry, exit, delivered, step })
            }
        }
    }

    /// Goals about histories, after the exploration.
    pub fn behavior(&mut self) {
        let s = self.e.s;
        for (i, found) in &mut self.claims {
            let c = &s.m.claims[*i];
            let attempt = |g: &GoalKind| matches!(g, GoalKind::Attempt(a) if a == i);
            if c.timing != Timing::Behavior || self.e.goals.iter().any(attempt) {
                continue;
            }
            for (n, node) in self.x.nodes.iter().enumerate() {
                self.x.decided_by.set(None);
                let at = At { first: node.via.is_none(), explored: Some(&self.x), ..At::world(node.world) };
                let place = |x: &Explored| x.decided_by.get().unwrap_or(Place::Node(n));
                match s.claim(c, &at) {
                    Ok(None) => found.witness = found.witness.or(self.x.decided_by.get()),
                    Ok(Some(env)) => {
                        found.failed = Some((place(&self.x), env));
                        break;
                    }
                    Err(u) => found.undefined = found.undefined.take().or(Some((place(&self.x), u))),
                }
            }
        }
    }

    /// The first boundary at which a relation holds for some live arguments.
    pub fn reach(&self, r: &Relation) -> Option<(Place, Vec<Val>)> {
        let s = self.e.s;
        let at_nodes = self
            .x
            .nodes
            .iter()
            .enumerate()
            .map(|(i, n)| (Place::Node(i), At { first: n.via.is_none(), ..At::world(n.world) }));
        let at_steps = self
            .x
            .steps
            .iter()
            .enumerate()
            .map(|(i, t)| (Place::Step(i), At { delivered: t.delivered, ..At::pair(t.pre, t.post) }));
        at_nodes.chain(at_steps).find_map(|(place, at)| {
            let at = At { explored: Some(&self.x), ..at };
            s.instances_of(r, &at.cur).into_iter().find(|a| s.read(r.id, a, &at) == Ok(true)).map(|a| (place, a))
        })
    }
}

/// Declared methods that somebody outside entered in an operation, and that succeeded.
fn outer(by: &Invocation, t: &Trace) -> Vec<MethodId> {
    let id = |i: &Invocation| if let Actor::Method(id) = i.actor { Some(id) } else { None };
    let mut out: Vec<MethodId> = id(by).into_iter().collect();
    let mut at = t.as_ref().filter(|_| by.actor == Actor::External);
    while let Some(link) = at {
        if let Event::Call { invocation, refused: false, .. } = &link.item {
            out.extend(id(invocation));
        }
        at = link.before.as_ref();
    }
    out
}

/// Values of the variables where a goal failed, wherever that was in the call tree.
fn broken(t: &Trace, goal: usize) -> Option<Env> {
    let mut at = t.as_ref();
    while let Some(link) = at {
        let found = match &link.item {
            Event::Broken { goal: g, env } if *g == goal => Some(env.clone()),
            Event::Attempt { broken: Some((g, env)), .. } if *g == goal => Some(env.clone()),
            Event::Call { inside, .. } => broken(inside, goal),
            _ => None,
        };
        if found.is_some() {
            return found;
        }
        at = link.before.as_ref();
    }
    None
}

/// What the formulas in play ask about occurrences.
#[derive(Default)]
pub struct Watch<'e> {
    /// Effects under `generated`, and those asked about per receiver with the receiver's type.
    pub generated: Vec<EffectId>,
    pub local: Vec<(EffectId, TypeId)>,
    pub attempts: Vec<EffectId>,
    pub calls: Vec<(&'e Pattern, &'e Pattern)>,
    pub steps: Vec<&'e Pattern>,
    seen: HashSet<RelId>,
}

impl<'e> Watch<'e> {
    /// Collect from a formula and every definition it uses.
    pub fn add(&mut self, m: &'e Model, e: &'e Expr) {
        let mut relations = vec![];
        e.walk(&mut |e| match &e.kind {
            ExprKind::Read(r, _) => relations.push(*r),
            ExprKind::Given(g, _) => m.given(*g).cases.iter().for_each(|c| self.add(m, &c.filter)),
            ExprKind::Generated { effect, local, .. } => {
                self.generated.push(*effect);
                if let Some(Ty::Named(t)) = local.as_ref().map(|r| &r.ty) {
                    self.local.push((*effect, *t));
                }
            }
            ExprKind::ForStep { pattern, .. } => self.steps.push(pattern),
            ExprKind::ForEvent { effect, .. } => self.attempts.push(*effect),
            ExprKind::Invokes(a, b) => self.calls.push((a, b)),
            _ => {}
        });
        relations.into_iter().for_each(|r| self.relation(m, r));
    }

    pub fn relation(&mut self, m: &'e Model, r: RelId) {
        if !self.seen.insert(r) {
            return;
        }
        match &m.relation(r).definition {
            Definition::Derived(cases) => cases.iter().for_each(|c| self.add(m, &c.body)),
            Definition::Abstract => {
                let by = m.types.iter().map(|t| m.realization(r, t.id)).filter(|x| *x != r);
                by.collect::<Vec<_>>().into_iter().for_each(|x| self.relation(m, x))
            }
            Definition::Primitive(_) => {}
        }
    }
}
