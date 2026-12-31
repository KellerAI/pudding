//! Whether a method can keep its promises (semantics A7).
//!
//! From one input this is a game. The method chooses its writes, introductions, attempts, optional
//! calls and its result. Each callee then picks any outcome that its contract allows. The order of
//! independent required calls is nobody's choice: there is a game for each, and the method has to win all. The input is feasible if the method can always reach a legal refusal or a success
//! that the model constraints accept as the next committed world. A refusal that no guard asks for is
//! legal once nothing is outstanding that could decide otherwise (`exec.rs`, `Engine::may_decline`).
//!
//! That alone would let a method that owes no success ignore its required calls. So there is one more
//! game for each of them that is neither `fallible`: if it can be made
//! at all, the method has to have a way to make it so that every answer is handled.

use crate::act::*;
use crate::exec::*;
use crate::layout::*;
use pudding_sema::authority::Actor;
use pudding_sema::core::{Method, VarId};
use std::collections::{HashMap, VecDeque};
use std::hash::Hash;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Continuation {
    Exists,
    /// None, though the scope offers a newcomer of every type that may be introduced: the input is
    /// stuck, unless several newcomers of one type together would help.
    None,
    /// None in this scope, where some type that may be introduced has no object left at all.
    ScopeTooSmall,
    /// The work bound was reached.
    GaveUp,
}

/// Positions with the number of optional calls made so far.
pub(crate) struct Game<S> {
    pub states: Vec<(S, usize)>,
    index: HashMap<(S, usize), usize>,
    pub won: Vec<bool>,
    /// Moves with the number of replies not yet won, and the state they leave.
    moves: Vec<(usize, usize)>,
    /// Moves that wait for each state.
    waiting: Vec<Vec<usize>>,
    pub queue: VecDeque<usize>,
}

impl<S> Default for Game<S> {
    fn default() -> Game<S> {
        Game {
            states: vec![],
            index: HashMap::new(),
            won: vec![],
            moves: vec![],
            waiting: vec![],
            queue: VecDeque::new(),
        }
    }
}

impl<S: Clone + Eq + Hash> Game<S> {
    pub fn state(&mut self, st: S, used: usize) -> usize {
        if let Some(i) = self.index.get(&(st.clone(), used)) {
            return *i;
        }
        let i = self.states.len();
        self.index.insert((st.clone(), used), i);
        self.states.push((st, used));
        self.won.push(false);
        self.waiting.push(vec![]);
        self.queue.push_back(i);
        i
    }

    /// A move that wins once all replies are won.
    pub fn play(&mut self, from: usize, mut replies: Vec<usize>) {
        replies.sort();
        replies.dedup();
        replies.retain(|r| !self.won[*r]);
        if replies.is_empty() {
            return self.win(from);
        }
        let id = self.moves.len();
        self.moves.push((replies.len(), from));
        replies.into_iter().for_each(|r| self.waiting[r].push(id));
    }

    pub fn win(&mut self, at: usize) {
        let mut todo = vec![at];
        while let Some(i) = todo.pop() {
            if std::mem::replace(&mut self.won[i], true) {
                continue;
            }
            for id in std::mem::take(&mut self.waiting[i]) {
                self.moves[id].0 -= 1;
                if self.moves[id].0 == 0 {
                    todo.push(self.moves[id].1);
                }
            }
        }
    }
}

/// More orders than these are not tried, which can only make a method look more able than it is.
const ORDERS: usize = 24;

/// Orders of the required calls in which each comes after those whose answers it mentions.
fn orders(x: &Method) -> Vec<Vec<usize>> {
    fn go(x: &Method, done: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        let calls = &x.contract.calls;
        if done.len() == calls.len() {
            out.push(done.clone());
        }
        for c in 0..calls.len() {
            let answered = |v: &VarId| done.iter().any(|d| calls[*d].body.binding == Some(*v));
            if out.len() < ORDERS && !done.contains(&c) && calls[c].body.needs.iter().all(answered) {
                done.push(c);
                go(x, done, out);
                done.pop();
            }
        }
    }
    let mut out = vec![];
    go(x, &mut vec![], &mut out);
    if out.is_empty() {
        out.push((0..x.contract.calls.len()).collect());
    }
    out
}

impl Engine<'_, '_> {
    /// Groups of which every object is live.
    pub(crate) fn full_groups(&self, w: &World) -> u64 {
        let all = self.s.l.groups.iter().enumerate();
        let undeclared = w.live & self.s.l.undeclared() != 0;
        all.filter(|(_, g)| {
            g.capacity == 0 || (g.undeclared && undeclared) || w.live >> (g.first + g.capacity - 1) & 1 == 1
        })
        .fold(0, |s, (i, _)| s | 1 << i)
    }

    /// `commits` tells whether the model constraints accept a step.
    pub fn continuation(
        &mut self,
        i: &Invocation,
        entry: World,
        depth: usize,
        commits: &mut dyn FnMut(World, World, u128) -> bool,
    ) -> Continuation {
        let record = std::mem::replace(&mut self.record, false);
        // Most methods manage alone. Optional helpers are tried only when that fails.
        let full = self.full_groups(&entry);
        let mut answer = Continuation::None;
        for children in [0, self.bounds.children] {
            let (won, hit) = self.watching_scope(|e| e.play_all(i, entry, children, depth, commits));
            answer = match (won, hit) {
                (true, _) => Continuation::Exists,
                _ if self.exhausted() => Continuation::GaveUp,
                (false, hit) if hit & full != 0 => Continuation::ScopeTooSmall,
                _ => Continuation::None,
            };
            if answer == Continuation::Exists {
                break;
            }
        }
        self.record = record;
        answer
    }

    fn play_all(
        &mut self,
        i: &Invocation,
        entry: World,
        children: usize,
        depth: usize,
        commits: &mut dyn FnMut(World, World, u128) -> bool,
    ) -> bool {
        let Actor::Method(id) = i.actor else { return true };
        let x = self.s.m.method(id);
        let by = Active { invocation: i.clone(), entry };
        let orders = orders(x);
        match self.owes_at_entry(&by, x) {
            (true, true) => return false,
            (false, true) => return true,
            (true, false) => return orders.iter().all(|o| self.play(i, entry, children, depth, commits, None, o)),
            (false, false) => {}
        }
        let plain: Vec<usize> = (0..x.contract.calls.len()).filter(|c| !x.contract.calls[*c].body.fallible).collect();
        let games = || std::iter::once(None).chain(plain.iter().copied().map(Some));
        orders.iter().all(|o| games().all(|handles| self.play(i, entry, children, depth, commits, handles, o)))
    }

    /// With `handles`, the method wins as soon as it has made this call and handled the answer, or if it
    /// can never make it. A call that can never be made where it comes in `order` comes after the next.
    #[allow(clippy::too_many_arguments)]
    fn play(
        &mut self,
        i: &Invocation,
        entry: World,
        children: usize,
        depth: usize,
        commits: &mut dyn FnMut(World, World, u128) -> bool,
        handles: Option<usize>,
        order: &[usize],
    ) -> bool {
        let mut order = order.to_vec();
        for _ in 0..=order.len() * order.len() {
            match self.play_in(i, entry, children, depth, commits, handles, &order) {
                Ok(won) => return won,
                Err(late) => {
                    let at = order.iter().position(|c| *c == late).expect("a call of this order");
                    order.swap(at, at + 1);
                }
            }
        }
        // They wait for each other. To call it stuck would need more.
        true
    }

    /// The call that kept others waiting and was never made, if the game was not won.
    #[allow(clippy::too_many_arguments)]
    fn play_in(
        &mut self,
        i: &Invocation,
        entry: World,
        children: usize,
        depth: usize,
        commits: &mut dyn FnMut(World, World, u128) -> bool,
        handles: Option<usize>,
        order: &[usize],
    ) -> Result<bool, usize> {
        let Actor::Method(id) = i.actor else { return Ok(true) };
        let x = self.s.m.method(id);
        let by = Active { invocation: i.clone(), entry };
        let outer = self.no_limits();
        let limits = self.inside(&by, outer);
        let owes = self.owes_at_entry(&by, x).0;
        let (mut made, mut blocked) = (0u32, 0u32);
        let mut g = Game::default();
        let root = g.state(Engine::start(&by), 0);
        while let Some(n) = g.queue.pop_front() {
            if g.won[root] || self.exhausted() {
                break;
            }
            if g.won[n] {
                continue;
            }
            self.work += 1;
            let (st, used) = g.states[n].clone();
            if handles.is_none() {
                let ends = self.may_decline(&by, x, &st) && self.refusal(&by, &st, &None, limits).is_some()
                    || self.successes(&by, &st, &None).iter().any(|o| commits(entry, o.world, o.delivered));
                if ends {
                    g.win(n);
                    continue;
                }
            }
            for (next, _) in self.direct(&by, &st, limits) {
                let to = g.state(next, used);
                g.play(n, vec![to]);
            }
            let here = (st, None);
            for e in (0..x.contract.emissions.len()).filter(|e| here.0.emitted >> e & 1 == 0) {
                for (next, _) in self.emit(&by, x, e, &here, limits) {
                    let to = g.state(next, used);
                    g.play(n, vec![to]);
                }
            }
            for c in order.iter().copied().filter(|c| here.0.called >> c & 1 == 0).take(1) {
                // A callee without any outcome is itself stuck and helps nobody.
                let Some(all) =
                    self.required(&by, x, c, &here, limits, depth.saturating_sub(1)).filter(|r| !r.is_empty())
                else {
                    blocked |= 1 << c;
                    continue;
                };
                made |= 1 << c;
                let mut replies = vec![];
                let mut sound = true;
                for r in all {
                    match r {
                        Next::Continue(st, _) => replies.push(g.state(st, used)),
                        Next::Refuse(st, trace) => sound &= self.refusal(&by, &st, &trace, limits).is_some(),
                        Next::Broken => sound = false,
                    }
                }
                if sound {
                    g.play(n, if handles == Some(c) { vec![] } else { replies });
                }
            }
            if used < children {
                for (child, run) in self.optional(&by, &here.0, limits, depth) {
                    let next: Vec<_> = run.outcomes.iter().filter_map(|o| self.absorb(&here.0, &child, o)).collect();
                    if !next.is_empty() {
                        let replies = next.into_iter().map(|st| g.state(st, used + 1)).collect();
                        g.play(n, replies);
                    }
                }
            }
        }
        let waits = match handles {
            Some(c) => 1 << c,
            None if owes => 0,
            None => self.awaited(x),
        };
        if !g.won[root] && !self.exhausted() {
            let others = &order[..order.len().saturating_sub(1)];
            if let Some(late) = others.iter().find(|c| (blocked & !made) >> **c & 1 == 1) {
                return Err(*late);
            }
        }
        // Nobody has to wait for the answer to a call that cannot be made.
        Ok(g.won[root] || waits & !made != 0 && !self.exhausted())
    }
}
