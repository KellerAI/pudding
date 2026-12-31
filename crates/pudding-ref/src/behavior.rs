//! Formulas about histories and occurrences, read off the explored steps.
//!
//! Worlds are explored up to renaming of objects, so "the same object in another history" means:
//! some object of its type there that plays its part. A fixed participant keeps its stable facts:
//! in another history it must agree on every stable row that mentions only fixed participants.

use crate::act::Invocation;
use crate::eval::*;
use crate::exec::{Outcome, Trace};
use crate::layout::*;
use pudding_sema::authority::Actor;
use pudding_sema::core::*;
use std::cell::RefCell;
use std::collections::HashMap;

/// A committed world, up to renaming.
#[derive(Clone, Debug)]
pub struct Node {
    pub world: World,
    /// Fewest steps from a start.
    pub depth: usize,
    /// The step that first led here, and how its exit was renamed. `None` for a start.
    pub via: Option<(usize, Vec<Atom>)>,
}

/// An explored step. Its exit is not renamed.
#[derive(Clone, Debug)]
pub struct Step {
    pub from: usize,
    pub pre: World,
    pub post: World,
    pub delivered: u128,
    pub by: Invocation,
    pub refused: bool,
    pub result: Option<Val>,
    pub trace: Trace,
}

impl Step {
    pub fn new(from: usize, pre: World, by: &Invocation, o: &Outcome) -> Step {
        Step {
            from,
            pre,
            post: o.world,
            delivered: o.delivered,
            by: by.clone(),
            refused: o.refused,
            result: o.result,
            trace: o.trace.clone(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Attempt {
    pub effect: EffectId,
    pub payload: Vec<Val>,
    pub world: World,
    pub step: usize,
}

/// A successful invocation at any depth, with its successful direct children.
#[derive(Clone, Debug)]
pub struct Success {
    pub invocation: Invocation,
    pub entry: World,
    pub children: Vec<Invocation>,
    pub step: usize,
}

/// A successful invocation that the outside caller made among others in one operation.
#[derive(Clone, Debug)]
pub struct Part {
    pub invocation: Invocation,
    pub entry: World,
    pub exit: World,
    pub delivered: u128,
    pub step: usize,
}

/// Values of step variables from here on are indices into [`Explored::parts`].
pub const PARTS: u32 = 1 << 31;

/// Where a history ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    Node(usize),
    Step(usize),
}

type Memo = HashMap<(usize, Vec<(VarId, Val)>, u128), (Truth, Option<Place>)>;

#[derive(Default)]
pub struct Explored {
    pub nodes: Vec<Node>,
    pub steps: Vec<Step>,
    pub events: Vec<Attempt>,
    pub successes: Vec<Success>,
    pub parts: Vec<Part>,
    /// The occurrence that decided the last behavioral formula.
    pub decided_by: std::cell::Cell<Option<Place>>,
    memo: RefCell<Memo>,
}

/// Occurrences where the fixed participants are live, once for each way to cast them.
struct Casting<'a, 'm> {
    s: &'a System<'m>,
    fixed: Vec<Atom>,
    /// Stable cells about fixed participants only.
    facts: Vec<usize>,
    here: World,
}

impl Casting<'_, '_> {
    fn roles(&self, there: &World) -> Vec<Vec<Atom>> {
        let l = &self.s.l;
        let mut all: Vec<Vec<Atom>> = vec![(0..l.slots as Atom).collect()];
        for (i, a) in self.fixed.iter().enumerate() {
            let g = l.group_of(*a).expect("fixed participants are objects");
            let pool: Vec<Atom> =
                (g.first..g.first + g.capacity).map(|x| x as Atom).filter(|x| there.live >> x & 1 == 1).collect();
            let used = |m: &[Atom], x: Atom| self.fixed[..i].iter().any(|b| m[*b as usize] == x);
            let extend = |m: Vec<Atom>| {
                let free: Vec<Atom> = pool.iter().copied().filter(|x| !used(&m, *x)).collect();
                free.into_iter().map(move |x| {
                    let mut m = m.clone();
                    m[*a as usize] = x;
                    m
                })
            };
            all = all.into_iter().flat_map(extend).collect();
        }
        all.retain(|m| {
            self.facts.iter().all(|c| {
                let cell = &l.cells[*c];
                let args: Vec<_> = cell.args.iter().map(|v| rename(*v, m)).collect();
                let d = l.cell(cell.relation, &args).expect("renaming keeps types");
                self.here.cells >> c & 1 == there.cells >> d & 1
            })
        });
        all
    }
}

fn cast(env: &Env, role: &[Atom]) -> Env {
    Env(env.0.iter().map(|(v, x)| (*v, rename(*x, role))).collect())
}

/// Variables mentioned anywhere in an expression, patterns included.
pub fn mentioned(e: &Expr) -> Vec<VarId> {
    let mut out = vec![];
    e.walk(&mut |e| match &e.kind {
        ExprKind::Var(v) | ExprKind::At(_, v, _) => out.push(*v),
        ExprKind::ForStep { pattern, .. } => out.extend(pattern_var(pattern)),
        ExprKind::Invokes(a, b) => out.extend(pattern_var(a).into_iter().chain(pattern_var(b))),
        _ => {}
    });
    out
}

fn pattern_var(p: &Pattern) -> Option<VarId> {
    match p.kind {
        PatternKind::Receiver(v) | PatternKind::Variable(v) => Some(v),
        _ => None,
    }
}

impl<'m> System<'m> {
    /// Replace the expressions in a pattern by variables that hold their present values: a
    /// changing selector is read in the enclosing world and the identity it selects is kept.
    fn fix(&self, p: &Pattern, at: &At, env: &mut Env, next: &mut u32) -> Result<Pattern, Undef> {
        let mut bind = |e: &mut Expr| -> Result<(), Undef> {
            let v = self.eval(e, at, env)?;
            *next -= 1;
            env.0.push((VarId(*next), v));
            e.kind = ExprKind::Var(VarId(*next));
            Ok(())
        };
        let mut p = p.clone();
        let list = match &mut p.kind {
            PatternKind::ReceiverMembers(e) => {
                bind(e)?;
                return Ok(p);
            }
            PatternKind::Method { receiver, args, .. } => {
                receiver.as_mut().map(&mut bind).transpose()?;
                args.as_mut()
            }
            PatternKind::Effect { args, .. } => args.as_mut(),
            _ => None,
        };
        for a in list.into_iter().flatten() {
            if let Arg::Is(e) = a {
                bind(e)?
            }
        }
        Ok(p)
    }

    pub(crate) fn behavior(&self, e: &Expr, at: &At, env: &mut Env) -> Truth {
        let x = at.explored.ok_or(Undef::NoHistories)?;
        if let ExprKind::ForMethod { quantifier, method, domain, body } = &e.kind {
            let all = self.methods_in(domain, at, env)?;
            return quantify(
                *quantifier,
                all.into_iter().map(|v| env.with(*method, v, |env| self.holds(body, at, env))),
            );
        }
        let names = mentioned(e);
        // `always` and its like speak of boundaries where all their participants are live, also those
        // that the body does not mention (A8).
        let temporal = matches!(e.kind, ExprKind::Temporal(..));
        let mut own = Env(env
            .0
            .iter()
            .copied()
            .filter(|b| names.contains(&b.0) || temporal && matches!(b.1, Val::Atom(_)))
            .collect());
        let mut next = u32::MAX;
        let patterns = match &e.kind {
            ExprKind::ForStep { pattern, .. } => vec![self.fix(pattern, at, &mut own, &mut next)?],
            ExprKind::Invokes(a, b) => {
                vec![self.fix(a, at, &mut own, &mut next)?, self.fix(b, at, &mut own, &mut next)?]
            }
            _ => vec![],
        };
        let mask = self.l.slots_of(&own.0.iter().map(|b| b.1).collect::<Vec<_>>());
        let fact = |c: &Cell| !c.mutable && c.slots != 0 && c.slots & !mask == 0;
        let facts: Vec<usize> = self.l.cells.iter().enumerate().filter(|(_, c)| fact(c)).map(|(i, _)| i).collect();
        let signature = facts.iter().fold(0, |s, c| s | (at.cur.cells & 1 << c));
        let key = (e as *const Expr as usize, own.0.clone(), signature);
        if let Some((t, place)) = x.memo.borrow().get(&key) {
            if place.is_some() {
                x.decided_by.set(*place);
            }
            return *t;
        }
        let casting = Casting { s: self, fixed: bits(mask as u128).map(|a| a as Atom).collect(), facts, here: at.cur };
        let (t, place) = self.search(e, &patterns, x, &casting, &own);
        if place.is_some() {
            x.decided_by.set(place);
        }
        x.memo.borrow_mut().insert(key, (t, place));
        t
    }

    fn search(
        &self,
        e: &Expr,
        patterns: &[Pattern],
        x: &Explored,
        casting: &Casting,
        own: &Env,
    ) -> (Truth, Option<Place>) {
        // Each closure below reports one occurrence; `stop` is the value that settles the formula.
        let mut unknown = None;
        let mut settles = |t: Truth, stop: bool| match t {
            Ok(b) => b == stop,
            // Formulas about the preceding world say nothing at a start.
            Err(Undef::NoPrevious) => false,
            Err(u) => {
                unknown = Some(u);
                false
            }
        };
        let with = |a: At<'static>| At { explored: Some(x), ..a };
        let (stop, found) = match &e.kind {
            ExprKind::Temporal(kind, body) => {
                let stop = *kind != Temporal::Always;
                let starts = x.nodes.iter().enumerate().filter(|(_, n)| n.via.is_none());
                let starts = starts.map(|(i, n)| (Place::Node(i), At { first: true, ..At::world(n.world) }));
                let exits = x
                    .steps
                    .iter()
                    .enumerate()
                    .map(|(i, s)| (Place::Step(i), At { delivered: s.delivered, ..At::pair(s.pre, s.post) }));
                let hit = starts.chain(exits).find(|(_, a)| {
                    let roles = casting.roles(&a.cur);
                    roles.iter().any(|r| settles(self.holds(body, &with(*a), &mut cast(own, r)), stop))
                });
                // `never` is false when something is found, `reachable` true.
                (*kind == Temporal::Reachable, hit.map(|h| h.0))
            }
            ExprKind::ForStep { quantifier, step, body, .. } => {
                let stop = *quantifier != Quantifier::All;
                // An operation made of several things is no invocation. Its parts may be.
                let whole = x.steps.iter().enumerate().filter(|(_, s)| !s.refused && s.by.actor != Actor::External);
                let whole = whole.map(|(i, s)| (i as u32, i, &s.by, s.post));
                let parts = x.parts.iter().enumerate().map(|(i, p)| (PARTS + i as u32, p.step, &p.invocation, p.exit));
                let hit = whole.chain(parts).find(|(i, _, by, exit)| {
                    casting.roles(exit).iter().any(|r| {
                        let mut env = cast(own, r);
                        let at = with(At::world(*exit));
                        self.matches_invocation(&patterns[0], by, &at, &mut env)
                            && settles(env.with(*step, Val::Step(*i), |env| self.holds(body, &at, env)), stop)
                    })
                });
                (stop, hit.map(|h| Place::Step(h.1)))
            }
            ExprKind::ForEvent { quantifier, event, effect, payload, body } => {
                let stop = *quantifier != Quantifier::All;
                let hit = x.events.iter().enumerate().filter(|(_, a)| a.effect == *effect).find(|(i, a)| {
                    casting.roles(&a.world).iter().any(|r| {
                        let mut env = cast(own, r);
                        env.0.push((*event, Val::Event(*i as u32)));
                        env.0.extend(payload.iter().copied().zip(a.payload.iter().copied()));
                        settles(self.holds(body, &with(At::world(a.world)), &mut env), stop)
                    })
                });
                (stop, hit.map(|h| Place::Step(h.1.step)))
            }
            ExprKind::Invokes(..) => {
                let hit = x.successes.iter().find(|s| {
                    casting.roles(&s.entry).iter().any(|r| {
                        let mut env = cast(own, r);
                        let at = with(At::world(s.entry));
                        self.matches_invocation(&patterns[0], &s.invocation, &at, &mut env)
                            && !s.children.iter().any(|c| self.matches_invocation(&patterns[1], c, &at, &mut env))
                    })
                });
                (false, hit.map(|s| Place::Step(s.step)))
            }
            other => unreachable!("not a behavioral formula: {other:?}"),
        };
        match (found, unknown) {
            (Some(p), _) => (Ok(stop), Some(p)),
            (None, Some(u)) => (Err(u), None),
            (None, None) => (Ok(!stop), None),
        }
    }

    fn methods_in(&self, d: &MethodDomain, at: &At, env: &mut Env) -> Result<Vec<Val>, Undef> {
        let m = self.m;
        let on = match d {
            MethodDomain::Receiver(e) => match self.eval(e, at, env)? {
                Val::Atom(a) => Some(a),
                other => unreachable!("receivers are objects: {other:?}"),
            },
            _ => None,
        };
        let exists = |x: &Method| !x.is_abstract || x.ty.is_some_and(|t| self.l.groups.iter().any(|g| g.ty == t));
        let chosen = |x: &&Method| match d {
            MethodDomain::All => exists(x),
            MethodDomain::Owner(o) => match m.owner(*o).kind {
                OwnerKind::Entity(t) => exists(x) && x.ty.is_some_and(|x| m.is_subtype(x, t)),
                _ => exists(x) && x.owner == *o,
            },
            MethodDomain::Receiver(_) => {
                matches!(x.receiver, Receiver::Instance(_)) && x.ty == on.map(|a| self.l.type_of(a))
            }
        };
        Ok(m.methods.iter().filter(chosen).map(|x| Val::Method(x.id.0, on)).collect())
    }

    /// A pattern might match an invocation, whatever its expressions denote.
    pub fn may_match(&self, p: &Pattern, i: &Invocation) -> bool {
        match (&p.kind, i.actor) {
            (PatternKind::Method { slot, .. }, Actor::Method(id)) => self.m.method(id).slot == *slot,
            (PatternKind::Method { .. } | PatternKind::Variable(_), Actor::Unknown(_)) => false,
            _ => true,
        }
    }
}
