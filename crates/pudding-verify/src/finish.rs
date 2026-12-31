//! That a method can always finish, for any number of objects (semantics.md, B5).
//!
//! The search in [`crate::feasible`] covers small worlds only. Here one particular way to finish is
//! written down symbolically and the unbounded encoding shows that it keeps every promise, from an
//! arbitrary committed world and for arbitrary inputs for which a success is owed. A way to finish is a short list of
//! writes of constants to places that the frame names, and a result. The entry may decide which way it
//! takes, so it is enough that in each situation one of them works.
//!
//! This handles methods that make no required call, deliver nothing and introduce nothing. If no way
//! is found, that says nothing about the method.
//!
//! Everything assumed about the worlds after the writes is a definition: the old world with some
//! places overwritten. So the assumptions cannot contradict each other unless no such entry exists.

use crate::acts::*;
use crate::encode::*;
use crate::induct::Induction;
use crate::observe::dependencies;
use crate::prover::Attempt;
use crate::session::Trouble;
use crate::trace::executable;
use crate::translate::{Env, Past, Translator, Val};
use pudding_sema::authority::{Actor, Direct, Place, PlaceKind};
use pudding_sema::core::*;
use pudding_smt::{Quantifier as Q, Term};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Duration;

/// Places that may be written, at most. There are three ways for each.
const PLACES: usize = 3;

/// A place, which may stand for many tuples.
struct Cell {
    relation: RelId,
    row: Vec<Option<Obj>>,
}

impl<'m> Induction<'m> {
    /// Whether the method can finish for every input for which it owes a success in a committed world, however
    /// many objects there are. On success the proofs that were used are left in `used`. The caller
    /// clears what earlier attempts used.
    pub(crate) fn always_finishes(&mut self, id: MethodId) -> Result<bool, Trouble> {
        let x = self.m.method(id);
        let off = self.prover.off.clone();
        let on = |id: &String| !off.contains(id);
        let k = &x.contract;
        let simple = !k.calls.iter().any(|c| on(&c.id)) && !k.emissions.iter().any(|c| on(&c.id));
        if !simple || executable(&self.auth, x).is_err() || self.auth.findings().iter().any(|f| f.method() == id) {
            return Ok(false);
        }
        // What is left out as a premise may not be left out as an obligation.
        let stated = self.m.claims.iter().filter(|c| c.kind == ClaimKind::Ensures && on(&c.id));
        if stated.into_iter().any(|c| !self.constraints.iter().any(|d| d.id == c.id)) {
            return Ok(false);
        }
        self.prover.session.push()?;
        let out = self.finds_a_way(x, &off);
        self.prover.session.pop()?;
        out
    }

    /// Run `f` with a limit for each query, and with patience of its own, so that nothing else gets
    /// less.
    pub(crate) fn hurried<T>(
        &mut self,
        limit: Duration,
        f: impl FnOnce(&mut Self) -> Result<T, Trouble>,
    ) -> Result<T, Trouble> {
        let usual = self.prover.session.timeout();
        self.prover.session.set_timeout(limit.min(usual))?;
        let out = crate::patience::with(2 * limit, || f(self));
        self.prover.session.set_timeout(usual)?;
        out
    }

    fn finds_a_way(&mut self, x: &'m Method, off: &BTreeSet<String>) -> Result<bool, Trouble> {
        let e = self.commit_world()?;
        let Some(agent) = self.agent(Actor::Method(x.id), e, Some(e))? else { return Ok(false) };
        let refused = |id: &str| off.contains(id);
        let nobody = Answers::new();
        let s = {
            let tr = Translator::new(&self.prover.enc);
            summary(&tr, x, &agent, None, &nobody, e, e, &self.givens, &refused)
        };
        // A guard that cannot be expressed is missing from the summary. Then nobody knows whether it
        // asks for a refusal; a success that it might ask for is taken to be owed.
        let missing = |list: &[Clause<Expr>]| list.iter().any(|c| s.omitted.contains(&c.id));
        if missing(&x.contract.rejects) {
            return Ok(false);
        }
        if !missing(&x.contract.accepts) {
            let owed = Term::or(s.accepts.into_iter().map(|g| g.term));
            self.prover.session.assert(&owed)?;
        }
        let open = Term::and(s.guards.into_iter().map(|g| Term::not(g.term)));
        let writes = self.auth.changes(Actor::Method(x.id));
        let Some(cells) = self.cells(x, &agent, e, &writes) else { return Ok(false) };
        if self.moves_a_binding(&cells) {
            return Ok(false);
        }
        let mut ways: Vec<Term> = vec![];
        for n in 0..3usize.pow(cells.len() as u32) {
            // Fewer writes first is not worth sorting for: there are at most 27.
            let choice = (0..cells.len()).map(|i| match n / 3usize.pow(i as u32) % 3 {
                0 => None,
                1 => Some(true),
                _ => Some(false),
            });
            let plan: Vec<(&Cell, bool)> = cells.iter().zip(choice).filter_map(|(c, v)| Some((c, v?))).collect();
            let Some((v, may)) = self.carry_out(&agent, e, &plan, &writes)? else { continue };
            let Some(kept) = self.kept(e, v) else { return Ok(false) };
            let Some(results) = self.results(x, &agent, e, v, off) else { return Ok(false) };
            ways.extend(results.into_iter().map(|r| Term::and([may.clone(), kept.clone(), r])));
        }
        let assumed = self.assumed();
        if let Attempt::Proved(p) =
            self.prover.entails(&[], &Term::and([open, Term::or(ways)]), &|id| assumed.contains(id))?
        {
            self.used.entry(usize::MAX).or_default().push(p);
            return Ok(true);
        }
        Ok(false)
    }

    /// The places that the method may change: those of its frame, or all that it may change by itself.
    fn cells(&self, x: &Method, agent: &Agent, e: World, writes: &[Direct]) -> Option<Vec<Cell>> {
        let places: Vec<Place> = match self.auth.frame(x.id) {
            Some(f) => f.into_iter().filter(|p| writes.iter().any(|d| d.place.kind == p.kind)).collect(),
            None => writes.iter().map(|d| d.place.clone()).collect(),
        };
        let tr = Translator::new(&self.prover.enc);
        let site = Site { givens: &self.givens, now: e, reading: Reading::Certain, any_state: false, grown: None };
        let bounds = pinned(&tr, &places, Some(x), agent, None, site);
        let rows = bounds.rows.into_iter();
        let cells: Vec<Cell> =
            rows.flat_map(|(relation, rows)| rows.into_iter().map(move |row| Cell { relation, row })).collect();
        (cells.len() <= PLACES).then_some(cells)
    }

    /// Whether some place that could be written matters to which object a `given` stands for. It would
    /// have to be shown that there is still exactly one.
    fn moves_a_binding(&self, cells: &[Cell]) -> bool {
        let (mut read, mut types) = (BTreeSet::new(), BTreeSet::new());
        for c in self.givens.keys().flat_map(|g| &self.m.given(*g).cases) {
            dependencies(self.m, &c.filter, &mut read, &mut types);
        }
        cells.iter().any(|c| read.contains(&c.relation))
    }

    /// The world after these writes, one after the other, and that each of them is permitted when it
    /// is made. `None` if that cannot be expressed.
    fn carry_out(
        &mut self,
        agent: &Agent,
        e: World,
        plan: &[(&Cell, bool)],
        writes: &[Direct],
    ) -> Result<Option<(World, Term)>, Trouble> {
        let (mut w, mut may) = (e, vec![]);
        for (cell, value) in plan {
            let decisions = writes.iter().filter(|d| d.place.kind == PlaceKind::Relation(cell.relation));
            let decisions: Vec<_> = decisions.map(|d| &d.decision).collect();
            let one: Option<Vec<Obj>> = cell.row.iter().cloned().collect();
            may.push(match one {
                _ if decisions.iter().any(|d| d.is_always()) => Term::tru(),
                // Many writes, each in a world of its own.
                None => return Ok(None),
                Some(args) => {
                    let args: Vec<Val> = args.into_iter().map(Val::Obj).collect();
                    let site =
                        Site { givens: &self.givens, now: w, reading: Reading::Certain, any_state: false, grown: None };
                    let tr = Translator::new(&self.prover.enc);
                    Term::or(decisions.iter().map(|d| allowed(&tr, d, agent, &args, site)).collect::<Vec<_>>())
                }
            });
            let name = self.name("write");
            let rows = BTreeMap::from([(cell.relation, vec![cell.row.clone()])]);
            // A definition that an undeclared descendant makes over this place may change with it.
            let v = self.prover.enc.changed(&name, w, Change { born: Born::Nobody, rows, unseen: true });
            // The new value, wherever the row fits. Nothing else is said about these tuples in `v`.
            let r = cell.relation;
            let params = &self.m.relation(r).params;
            let set = self.each_fitting(params, &cell.row, w, &mut vec![], &|args| {
                Term::iff(self.prover.enc.tuple(r, v, args), Term::bool(*value))
            });
            self.prover.session.assert(&set)?;
            self.ground(v)?;
            w = v;
        }
        Ok(Some((w, Term::and(may))))
    }

    /// `body` for all live arguments that agree with the row. An argument that is undefined fits
    /// nothing.
    fn each_fitting(
        &self,
        params: &[Ty],
        row: &[Option<Obj>],
        w: World,
        args: &mut Vec<Obj>,
        body: &dyn Fn(&[Obj]) -> Term,
    ) -> Term {
        let enc = &self.prover.enc;
        let Some((ty, rest)) = params.split_first() else { return body(args) };
        let (first, row) = row.split_first().expect("one entry per parameter");
        match first {
            Some(o) => {
                args.push(o.clone());
                let t = self.each_fitting(rest, row, w, args, body);
                args.pop();
                Term::implies(enc.same(o, o), t)
            }
            None => enc
                .each(Q::Forall, &Domain::Type(ty.clone()), w, &mut |o| {
                    args.push(o);
                    let t = self.each_fitting(rest, row, w, args, body);
                    args.pop();
                    Ok(t)
                })
                .expect("infallible body"),
        }
    }

    /// The constraints on a step from `e` to `v`. `None` if one of them cannot be expressed.
    fn kept(&self, e: World, v: World) -> Option<Term> {
        let mut out = vec![];
        for c in &self.constraints {
            let past = match c.timing {
                Timing::Stable | Timing::World => Past::None,
                Timing::Arrival | Timing::StartOrArrival | Timing::Step => Past::Step(e),
                // Nothing is attempted, and this is no start.
                Timing::Start | Timing::Attempt => continue,
                Timing::Behavior => return None,
            };
            let env = Env::new(v, past, &self.givens);
            out.push(Translator::new(&self.prover.enc).claim(c, &env).ok()?);
        }
        Some(Term::and(out))
    }

    /// That the promises hold at `v` for some result that the method might choose, as one formula or more.
    fn results(&self, x: &Method, agent: &Agent, e: World, v: World, off: &BTreeSet<String>) -> Option<Vec<Term>> {
        let enc = &self.prover.enc;
        let tr = Translator::new(enc);
        let none = Answers::new();
        // Every promise has to be there. A result that is missing hides them all.
        let promises = |result: Option<&Val>| -> Option<Term> {
            let s = summary(&tr, x, agent, result, &none, e, v, &self.givens, &|id| off.contains(id));
            let hidden =
                s.omitted.iter().any(|id| !x.contract.accepts.iter().chain(&x.contract.rejects).any(|g| g.id == *id));
            (!hidden).then(|| Term::and(s.ensures.into_iter().map(|t| t.term)))
        };
        let Some(r) = x.result else { return Some(vec![promises(None)?]) };
        let ty = &self.m.var(r).ty;
        match ty {
            Ty::Named(_) => {
                let mut fine = true;
                let some = enc.each(Q::Exists, &Domain::Type(ty.clone()), v, &mut |o| {
                    let t = promises(Some(&Val::Obj(o)));
                    fine &= t.is_some();
                    Ok(t.unwrap_or_else(Term::fals))
                });
                some.ok().filter(|_| fine).map(|t| vec![t])
            }
            Ty::Set(elem) => {
                let env = {
                    let mut env = Env::new(v, Past::Step(e), &self.givens);
                    bind(Some(x), agent, &mut env);
                    env
                };
                let all = x.contract.returns.iter().filter(|c| c.body.all && !off.contains(&c.id));
                let sets = all.map(|c| {
                    let domain = Domain::Type((**elem).clone());
                    enc.collect(&domain, v, &mut |o| tr.formula(&c.body.filter, &env.with_obj(c.body.element, o)))
                        .ok()
                        .map(Val::Set)
                });
                sets.map(|s| promises(Some(&s?))).collect()
            }
            _ => None,
        }
    }
}
