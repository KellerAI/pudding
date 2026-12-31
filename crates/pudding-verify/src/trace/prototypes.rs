//! Two ways to look for histories in something smaller, off unless `PD_PROTOTYPE` names them.
//!
//! `slice` leaves out what the target does not depend on, and `summary` puts contracts in the place
//! of required calls. Either way a hit is a candidate. It counts after the replay that every history
//! has to pass, in the whole model, and a miss says nothing: then the full search runs as always.

use super::*;
use crate::layout::Layout;
use crate::parts::Parts;
use crate::translate::entity_type;
use std::sync::OnceLock;

pub(crate) type Reads = (BTreeSet<RelId>, BTreeSet<TypeId>);

pub(super) fn is_on(which: &str) -> bool {
    static NAMES: OnceLock<String> = OnceLock::new();
    NAMES.get_or_init(|| std::env::var("PD_PROTOTYPE").unwrap_or_default()).split(',').any(|w| w == which)
}

/// What a target may depend on: what it reads, everyone who may change that, what they read and
/// call, and whatever a constraint ties to any of it.
#[derive(Clone, Debug, Default)]
pub struct Slice {
    relations: BTreeSet<RelId>,
    actors: BTreeSet<Actor>,
    /// By their topmost types.
    families: BTreeSet<TypeId>,
}

impl Slice {
    fn new(set: &Setting, seed: &Reads, methods: &[MethodId]) -> Slice {
        let m = set.m;
        let auth = Authority::with(m, set.policies.clone());
        let (parts, layout) = (Parts::new(m), Layout::new(m));
        let constraints: Vec<Reads> = set.constraints.iter().map(|c| parts.of_claim(c)).collect();
        let outer: BTreeSet<Actor> = outer_actors(&auth).into_iter().collect();
        let mut out = Slice::default();
        let mut open = vec![seed.clone()];
        let mut wanted: Vec<Actor> = methods.iter().map(|x| Actor::Method(*x)).collect();
        // Those that everybody has, and what each may do by itself.
        let own: Vec<(Actor, BTreeSet<PlaceKind>, BTreeSet<Actor>)> = auth
            .actors()
            .into_iter()
            .map(|a| {
                let frame = if let Actor::Method(id) = a { auth.frame(id) } else { None };
                let framed = |k: PlaceKind| frame.as_ref().is_none_or(|f| f.iter().any(|p| p.kind == k));
                let places = auth.changes(a).into_iter().chain(auth.creates(a)).map(|d| d.place.kind);
                let calls = match a {
                    Actor::External => BTreeSet::new(),
                    _ => auth.calls(a).iter().filter_map(|c| target_actor(c.callee)).collect(),
                };
                (a, places.filter(|k| framed(*k)).collect(), calls)
            })
            .collect();
        loop {
            let before = (out.relations.len(), out.actors.len(), out.families.len());
            for a in std::mem::take(&mut wanted) {
                if !out.actors.insert(a) {
                    continue;
                }
                let Actor::Method(id) = a else { continue };
                let x = m.method(id);
                open.push(parts.of_method(x));
                let calls = x.contract.calls.iter().flat_map(|c| [Some(&c.body.primary), c.body.backup.as_ref()]);
                wanted.extend(calls.flatten().flat_map(|c| auth.dispatch(c)).map(Actor::Method));
            }
            for (relations, types) in std::mem::take(&mut open) {
                for r in relations {
                    out.families.extend(
                        m.relation(r).params.iter().filter_map(|t| entity_type(m, t)).map(|t| layout.family(t)),
                    );
                    out.relations.insert(r);
                }
                out.families.extend(types.into_iter().map(|t| layout.family(t)));
            }
            let touches = |k: &PlaceKind| match k {
                PlaceKind::Relation(r) => out.relations.contains(r),
                PlaceKind::New(t) => out.families.contains(&layout.family(*t)),
                PlaceKind::Effect(_) => false,
            };
            for (a, places, calls) in &own {
                // Someone has to call what nobody outside may.
                let needed = |b: &Actor| out.actors.contains(b) && !outer.contains(b);
                if places.iter().any(touches) || calls.iter().any(needed) {
                    wanted.push(*a);
                }
            }
            for reads in &constraints {
                if reads.0.iter().any(|r| out.relations.contains(r)) {
                    open.push(reads.clone());
                }
            }
            wanted.retain(|a| !out.actors.contains(a));
            if wanted.is_empty() && before == (out.relations.len(), out.actors.len(), out.families.len()) {
                break;
            }
        }
        out.actors.insert(Actor::External);
        out
    }

    pub(super) fn has(&self, a: Actor) -> bool {
        self.actors.contains(&a)
    }
    pub(super) fn reads(&self, r: RelId) -> bool {
        self.relations.contains(&r)
    }

    /// Classes of which there is nothing.
    pub(super) fn absent(&self, m: &Model) -> Vec<Class> {
        let layout = Layout::new(m);
        layout.families().into_iter().filter(|t| !self.families.contains(t)).flat_map(|t| layout.classes(t)).collect()
    }

    /// The setting in which only this is there.
    fn within<'m>(self, set: &Setting<'m>) -> Setting<'m> {
        let parts = Parts::new(set.m);
        let mine = |c: &&Claim| {
            let (relations, types) = parts.of_claim(c);
            let layout = Layout::new(set.m);
            relations.is_subset(&self.relations) && types.iter().all(|t| self.families.contains(&layout.family(*t)))
        };
        let constraints = set.constraints.iter().copied().filter(|c| mine(c)).collect();
        Setting { constraints, slice: Some(Rc::new(self)), ..copy(set) }
    }

    fn text(&self, m: &Model) -> String {
        let auth = Authority::new(m);
        let stored = m.relations.iter().filter(|r| !matches!(r.definition, Definition::Derived(_))).count();
        format!(
            "slice relations={}/{stored} actors={}/{} families={}/{}",
            self.relations.len(),
            self.actors.len(),
            auth.actors().len(),
            self.families.len(),
            Layout::new(m).families().len()
        )
    }
}

/// Candidates for one question, before it is asked again about less.
const TRIES: usize = 20;
/// Worlds between which one summarised call is looked for, for one history.
const FILLS: usize = 400;

/// One invocation of which only the contract was used: between which worlds it runs.
struct Gap {
    entry: WorldValue,
    exit: WorldValue,
}

/// Searches for what is behind summaries, one method each.
#[derive(Default)]
pub(super) struct Fillers<'m> {
    of: BTreeMap<MethodId, History<'m>>,
    known: HashMap<String, Option<Invocation>>,
    left: usize,
}

impl<'m> Hunt<'m> {
    // ---- Slices ----

    /// What the next searches are about.
    pub(crate) fn about(&mut self, claim: Option<&Claim>) {
        self.seed = claim.filter(|_| is_on("slice")).map(|c| Parts::new(self.set.m).of_claim(c));
    }

    /// The search in the slice, and the history in the whole model if there is one.
    pub(super) fn search_slice(&mut self, least: usize, target: Target_<'_, 'm>, small: bool) -> Option<Confirmed> {
        if !is_on("slice") || self.set.slice.is_some() || self.set.anywhere.is_some() {
            return None;
        }
        let slice = Slice::new(&self.set, self.seed.as_ref()?, &[]);
        profile::note(|| slice.text(self.set.m));
        let _phase = profile::span("sliced search");
        let mut hunt = Hunt::new(slice.within(&self.set));
        let found = sized(|| hunt.search_for(least, target, small)).ok()?.ok()?;
        let Hunted::Found(c) = found else {
            profile::add("slice: nothing found", 1);
            return None;
        };
        self.widen(&hunt, &c)
    }

    /// Successes of methods, each looked for in its own slice.
    pub(super) fn sliced_successes(&mut self, methods: &[MethodId]) {
        if !is_on("slice") || self.set.slice.is_some() {
            return;
        }
        let _phase = profile::span("sliced search");
        for x in methods {
            if self.succeeded.contains(x) {
                continue;
            }
            let slice = Slice::new(&self.set, &Parts::new(self.set.m).of_method(self.set.m.method(*x)), &[*x]);
            profile::note(|| slice.text(self.set.m));
            let mut hunt = Hunt::new(slice.within(&self.set));
            let _ = sized(|| hunt.look_for_successes(&[*x]));
            let ends = std::mem::take(&mut hunt.shown);
            if ends.is_empty() {
                profile::add("slice: nothing found", 1);
            }
            for c in ends {
                self.widen(&hunt, &c);
            }
        }
    }

    /// The history with an admitted start of everything else, in which nothing else happens.
    fn widen(&mut self, sliced: &Hunt<'m>, c: &Confirmed) -> Option<Confirmed> {
        let slice = sliced.set.slice.clone().expect("a slice");
        let (start, steps) = c.script().clone();
        let deadline = room::now() + HUNT;
        let whole = sized(|| {
            self.with_history(LEVELS[0], 0, |h| {
                let w = h.world(0);
                let absent: BTreeSet<Class> = slice.absent(h.enc.layout().m).into_iter().collect();
                let mut wanted = vec![];
                for (f, v) in Fact::all_of(&h.enc, &start) {
                    let known = match &f {
                        Fact::Live(Elem::Object(class, _)) => !absent.contains(class),
                        Fact::Live(_) => true,
                        Fact::Row(r, row) => slice.reads(*r) && row.iter().all(|e| start.is_live(*e)),
                    };
                    if known {
                        wanted.push(literal(f.at(&h.enc, w), v));
                    }
                }
                h.find(0, &wanted, false, deadline)
            })
        });
        let Ok(Ok(Sought::Found(whole, _))) = whole else {
            profile::add("slice: no start for the rest", 1);
            return None;
        };
        match self.confirm(whole, &steps) {
            Ok(c) => {
                profile::add("slice: replayed", 1);
                Some(c)
            }
            Err(why) => {
                profile::add("slice: replay failed", 1);
                profile::note(|| format!("slice: replay failed: {why}"));
                None
            }
        }
    }

    // ---- Summaries ----

    /// Successes of methods from histories in which required calls are summarised at first.
    pub(super) fn summarised_successes(&mut self, methods: &[MethodId]) -> Result<(), Trouble> {
        if !is_on("summary") {
            return Ok(());
        }
        let _phase = profile::span("summaries");
        let set = Setting { brief: true, wide: true, ..copy(&self.set) };
        let mut h = History::new(&set, LEVELS[0])?;
        let mut fillers = Fillers::default();
        for k in 1..=self.set.steps {
            h.extend(&set)?;
            let mut open: Vec<Vec<MethodId>> = vec![methods.to_vec()];
            while let Some(mut group) = open.pop() {
                group.retain(|x| !self.succeeded.contains(x));
                if group.is_empty() {
                    continue;
                }
                let wanted = h.some_visit(&set, k, &group, None, false).expect("no clause to express");
                if wanted.is_false() {
                    continue;
                }
                let known = self.succeeded.len();
                h.session.push()?;
                h.session.assert(&wanted)?;
                let mut left = TRIES;
                while left > 0 && self.succeeded.len() == known {
                    left -= 1;
                    if h.session.check(&|_| false, &[])? != Answer::Sat {
                        left = 0;
                        break;
                    }
                    profile::add("summary: candidates", 1);
                    fillers.left = FILLS;
                    match fillers.fill(&set, &mut h, k)? {
                        Ok((start, steps)) => match self.confirm(start, &steps) {
                            Ok(_) => profile::add("summary: replayed", 1),
                            Err(why) => {
                                profile::add("summary: replay failed", 1);
                                profile::note(|| format!("summary: replay failed: {why}"));
                                break;
                            }
                        },
                        Err(block) => {
                            profile::add("summary: not concretised", 1);
                            h.session.assert(&block)?;
                        }
                    }
                }
                h.session.pop()?;
                if self.succeeded.len() > known {
                    open.push(group);
                } else if left > 0 {
                    halve(group, &mut open);
                }
            }
        }
        Ok(())
    }
}

type Script = (WorldValue, Vec<Invocation>);

impl<'m> Fillers<'m> {
    /// The history in the current model of `h` with everything in it, or a condition that excludes
    /// what could not be filled in.
    fn fill(&mut self, set: &Setting<'m>, h: &mut History<'m>, k: usize) -> Result<Result<Script, Term>, Trouble> {
        let start = h.enc.extract(&mut h.session, h.worlds[0])?;
        let mut all = vec![];
        for i in 0..k {
            all.push(read_gaps(&h.enc, &mut h.session, &h.steps[i])?);
        }
        let mut steps = vec![];
        for (i, one) in all.into_iter().enumerate() {
            let Some((mut outer, gaps)) = one else { continue };
            for (at, node, gap) in gaps {
                let Event::Call(call) = &outer.events[at] else { unreachable!("a call") };
                if call.refused {
                    continue;
                }
                match self.concrete(set, call, &gap)? {
                    Some(done) => outer.events[at] = Event::Call(done),
                    None => {
                        let n = &h.steps[i].children[node];
                        return Ok(Err(Term::not(between(&h.enc, n, call, &gap))));
                    }
                }
            }
            steps.push(outer);
        }
        Ok(Ok((start, steps)))
    }

    /// An execution of one call between two worlds, with those below it.
    fn concrete(&mut self, set: &Setting<'m>, call: &Invocation, gap: &Gap) -> Result<Option<Invocation>, Trouble> {
        let Actor::Method(id) = call.actor else { return Ok(Some(call.clone())) };
        let key =
            format!("{:?} {:?} {:?} {:?} {:?} {:?}", id, call.object, call.args, call.result, gap.entry, gap.exit);
        if let Some(done) = self.known.get(&key) {
            return Ok(done.clone());
        }
        if self.left == 0 {
            return Ok(None);
        }
        self.left -= 1;
        profile::add("summary: fills", 1);
        let own =
            Setting { only: Some(id), constraints: vec![], anywhere: Some(vec![]), start: None, steps: 1, ..copy(set) };
        let mut h = match self.of.remove(&id) {
            Some(h) => h,
            None => {
                let mut h = History::new(&own, LEVELS[0])?;
                h.extend(&own)?;
                h
            }
        };
        let mut out = None;
        h.session.push()?;
        let wanted =
            Term::and([between(&h.enc, &h.steps[0], call, gap), Term::or(h.steps[0].alts.iter().map(Alt::runs))]);
        h.session.assert(&wanted)?;
        for _ in 0..TRIES {
            if h.session.check(&|_| false, &[])? != Answer::Sat {
                break;
            }
            match self.fill(&own, &mut h, 1)? {
                Ok((_, mut steps)) => {
                    out = steps.pop();
                    break;
                }
                Err(block) => h.session.assert(&block)?,
            }
        }
        h.session.pop()?;
        self.of.insert(id, h);
        self.known.insert(key, out.clone());
        Ok(out)
    }
}

/// The outer invocation in the current model, and where its summarised calls are: the event, the
/// child, and the worlds around it.
#[allow(clippy::type_complexity)]
fn read_gaps(
    enc: &Bounded,
    s: &mut Session,
    n: &Node,
) -> Result<Option<(Invocation, Vec<(usize, usize, Gap)>)>, Trouble> {
    let Some(outer) = read(enc, s, n)? else { return Ok(None) };
    let calls: Vec<usize> =
        outer.events.iter().enumerate().filter(|(_, e)| matches!(e, Event::Call(_))).map(|(i, _)| i).collect();
    let mut gaps = vec![];
    for (i, c) in n.children.iter().enumerate() {
        if read(enc, s, c)?.is_some() {
            let gap = Gap { entry: enc.extract(s, c.entry)?, exit: enc.extract(s, c.exit)? };
            gaps.push((calls[gaps.len()], i, gap));
        }
    }
    Ok(Some((outer, gaps)))
}

/// This call runs at the node, between these worlds.
fn between(enc: &Bounded, n: &Node, call: &Invocation, gap: &Gap) -> Term {
    let is = |v: &Val, x: &V| match (v, x) {
        (Val::Obj(o), V::Elem(Some(e))) => enc.same(o, &enc.element(*e)),
        (Val::Bool(t), V::Bool(b)) => literal(t.clone(), *b),
        (Val::Set(Set::Table(rows)), V::Set(s)) => {
            Term::and(rows.iter().map(|(e, t)| literal(t.clone(), s.contains(e))).collect::<Vec<_>>())
        }
        _ => Term::tru(),
    };
    let who = n.alts.iter().filter(|a| a.actor == call.actor).map(|a| {
        let mut all = vec![a.on.clone()];
        if let (Some(o), Some(e)) = (&a.agent.object, call.object) {
            all.push(enc.same(o, &enc.element(e)));
        }
        all.extend(a.agent.args.iter().zip(&call.args).map(|(v, x)| is(v, x)));
        if let (Some(v), Some(x)) = (&a.result, &call.result) {
            all.push(is(v, x));
        }
        Term::and(all)
    });
    Term::and([Term::or(who.collect::<Vec<_>>()), gap.entry.literals(enc, n.entry), gap.exit.literals(enc, n.exit)])
}
