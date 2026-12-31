//! Static reach: what an actor does directly, and what its whole synchronous tree may touch.
//!
//! Reach is an over-approximation. It keeps a place unless a rule excludes it for every receiver
//! and argument, and keeps an argument position free unless every way in pins it.

use super::*;
use pudding_util::profile;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PlaceKind {
    Relation(RelId),
    /// Introduction of an object of exactly this type; an abstract type stands for its unknown
    /// descendants.
    New(TypeId),
    Effect(EffectId),
}

/// Something an actor may change, introduce or emit.
#[derive(Clone, Debug)]
pub struct Place {
    pub kind: PlaceKind,
    /// One entry per argument, receiver first. The newcomer for [`PlaceKind::New`].
    pub args: Vec<Pin>,
}

/// What is known about one position, in terms of the actor whose place it is.
#[derive(Clone, Debug)]
pub enum Pin {
    Any,
    /// The object on which the actor runs.
    Receiver,
    /// The actor's result.
    Result,
    /// An expression of the acting method, evaluated when it enters.
    Is(Expr),
}

/// A direct action that is not excluded, with the condition for it.
#[derive(Clone, Debug)]
pub struct Direct {
    pub place: Place,
    pub decision: Decision,
}

/// A direct call that is not excluded.
#[derive(Clone, Debug)]
pub struct CallEdge {
    /// [`Target::Method`] or [`Target::Unknown`].
    pub callee: Target,
    /// Receiver first, if the callee has one.
    pub args: Vec<Pin>,
    pub decision: Decision,
}

type Key = (PlaceKind, Vec<(u8, u32, String)>);
type Places = BTreeMap<Key, Place>;

/// Results per actor.
#[derive(Debug)]
pub(super) struct Table {
    /// Within the actor's frames.
    reach: HashMap<Actor, Vec<Place>>,
    /// Without regard to its own frames.
    tree: HashMap<Actor, Vec<Place>>,
}

/// A restriction that a method puts on everything below it.
enum TreeBound<'m> {
    Block(&'m Policy),
    Effects(&'m Clause<Bound>),
}

/// An actor below callers with certain tree bounds, given as sorted indices.
type Node = (Actor, Vec<usize>);

/// Beyond these sizes nested tree bounds are ignored, which only enlarges the result.
const MAX_CONTEXT: usize = 6;
const MAX_NODES: usize = 1000;

impl Pin {
    fn key(&self, m: &Model) -> (u8, u32, String) {
        match self {
            Pin::Any => (0, 0, String::new()),
            Pin::Receiver => (1, 0, String::new()),
            Pin::Result => (2, 0, String::new()),
            Pin::Is(Expr { kind: ExprKind::Var(v), .. }) => (3, v.0, String::new()),
            Pin::Is(e) => (4, 0, m.expr_text(e)),
        }
    }

    pub fn is_any(&self) -> bool {
        matches!(self, Pin::Any)
    }

    /// Both at once, or one of them if they are not known to agree. `None` if they differ.
    fn meet(&self, other: &Pin) -> Option<Pin> {
        match (self, other) {
            (Pin::Any, p) | (p, Pin::Any) => Some(p.clone()),
            (Pin::Is(a), Pin::Is(b)) => match (&a.kind, &b.kind) {
                (ExprKind::Participant(x), ExprKind::Participant(y)) if x != y => None,
                (ExprKind::Variant(t, x), ExprKind::Variant(u, y)) if (t, x) != (u, y) => None,
                _ => Some(self.clone()),
            },
            _ => Some(self.clone()),
        }
    }

    pub fn text(&self, m: &Model) -> String {
        match self {
            Pin::Any => "*".into(),
            Pin::Receiver => "self".into(),
            Pin::Result => "result".into(),
            Pin::Is(e) => m.expr_text(e),
        }
    }
}

impl Place {
    fn new(kind: PlaceKind, args: Vec<Pin>) -> Place {
        Place { kind, args }
    }

    fn key(&self, m: &Model) -> Key {
        (self.kind, self.args.iter().map(|p| p.key(m)).collect())
    }

    /// Everything in `other` is in this place.
    fn covers(&self, other: &Place, m: &Model) -> bool {
        self.kind == other.kind && self.args.iter().zip(&other.args).all(|(a, b)| a.is_any() || a.key(m) == b.key(m))
    }

    pub fn text(&self, m: &Model) -> String {
        let args = self.args.iter().map(|p| p.text(m)).collect::<Vec<_>>().join(", ");
        match self.kind {
            PlaceKind::Relation(r) => format!("{}({args})", m.relation(r).path),
            PlaceKind::Effect(e) => format!("{}({args})", m.effect(e).path),
            PlaceKind::New(t) if matches!(self.args[..], [Pin::Result]) => format!("new {} as result", m.ty(t).path),
            PlaceKind::New(t) => format!("new {}", m.ty(t).path),
        }
    }
}

fn insert(m: &Model, set: &mut Places, p: Place) -> bool {
    let key = p.key(m);
    if set.contains_key(&key) {
        return false;
    }
    let free = (p.kind, vec![(0, 0, String::new()); p.args.len()]);
    if key != free && set.contains_key(&free) {
        return false;
    }
    set.insert(key, p);
    true
}

/// Drop places inside others.
fn prune(m: &Model, set: &Places) -> Vec<Place> {
    let all: Vec<&Place> = set.values().collect();
    let inside = |i: usize| all.iter().enumerate().any(|(j, q)| i != j && q.covers(all[i], m));
    (0..all.len()).filter(|i| !inside(*i)).map(|i| all[i].clone()).collect()
}

/// The value of target argument `i` in every action that meets the condition.
fn pin(m: &Model, c: &Cond, actor: Actor, i: usize) -> Option<Pin> {
    match c {
        Cond::All(items) => items.iter().find_map(|c| pin(m, c, actor, i)),
        Cond::Any(items) => {
            let mut pins = items.iter().map(|c| pin(m, c, actor, i));
            let first = pins.next()??;
            let same = |p: Option<Pin>| p.is_some_and(|p| p.key(m) == first.key(m));
            pins.all(same).then_some(first)
        }
        Cond::Not(_) => None,
        Cond::Match(x) => x.tests.iter().find_map(|t| {
            let Test::Is(slot, e) = t else { return None };
            let of = |s: Part| match (s, actor) {
                (Part::Actor, _) => Some(Pin::Receiver),
                (Part::ActorArg(n), Actor::Method(id)) => {
                    let v = *m.method(id).params.get(n)?;
                    Some(Pin::Is(Expr {
                        kind: ExprKind::Var(v),
                        ty: m.var(v).ty.clone(),
                        flags: Flags::default(),
                        span: e.span,
                    }))
                }
                _ => None,
            };
            match &e.kind {
                ExprKind::Var(v) => {
                    let other = x.part_of(*v)?;
                    if *slot == Part::Arg(i) {
                        of(other)
                    } else if other == Part::Arg(i) {
                        of(*slot)
                    } else {
                        None
                    }
                }
                ExprKind::Participant(_) | ExprKind::Variant(..) if *slot == Part::Arg(i) => Some(Pin::Is(e.clone())),
                _ => None,
            }
        }),
    }
}

impl<'m> Authority<'m> {
    fn pins(&self, d: &Decision, actor: Actor, count: usize) -> Vec<Pin> {
        let one = |i| match d {
            Decision::When(c) => pin(self.m, c, actor, i).unwrap_or(Pin::Any),
            _ => Pin::Any,
        };
        (0..count).map(one).collect()
    }

    fn direct(&self, actor: Actor, verb: Verb) -> Vec<Direct> {
        let _phase = profile::span("authority: direct actions");
        let of = |t: Target| {
            let decision = self.possible(actor, verb, t);
            if decision.is_never() {
                return None;
            }
            let (kind, count) = match t {
                Target::Relation(r) => (PlaceKind::Relation(r), self.m.relation(r).params.len()),
                Target::New(t) => (PlaceKind::New(t), 1),
                Target::Effect(e) => (PlaceKind::Effect(e), self.m.effect(e).params.len()),
                Target::Method(_) | Target::Unknown(_) => return None,
            };
            Some(Direct { place: Place::new(kind, self.pins(&decision, actor, count)), decision })
        };
        self.targets(verb).into_iter().filter(|t| self.is_known(*t)).filter_map(of).collect()
    }

    fn is_known(&self, t: Target) -> bool {
        let Some(about) = &self.about else { return true };
        match t {
            Target::Relation(r) => about.contains(&PlaceKind::Relation(r)),
            Target::New(t) => about.contains(&PlaceKind::New(t)),
            Target::Effect(e) => about.contains(&PlaceKind::Effect(e)),
            Target::Method(_) | Target::Unknown(_) => true,
        }
    }

    /// Mutable primitives the actor may change itself. Its frames are not applied; see
    /// [`Authority::frame`].
    pub fn changes(&self, a: Actor) -> Vec<Direct> {
        self.direct(a, Verb::Changes)
    }
    /// Types the actor may introduce itself, frames not applied.
    pub fn creates(&self, a: Actor) -> Vec<Direct> {
        self.direct(a, Verb::Creates)
    }
    pub fn emits(&self, a: Actor) -> Vec<Direct> {
        self.direct(a, Verb::Generates)
    }
    /// Methods the actor may enter directly.
    pub fn calls(&self, a: Actor) -> Vec<CallEdge> {
        let of = |callee: Target| {
            let decision = self.possible(a, Verb::Invokes, callee);
            let count = match callee {
                Target::Method(id) => {
                    let x = self.m.method(id);
                    x.params.len() + usize::from(matches!(x.receiver, Receiver::Instance(_)))
                }
                Target::Unknown(o) => usize::from(matches!(self.m.owner(o).kind, OwnerKind::Entity(_))),
                _ => 0,
            };
            (!decision.is_never()).then(|| CallEdge { callee, args: self.pins(&decision, a, count), decision })
        };
        self.targets(Verb::Invokes).into_iter().filter_map(of).collect()
    }

    // ---- Frames ----

    /// The intersection of a method's frames, with abstract relations replaced by what realizes
    /// them. `None` without a frame.
    pub fn frame(&self, id: MethodId) -> Option<Vec<Place>> {
        let x = self.m.method(id);
        let mut out: Option<Vec<Place>> = None;
        for c in x.contract.frames.iter().filter(|c| self.enabled(&c.id)) {
            let next: Vec<Place> = c.body.iter().flat_map(|l| self.location(x, l)).collect();
            out = Some(match out {
                None => next,
                Some(old) => old.iter().flat_map(|a| next.iter().filter_map(|b| meet(a, b))).collect(),
            });
        }
        out.map(|places| {
            let mut set = Places::new();
            for p in places {
                insert(self.m, &mut set, p);
            }
            prune(self.m, &set)
        })
    }

    /// The places that one entry of a frame names.
    pub(super) fn location(&self, x: &Method, l: &Location) -> Vec<Place> {
        let m = self.m;
        let family = |t: TypeId, pin: Pin| {
            let all = self.targets(Verb::Creates).into_iter();
            let fits = all.filter_map(move |n| match n {
                Target::New(n) if m.is_subtype(n, t) => Some(PlaceKind::New(n)),
                _ => None,
            });
            fits.map(|k| Place::new(k, vec![pin.clone()])).collect()
        };
        match l {
            Location::New(t) => family(*t, Pin::Any),
            Location::NewResult => match x.result.map(|r| &m.var(r).ty) {
                Some(Ty::Named(t)) => family(*t, Pin::Result),
                _ => vec![],
            },
            Location::Relation { relation, args } => {
                let own = match x.receiver {
                    Receiver::Instance(v) => Some(v),
                    _ => None,
                };
                let pin = |a: &Arg| match a {
                    Arg::Any => Pin::Any,
                    Arg::Is(Expr { kind: ExprKind::Var(v), .. }) if Some(*v) == own => Pin::Receiver,
                    Arg::Is(e) => Pin::Is(e.clone()),
                };
                let pins: Vec<Pin> = args.iter().map(pin).collect();
                self.stored(*relation, args.first())
                    .into_iter()
                    .map(|r| Place::new(PlaceKind::Relation(r), pins.clone()))
                    .collect()
            }
        }
    }

    /// The relations with tuples of their own that a relation may denote, given its first argument.
    pub(super) fn stored(&self, r: RelId, first: Option<&Arg>) -> Vec<RelId> {
        let relation = self.m.relation(r);
        let family = match (&relation.definition, first, self.m.owner(relation.owner).kind) {
            (Definition::Abstract, Some(Arg::Is(Expr { ty: Ty::Named(t), .. })), _) => *t,
            (Definition::Abstract, _, OwnerKind::Entity(t)) => t,
            _ => return vec![r],
        };
        let mut out: Vec<RelId> = vec![];
        for t in self.m.types.iter().filter(|t| self.m.is_subtype(t.id, family)) {
            let e = self.m.entity(t.id).expect("a family of entities");
            if !e.is_abstract || self.has_unknown_descendants(t.id) {
                out.push(self.m.realization(r, t.id));
            }
        }
        out.retain(|r| self.is_changeable(*r));
        out.sort();
        out.dedup();
        out
    }

    // ---- Trees ----

    fn table(&self) -> &Table {
        self.tables.reach.get_or_init(|| self.solve())
    }

    /// Changes and introductions that the whole synchronous tree of the actor may make: its
    /// frames if it has any, otherwise its own and those of everything it may call. Places are
    /// pinned in terms of the actor.
    pub fn reach(&self, a: Actor) -> Vec<Place> {
        let all = self.table().reach.get(&a).into_iter().flatten();
        all.filter(|p| !matches!(p.kind, PlaceKind::Effect(_))).cloned().collect()
    }

    /// [`Authority::reach`] without regard to the actor's own frames: what the policies, the
    /// inventories and its other bounds leave possible.
    pub fn tree(&self, a: Actor) -> Vec<Place> {
        let all = self.table().tree.get(&a).into_iter().flatten();
        all.filter(|p| !matches!(p.kind, PlaceKind::Effect(_))).cloned().collect()
    }

    /// Effects that may be attempted anywhere in the synchronous tree of the actor.
    pub fn effects(&self, a: Actor) -> Vec<Place> {
        let all = self.table().tree.get(&a).into_iter().flatten();
        all.filter(|p| matches!(p.kind, PlaceKind::Effect(_))).cloned().collect()
    }

    /// A tree bound rules this action out whatever its receiver and arguments are.
    fn excludes(&self, b: &TreeBound, a: &Action) -> bool {
        match b {
            TreeBound::Block(p) => {
                p.verb == a.verb
                    && self
                        .applies(&p.subject, &p.target, a, Frame { source: &p.id, policy: true, ..Frame::default() })
                        .is_always()
            }
            TreeBound::Effects(c) => self.in_bound(c, a, &[]).is_never(),
        }
    }

    fn solve(&self) -> Table {
        let _phase = profile::span("authority: reachability");
        profile::made("reachability tables", (self.options.open_inventories, &self.options.without), 1);
        struct Own {
            /// Direct places, with the action behind each.
            places: Vec<(Place, Action)>,
            calls: Vec<CallEdge>,
            frame: Option<Vec<(Place, Action)>>,
            bounds: Vec<usize>,
        }
        let m = self.m;
        let mut bounds: Vec<TreeBound> = vec![];
        let mut own: HashMap<Actor, Own> = HashMap::new();
        let actors = self.actors();
        for a in &actors {
            let with_action = |p: Place| {
                let (verb, target) = match p.kind {
                    PlaceKind::Relation(r) => (Verb::Changes, Target::Relation(r)),
                    PlaceKind::New(t) => (Verb::Creates, Target::New(t)),
                    PlaceKind::Effect(e) => (Verb::Generates, Target::Effect(e)),
                };
                (p, Action::new(*a, verb, target))
            };
            let direct = [Verb::Changes, Verb::Creates, Verb::Generates].into_iter().flat_map(|v| self.direct(*a, v));
            let mut o = Own {
                places: direct.map(|d| with_action(d.place)).collect(),
                calls: self.calls(*a),
                frame: None,
                bounds: vec![],
            };
            if let Actor::Method(id) = a {
                let known = |p: &Place| self.about.as_ref().is_none_or(|a| a.contains(&p.kind));
                o.frame = self.frame(*id).map(|f| f.into_iter().filter(known).map(with_action).collect());
                let clauses = m.method(*id).contract.bounds.iter().filter(|c| self.enabled(&c.id));
                let effects = clauses.filter(|c| {
                    matches!(
                        c.body,
                        Bound::Only { verb: ContractVerb::Generates, .. }
                            | Bound::Never { verb: ContractVerb::Generates, .. }
                    )
                });
                let all = self.tree_blocks(*id).map(TreeBound::Block).chain(effects.map(TreeBound::Effects));
                for b in all {
                    o.bounds.push(bounds.len());
                    bounds.push(b);
                }
            }
            own.insert(*a, o);
        }

        // Discover every actor below every relevant set of bounds.
        let allowed = |ctx: &[usize], a: &Action| {
            let all = self.readings(a.actor, a.verb, a.target);
            all.iter().any(|a| !ctx.iter().any(|i| self.excludes(&bounds[*i], a)))
        };
        let mut index: HashMap<Node, usize> = HashMap::new();
        let mut nodes: Vec<Node> = vec![];
        let mut edges: Vec<Vec<(usize, &CallEdge)>> = vec![];
        for a in &actors {
            index.insert((*a, vec![]), nodes.len());
            nodes.push((*a, vec![]));
        }
        let mut at = 0;
        while at < nodes.len() {
            let (a, ctx) = nodes[at].clone();
            let o = &own[&a];
            let mut below: Vec<usize> =
                ctx.iter().chain(&o.bounds).copied().collect::<BTreeSet<_>>().into_iter().collect();
            if below.len() > MAX_CONTEXT || nodes.len() > MAX_NODES {
                below = ctx.clone();
            }
            let mut out = vec![];
            for e in o.calls.iter().filter(|e| allowed(&ctx, &Action::new(a, Verb::Invokes, e.callee))) {
                let callee = match e.callee {
                    Target::Method(id) => Actor::Method(id),
                    Target::Unknown(o) => Actor::Unknown(o),
                    _ => unreachable!("calls enter actions"),
                };
                let next = *index.entry((callee, below.clone())).or_insert_with(|| {
                    nodes.push((callee, below.clone()));
                    nodes.len() - 1
                });
                out.push((next, e));
            }
            edges.push(out);
            at += 1;
        }

        // Least fixpoint over the call graph.
        let start = |(a, ctx): &Node, places: &[(Place, Action)]| {
            let mut set = Places::new();
            for (p, action) in places {
                if allowed(ctx, action) {
                    for p in self.clip(*a, p.clone()) {
                        insert(m, &mut set, p);
                    }
                }
            }
            set
        };
        let framed: Vec<Option<Places>> = nodes.iter().map(|n| Some(start(n, own[&n.0].frame.as_ref()?))).collect();
        let mut trees: Vec<Places> = nodes.iter().map(|n| start(n, &own[&n.0].places)).collect();
        // What a node shows its callers, with a copy in which nothing is pinned to the callee.
        let shown = |i: usize, tree: &Places| -> (Rc<Vec<Place>>, Rc<Vec<Place>>) {
            let effect = |p: &&Place| matches!(p.kind, PlaceKind::Effect(_));
            let all: Vec<Place> = match &framed[i] {
                None => tree.values().cloned().collect(),
                // A frame grants nothing: what nobody in the tree could do is not shown, or a
                // method on a cycle of calls would get it back from itself.
                Some(f) => {
                    let done = f.values().filter(|p| tree.values().any(|q| q.kind == p.kind));
                    done.chain(tree.values().filter(effect)).cloned().collect()
                }
            };
            let mut free = Places::new();
            for p in &all {
                insert(m, &mut free, Place::new(p.kind, vec![Pin::Any; p.args.len()]));
            }
            (Rc::new(all), Rc::new(free.into_values().collect()))
        };
        let mut views: Vec<_> = trees.iter().enumerate().map(|(i, t)| shown(i, t)).collect();
        // Many callees show the same when nothing is pinned. Each of these is taken in once.
        // Places only ever get more, so what a node took in once it has.
        let mut numbers: HashMap<Vec<(PlaceKind, usize)>, usize> = HashMap::new();
        let mut number = |free: &[Place]| {
            let mut key: Vec<(PlaceKind, usize)> = free.iter().map(|p| (p.kind, p.args.len())).collect();
            key.sort();
            let next = numbers.len();
            *numbers.entry(key).or_insert(next)
        };
        let mut content: Vec<usize> = views.iter().map(|(_, free)| number(free)).collect();
        let mut taken: Vec<HashSet<usize>> = vec![HashSet::new(); nodes.len()];
        loop {
            let mut changed = false;
            profile::add("reachability: nodes per iteration", nodes.len());
            for i in 0..nodes.len() {
                let mut grown = false;
                for (callee, edge) in &edges[i] {
                    let pinned = edge.args.iter().any(|p| !p.is_any());
                    if !pinned && !taken[i].insert(content[*callee]) {
                        continue;
                    }
                    let (all, free) = views[*callee].clone();
                    let source = if pinned { &all } else { &free };
                    for p in source.iter() {
                        let p = if pinned { self.through(edge, p) } else { p.clone() };
                        for p in self.clip(nodes[i].0, p) {
                            grown |= insert(m, &mut trees[i], p);
                        }
                    }
                }
                if grown {
                    views[i] = shown(i, &trees[i]);
                    content[i] = number(&views[i].1);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut table = Table { reach: HashMap::new(), tree: HashMap::new() };
        for (i, a) in actors.iter().enumerate() {
            let tree = prune(m, &trees[i]);
            let reach = framed[i].as_ref().map_or_else(|| tree.clone(), |f| prune(m, f));
            table.reach.insert(*a, reach);
            table.tree.insert(*a, tree);
        }
        table
    }

    /// A callee's place in terms of the caller.
    fn through(&self, edge: &CallEdge, p: &Place) -> Place {
        let (receiver, params) = match edge.callee {
            Target::Method(id) => {
                let x = self.m.method(id);
                (matches!(x.receiver, Receiver::Instance(_)), x.params.as_slice())
            }
            _ => (true, &[][..]),
        };
        let pin = |p: &Pin| match p {
            Pin::Receiver if receiver => edge.args.first().cloned().unwrap_or(Pin::Any),
            Pin::Is(Expr { kind: ExprKind::Var(v), .. }) => {
                let at = params.iter().position(|q| q == v).map(|i| i + usize::from(receiver));
                at.and_then(|i| edge.args.get(i).cloned()).unwrap_or(Pin::Any)
            }
            Pin::Is(e) if matches!(e.kind, ExprKind::Participant(_) | ExprKind::Variant(..)) => p.clone(),
            _ => Pin::Any,
        };
        Place::new(p.kind, p.args.iter().map(pin).collect())
    }

    /// Restrict an effect to the actor's own `generates only … [among …]`, which binds its tree.
    fn clip(&self, a: Actor, p: Place) -> Vec<Place> {
        let (Actor::Method(id), PlaceKind::Effect(effect)) = (a, p.kind) else { return vec![p] };
        let action = Action::new(a, Verb::Generates, Target::Effect(effect));
        let x = self.m.method(id);
        let mut out = vec![p];
        for c in x.contract.bounds.iter().filter(|c| self.enabled(&c.id)) {
            let given = own_values(x);
            if self.in_bound(c, &action, &given).is_never() {
                return vec![];
            }
            let Bound::Only { verb: ContractVerb::Generates, allowed, among } = &c.body else { continue };
            // With a scope, what lies outside it stays free.
            if !among.is_empty() {
                continue;
            }
            let entries: Vec<Place> = allowed
                .iter()
                .filter_map(|q| {
                    let frame = Frame { source: &c.id, given: given.clone(), at_entry: true, ..Frame::default() };
                    let d = self.selects(q, &action, frame);
                    (!d.is_never()).then(|| {
                        Place::new(PlaceKind::Effect(effect), self.pins(&d, a, self.m.effect(effect).params.len()))
                    })
                })
                .collect();
            out = out.iter().flat_map(|p| entries.iter().filter_map(|e| meet(e, p))).collect();
        }
        out
    }
}

fn meet(a: &Place, b: &Place) -> Option<Place> {
    if a.kind != b.kind {
        return None;
    }
    let args: Option<Vec<Pin>> = a.args.iter().zip(&b.args).map(|(a, b)| a.meet(b)).collect();
    Some(Place::new(a.kind, args?))
}
