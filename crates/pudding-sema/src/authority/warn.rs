//! What an author should know about a rule in the selected design (D61).
//! Nothing here admits or forbids anything.

use super::*;

/// A private boundary that a grant reaches and does not open.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Closed {
    pub gate: String,
    /// Who could open it.
    pub controller: String,
    /// What lies behind it, of what the grant covers.
    pub behind: Vec<String>,
}

/// An actor that may itself change what the condition of a rule about it depends on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConditionWrite {
    pub actor: String,
    /// From what the condition mentions to the fact that is changed.
    pub path: Vec<String>,
    /// What the rule says about the actor.
    pub action: String,
}

/// An actor and a target that an `except` does not keep apart, with the condition under which a block does.
pub(crate) type Kept = (String, String, Option<String>);

/// Declared targets that a rule selects.
#[derive(Clone, Debug, Default)]
pub(crate) struct Selected {
    pub methods: Vec<MethodId>,
}

/// A fact on which a condition depends, with its arguments as far as they are known.
struct Dependency {
    path: Vec<RelId>,
    args: Vec<Expr>,
}

/// The actor and the receiver are one object.
fn tied(tests: &[Test]) -> bool {
    let is = |part: Part| {
        tests.iter().find_map(|t| match t {
            Test::Is(p, Expr { kind: ExprKind::Var(v), .. }) if *p == part => Some(*v),
            _ => None,
        })
    };
    is(Part::Actor).is_some_and(|v| is(Part::Arg(0)) == Some(v))
}

fn sorted(mut all: Vec<String>) -> Vec<String> {
    all.sort();
    all.dedup();
    all
}

impl<'m> Authority<'m> {
    /// The tests by which a rule selects each of its targets, with the receivers that they leave.
    fn covered(&self, p: &Policy) -> Vec<(Target, Vec<Test>, Vec<Option<TypeId>>)> {
        let of = |t: Target| {
            let tests = self.covers_target(p, t)?;
            let mut on = self.selected_receivers(&tests, t);
            if let Target::Unknown(_) = t {
                on.retain(|k| k.is_some());
                on.extend(self.covers_static(p, t).then_some(None));
            }
            Some((t, tests, on))
        };
        self.targets(p.verb).into_iter().filter_map(of).collect()
    }

    pub(crate) fn covers_something(&self, p: &Policy) -> bool {
        !self.covered(p).is_empty()
    }

    /// Something that a rule covers and that the gate named by its `at` is not on the way to.
    pub(crate) fn off_path(&self, p: &Policy) -> Option<(Item, String)> {
        let (item, by) = match p.gate? {
            Gate::At(item) => (item, None),
            Gate::Declared(slot, by) => (Item::Slot(slot), Some(by)),
            Gate::Path(_) => return None,
        };
        for (target, _, on) in self.covered(p) {
            let path = self.path_to(target);
            for k in on {
                // Nobody has declared that static method, and no gate is claimed for it.
                if k.is_none()
                    && matches!(target, Target::Unknown(o) if matches!(self.m.owner(o).kind, OwnerKind::Entity(_)))
                {
                    continue;
                }
                let there = path.iter().any(|c| {
                    c.item == item
                        && by.is_none_or(|by| c.owner == by)
                        && c.kinds.as_ref().is_none_or(|kinds| k.is_some_and(|k| kinds.contains(&k)))
                });
                if !there {
                    return Some((item, self.used_on(target, k)));
                }
            }
        }
        None
    }

    /// Private boundaries between what a grant names and what it covers that its issuer cannot open.
    /// `named` are the boundaries of what it names itself.
    pub(crate) fn closed(&self, p: &Policy, named: &[(Item, OwnerId)]) -> Vec<Closed> {
        let mut out: Vec<Closed> = vec![];
        if p.kind != PolicyKind::Permits || p.dormant || !matches!(p.gate, Some(Gate::Path(_))) {
            return out;
        }
        for (target, tests, on) in self.covered(p) {
            for c in self.ways_to(target, &tests) {
                if c.access != Access::Private || named.contains(&(c.item, c.owner)) || self.opens(p, &c) {
                    continue;
                }
                let gate = self.gate_path(target, c.item);
                let controller = match c.item {
                    Item::Owner(_) | Item::Effect(_) => gate.clone(),
                    _ => self.m.owner(c.owner).path.clone(),
                };
                let met = on.iter().filter(|k| c.kinds.as_ref().is_none_or(|all| k.is_some_and(|k| all.contains(&k))));
                let whole = on.len() == self.receivers(target).len() && c.kinds.is_none();
                let behind: Vec<String> = match whole {
                    true => vec![self.target_path(target)],
                    false => met.map(|k| self.used_on(target, *k)).collect(),
                };
                match out.iter_mut().find(|x| x.gate == gate) {
                    Some(x) => x.behind.extend(behind),
                    None => out.push(Closed { gate, controller, behind }),
                }
            }
        }
        out.iter_mut().for_each(|c| c.behind = sorted(std::mem::take(&mut c.behind)));
        out.sort_by(|a, b| a.gate.cmp(&b.gate));
        out
    }

    /// A grant that applies to something and by its form opens no gate, whoever
    /// uses it.
    pub(crate) fn is_ineffective(&self, p: &'m Policy) -> bool {
        let Subject::Selector(subject) = &p.subject else { return false };
        if p.kind != PolicyKind::Permits || p.dormant || self.contribution(p) != Contribution::default() {
            return false;
        }
        if p.gate.is_none_or(|g| !matches!(g, Gate::At(_) | Gate::Declared(..))) && self.has_unlisted_targets(p) {
            return false;
        }
        let f = Frame::of(p);
        let targets = self.targets(p.verb);
        self.actors().into_iter().any(|actor| {
            targets.iter().any(|t| {
                let a = Action::new(actor, p.verb, *t);
                self.pair_tests(subject, &p.target, &a, &f).is_some()
            })
        })
    }

    /// Whether a grant is also about members that are not listed: of heirs to come, or methods. These may
    /// have a gate that it opens, so nothing shows that it is without effect.
    fn has_unlisted_targets(&self, p: &Policy) -> bool {
        let family = match &p.target.pattern.kind {
            PatternKind::Any => return true,
            PatternKind::Owner(o) | PatternKind::Members(o) => match self.m.owner(*o).kind {
                OwnerKind::Entity(t) => Some(t),
                _ => None,
            },
            PatternKind::Receiver(v) => match self.m.var(*v).ty {
                Ty::Named(t) => Some(t),
                _ => None,
            },
            PatternKind::ReceiverMembers(e) => match e.ty {
                Ty::Named(t) => Some(t),
                _ => None,
            },
            _ => None,
        };
        family.is_some_and(|t| self.has_unknown_descendants(t))
            || self.covered(p).iter().any(|(t, ..)| matches!(t, Target::Unknown(_)))
    }

    /// Pairs that an `except` of a grant takes out of it although the actor is admitted by being declared
    /// there and nothing keeps it out for good. Then, as text, those for which that depends on a condition.
    pub(crate) fn empty_exceptions(&self, p: &'m Policy) -> (Vec<Kept>, Vec<String>) {
        let (mut sure, mut unsure) = (vec![], vec![]);
        let Subject::Selector(subject) = &p.subject else { return (sure, unsure) };
        let none = subject.except.is_empty() && p.target.except.is_empty();
        if p.kind != PolicyKind::Permits || p.dormant || none {
            return (sure, unsure);
        }
        let f = Frame::of(p);
        for target in self.targets(p.verb) {
            for actor in self.actors() {
                let a = Action::new(actor, p.verb, target);
                if self.home(actor).is_none() {
                    continue;
                }
                let (who, what) =
                    (|x: &Pattern| self.actor_tests(x, &a, &f), |x: &Pattern| self.target_tests(x, &a, &f));
                let (Some(mut tests), Some(more)) = (who(&subject.pattern), what(&p.target.pattern)) else { continue };
                tests.extend(more);
                let taken = subject.except.iter().filter_map(who).chain(p.target.except.iter().filter_map(what));
                let possible = |more: Vec<Test>| {
                    let all: Vec<Test> = tests.iter().cloned().chain(more).collect();
                    let acts = |k: Option<TypeId>| self.holds_on(&all, Part::Actor, k) != Some(false);
                    let there =
                        self.runs_on(actor).into_iter().any(acts) && !self.selected_receivers(&all, target).is_empty();
                    there.then_some(all)
                };
                let Some(all) = taken.into_iter().find_map(possible) else { continue };
                // On some object at least no gate is in the way.
                let mut on = self.selected_receivers(&all, target);
                if tied(&all) {
                    on.retain(|k| self.runs_on(actor).contains(k));
                }
                let crossings = self.crossings(&a);
                let stopped = |k: &Option<TypeId>| {
                    let applies = |c: &Crossing| c.kinds.as_ref().is_none_or(|x| k.is_some_and(|k| x.contains(&k)));
                    crossings.iter().any(applies)
                };
                if on.iter().all(stopped) {
                    continue;
                }
                let blocked = any(&self.admission(actor, p.verb, target).blocks);
                // Only a block that holds for all that is left takes the warning away.
                let kept = |k: &Option<TypeId>| match &blocked {
                    Decision::Never => true,
                    Decision::Always => false,
                    Decision::When(c) => !self.is_covered(c, p, &all, actor, *k),
                };
                on.retain(|k| !stopped(k));
                let open = on.clone();
                on.retain(kept);
                // What is open to everybody is no matter of being declared inside. A gate counts where the
                // actor gets through, not on some other object.
                let path = self.ways_to(target, &all);
                let gated = |k: &Option<TypeId>| {
                    let applies = |c: &Crossing| c.kinds.as_ref().is_none_or(|x| k.is_some_and(|k| x.contains(&k)));
                    path.iter().any(|c| c.access != Access::Open && applies(c))
                };
                let local =
                    |on: &[Option<TypeId>]| !on.is_empty() && (on.iter().any(gated) || self.is_inside(actor, target));
                let (who, what) = (self.actor_path(actor), self.target_path(target));
                let text = matches!(blocked, Decision::When(_)).then(|| blocked.text(self.m));
                if let Some(text) = text.as_ref().filter(|_| local(&open)) {
                    unsure.push(format!("{who} {} {what} unless {text}", p.verb.keyword()));
                }
                if local(&on) {
                    sure.push((who, what, text));
                }
            }
        }
        sure.sort();
        (sure, sorted(unsure))
    }

    /// The condition holds whenever the rule applies and the tests hold, for a receiver of this kind.
    fn is_covered(&self, c: &Cond, p: &Policy, tests: &[Test], actor: Actor, of: Option<TypeId>) -> bool {
        let same = tied(tests);
        let is = |part: &Part, v: &VarId| {
            let there =
                |t: &Test| matches!(t, Test::Is(x, e) if x == part && matches!(e.kind, ExprKind::Var(w) if w == *v));
            tests.iter().any(there)
        };
        // Clauses of one state share its variables and its condition.
        let given = |m: &Match, t: &Test| match t {
            Test::Is(part, Expr { kind: ExprKind::Var(v), .. }) => {
                let other = |b: &(VarId, Part)| {
                    b.0 == *v && matches!((b.1, part), (Part::Actor, Part::Arg(0)) | (Part::Arg(0), Part::Actor))
                };
                is(part, v) && m.bindings.iter().all(|b| b.0 != *v || is(&b.1, v))
                    || same && m.bindings.iter().any(other)
            }
            Test::Holds(e) => {
                let bound = m.free.is_empty() && m.bindings.iter().all(|(v, part)| is(part, v));
                bound && p.condition.as_ref().is_some_and(|c| format!("{c:?}") == format!("{e:?}"))
            }
            _ => false,
        };
        let on = self.runs_on(actor).into_iter().filter(|k| self.holds_on(tests, Part::Actor, *k) != Some(false));
        on.filter(|k| !same || *k == of).all(|k| {
            let holds = |c: &Cond| match c {
                Cond::Match(m) => {
                    m.tests.iter().all(|t| given(m, t) || self.met(std::slice::from_ref(t), k, Some(of)) == Some(true))
                }
                c => self.truth(c, k, Some(of)) == Some(true),
            };
            match c {
                Cond::Any(items) => items.iter().any(holds),
                c => holds(c),
            }
        })
    }

    fn is_inside(&self, actor: Actor, target: Target) -> bool {
        let scope = match target {
            Target::New(t) => self.scope_of(t).and_then(|o| self.m.owner(o).parent),
            Target::Effect(e) => Some(self.m.effect(e).owner),
            _ => self.declared_in(target),
        };
        let scope = scope.filter(|o| self.m.owner(*o).kind != OwnerKind::File);
        self.home(actor).zip(scope).is_some_and(|(h, s)| self.m.is_within(h, s))
    }

    /// Direct changes, by an actor that a conditional rule is about, to what its condition depends on.
    /// Only what is surely about something else, or never admitted, is left out.
    pub(crate) fn condition_writes(&self, p: &'m Policy) -> Vec<ConditionWrite> {
        let (Some(condition), Subject::Selector(subject)) = (&p.condition, &p.subject) else { return vec![] };
        let (f, needs) = (Frame::of(p), self.primitives(condition));
        let mut out = vec![];
        for actor in self.actors() {
            let pair = |target: &Target| {
                let a = Action::new(actor, p.verb, *target);
                Some((*target, self.pair_tests(subject, &p.target, &a, &f)?))
            };
            let governed: Vec<_> = self.targets(p.verb).iter().filter_map(pair).collect();
            for d in &needs {
                let written = *d.path.last().expect("never empty");
                let framed =
                    |id| self.frame(id).is_some_and(|f| !f.iter().any(|x| x.kind == PlaceKind::Relation(written)));
                if matches!(actor, Actor::Method(id) if framed(id)) {
                    continue;
                }
                let writes = self.possible(actor, Verb::Changes, Target::Relation(written));
                // The object on which the actor runs may be the one that the condition is about.
                let hits = governed.iter().find(|(_, tests)| {
                    let acting = tests.iter().find_map(|t| match t {
                        Test::Is(Part::Actor, e @ Expr { kind: ExprKind::Var(v), .. }) if p.binders.contains(v) => {
                            Some(e.clone())
                        }
                        _ => None,
                    });
                    let site = Site { actor: acting, actor_args: vec![], args: d.args.clone() };
                    // Then it has one kind, too.
                    let same = matches!((&site.actor, d.args.first()), (Some(Expr { kind: ExprKind::Var(a), .. }), Some(Expr { kind: ExprKind::Var(b), .. })) if a == b);
                    let possible = |c: &Cond| self.runs_on(actor).into_iter().any(|k| self.truth(c, k, Some(k)) != Some(false));
                    let never = matches!(&writes, Decision::When(c) if same && !possible(c));
                    !never && !writes.at(self.m, &site).is_never()
                });
                if let Some((target, _)) = hits {
                    out.push(ConditionWrite {
                        actor: self.actor_path(actor),
                        path: d.path.iter().map(|r| self.m.relation(*r).path.clone()).collect(),
                        action: format!("{} {}", p.verb.keyword(), self.target_path(*target)),
                    });
                }
            }
        }
        out.sort_by(|a, b| (&a.path, &a.actor).cmp(&(&b.path, &b.actor)));
        out
    }

    /// Independent facts that may change and that an expression depends on, directly and through definitions.
    fn primitives(&self, e: &Expr) -> Vec<Dependency> {
        let mut open = vec![(vec![], e.clone())];
        let mut seen: HashSet<(RelId, String)> = HashSet::new();
        let mut out = vec![];
        while let Some((path, e)) = open.pop() {
            for s in self.read_sites(&e) {
                for r in self.denoted(s.relation, s.args.first().map(|a| &a.ty)) {
                    let text = s.args.iter().map(|a| format!("{:?};", a.kind)).collect();
                    if path.contains(&r) || !seen.insert((r, text)) {
                        continue;
                    }
                    let path = [&path[..], &[r]].concat();
                    if let Definition::Derived(cases) = &self.m.relation(r).definition {
                        for c in cases {
                            let values = c.params.iter().copied().zip(s.args.iter().cloned()).collect();
                            open.push((path.clone(), c.body.with(&values)));
                        }
                    } else if self.is_changeable(r) && !self.is_announced(r) {
                        out.push(Dependency { path, args: s.args.clone() });
                    }
                }
            }
        }
        out
    }

    /// Declared actors and targets of a rule.
    pub(crate) fn selected(&self, p: &'m Policy) -> (Vec<MethodId>, Selected) {
        let mut out = Selected::default();
        let covered = self.covered(p);
        for (t, ..) in &covered {
            match t {
                Target::Method(id) => out.methods.push(*id),
                _ => {}
            }
        }
        let (Subject::Selector(subject), Some((target, ..))) = (&p.subject, covered.first()) else {
            return (vec![], out);
        };
        let f = Frame::of(p);
        let named = |x: &Actor| {
            let Actor::Method(id) = *x else { return None };
            let a = Action::new(*x, p.verb, *target);
            self.selector_tests(subject, |x| self.actor_tests(x, &a, &f)).map(|_| id)
        };
        (self.actors().iter().filter_map(named).collect(), out)
    }

    /// What the rule comes to. See [`Review`].
    pub(crate) fn review(&self, p: &'m Policy) -> Review {
        let mut out = Review::default();
        if p.dormant {
            return out;
        }
        let covered = self.covered(p);
        for (target, _, on) in &covered {
            let path = self.target_path(*target);
            match on.len() == self.receivers(*target).len() {
                true => out.covers.push(path),
                false => out.covers.extend(on.iter().map(|k| match k {
                    Some(k) => format!("{path} on {}", self.m.ty(*k).path),
                    None => format!("{path} without a receiver"),
                })),
            }
        }
        let Subject::Selector(subject) = &p.subject else { return out };
        let f = Frame::of(p);
        let actors = self.actors();
        let pairs = |target: Target| {
            let f = &f;
            let of = move |actor: &Actor| {
                let a = Action::new(*actor, p.verb, target);
                Some((*actor, self.pair_tests(subject, &p.target, &a, f)?))
            };
            actors.iter().filter_map(of).collect::<Vec<_>>()
        };
        let is = |tests: &[Test], part: Part| {
            tests.iter().find_map(|t| match t {
                Test::Is(p, Expr { kind: ExprKind::Var(v), .. }) if *p == part => Some(*v),
                _ => None,
            })
        };
        for (target, tests, _) in &covered {
            let all = pairs(*target);
            // `self` twice.
            let Some(v) = is(tests, Part::Arg(0)).filter(|v| p.binders.contains(v)) else { continue };
            let names = matches!(&subject.pattern.kind, PatternKind::Receiver(x) if *x == v);
            for (actor, tests) in all.iter().filter(|_| names) {
                let list = if is(tests, Part::Actor) == Some(v) { &mut out.tied } else { &mut out.untied };
                list.push(self.actor_path(*actor));
                if let Actor::Unknown(o) = actor {
                    out.untied.push(format!("unknown static actions of {}", self.m.owner(*o).path));
                }
            }
        }
        let Review { covers, tied, untied, .. } = out;
        Review {
            covers: sorted(covers),
            tied: sorted(tied),
            untied: sorted(untied),
            unsure: self.empty_exceptions(p).1,
        }
    }
}
