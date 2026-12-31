//! Runs a concrete history without a solver and checks every action against the rules.
//!
//! A solver model proposes the actions. This module applies them one at a time to the start,
//! asking the authority engine, the frames of every running invocation and the contracts, all by
//! evaluation on concrete worlds. Only a [`Confirmed`] history can become a counterexample. What
//! cannot be evaluated counts against the history.

use crate::acts::bindings_in;
use crate::encode::{Blocked, Elem, Res};
use crate::engine::blocked_text;
use crate::layout::{Class, Layout};
use crate::translate::entity_type;
use crate::world::{Before, Scene, WorldValue, V};
use pudding_sema::authority::{Actor, Authority, Cond, Decision, Match, Part, Pin, Place, PlaceKind, Target, Test};
use pudding_sema::core::*;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Something that happens during an invocation.
#[derive(Clone, Debug, PartialEq)]
pub enum Event {
    Write {
        relation: RelId,
        args: Vec<Elem>,
        value: bool,
    },
    /// Rows of the newcomer that hold from the beginning.
    Introduce {
        elem: Elem,
        rows: Vec<(RelId, Vec<Elem>)>,
    },
    /// An attempt; a delivery if every invocation around it succeeds.
    Emit {
        effect: EffectId,
        args: Vec<Elem>,
    },
    Call(Invocation),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Invocation {
    pub actor: Actor,
    pub object: Option<Elem>,
    pub args: Vec<V>,
    pub result: Option<V>,
    pub refused: bool,
    /// Writes between two other events may be in any order; replay looks for a legal one.
    pub events: Vec<Event>,
}

impl Invocation {
    /// An operation of the outside caller that is nothing but one invocation is that invocation.
    pub fn simplified(mut self) -> Invocation {
        if self.actor == Actor::External && matches!(self.events[..], [Event::Call(_)]) {
            let Some(Event::Call(only)) = self.events.pop() else { unreachable!("just looked") };
            return only;
        }
        self
    }
}

/// One successful invocation of a known method, at any depth.
#[derive(Clone, Debug)]
pub struct Visit {
    pub method: MethodId,
    /// Index of the step.
    pub step: usize,
    pub object: Option<Elem>,
    pub args: Vec<V>,
    pub result: Option<V>,
    /// What its required calls answered.
    pub answers: HashMap<VarId, V>,
    pub entry: WorldValue,
    pub exit: WorldValue,
    /// What it had delivered when it returned, itself or through others. A refusal of whoever called
    /// it comes later.
    pub delivered: Vec<Sent>,
}

/// One attempt of an effect.
#[derive(Clone, Debug)]
pub struct Sent {
    /// Index of the step.
    pub step: usize,
    pub effect: EffectId,
    pub args: Vec<Elem>,
    pub delivered: bool,
    pub world: WorldValue,
    /// Receivers of the invocations around it.
    pub beneath: Vec<Elem>,
}

/// What was delivered since the `first` attempt beneath an invocation, with the receivers from there on.
/// `above` of them belong to those who called it.
fn delivered(sent: &[Sent], first: usize, above: usize) -> Vec<Sent> {
    let mine = sent[first..].iter().filter(|s| s.delivered);
    mine.map(|s| Sent { beneath: s.beneath[above..].to_vec(), ..s.clone() }).collect()
}

/// One invocation at any depth, refused or not.
#[derive(Clone, Debug)]
pub struct Ran {
    pub step: usize,
    /// The outside caller made it, alone in its step or among others.
    pub outer: bool,
    /// It is the step rather than a part of it.
    pub whole: bool,
    pub actor: Actor,
    pub object: Option<Elem>,
    pub args: Vec<V>,
    pub result: Option<V>,
    pub refused: bool,
    pub entry: WorldValue,
    pub exit: WorldValue,
    /// What it had delivered when it returned.
    pub delivered: Vec<Sent>,
    /// Direct calls, as indices.
    pub calls: Vec<usize>,
}

/// What happened in a history, besides its committed worlds.
#[derive(Clone, Debug, Default)]
pub struct Tape {
    pub sent: Vec<Sent>,
    pub ran: Vec<Ran>,
}

/// A step for people.
#[derive(Clone, Debug, PartialEq)]
pub struct StepText {
    pub title: String,
    pub events: Vec<String>,
}

/// A history that follows all rules.
#[derive(Clone, Debug)]
pub struct Confirmed {
    from_start: bool,
    worlds: Vec<WorldValue>,
    steps: Vec<StepText>,
    visits: Vec<Visit>,
    tape: Tape,
    /// What was run.
    script: (WorldValue, Vec<Invocation>),
}

impl Confirmed {
    pub(crate) fn script(&self) -> &(WorldValue, Vec<Invocation>) {
        &self.script
    }
    /// It begins at an admitted start, rather than at some world that meets the constraints.
    pub fn from_start(&self) -> bool {
        self.from_start
    }
    pub fn worlds(&self) -> &[WorldValue] {
        &self.worlds
    }
    pub fn steps(&self) -> &[StepText] {
        &self.steps
    }
    pub fn visits(&self) -> &[Visit] {
        &self.visits
    }
    pub fn tape(&self) -> &Tape {
        &self.tape
    }
    /// The last committed world and what precedes it.
    pub fn last(&self) -> (&WorldValue, Before<'_>) {
        let n = self.worlds.len();
        (&self.worlds[n - 1], if n == 1 { Before::Start } else { Before::World(&self.worlds[n - 2]) })
    }
}

/// Why a history does not count.
pub type Broken = String;

/// The world immediately before an action, and for an introduction the one with the newcomer.
#[derive(Clone, Copy)]
struct Around<'w> {
    now: &'w WorldValue,
    grown: Option<&'w WorldValue>,
}

impl<'w> From<&'w WorldValue> for Around<'w> {
    fn from(now: &'w WorldValue) -> Self {
        Around { now, grown: None }
    }
}

struct Running<'r> {
    inv: &'r Invocation,
    entry: WorldValue,
    /// Calls and attempts so far, as indices into the tape.
    calls: Vec<usize>,
    /// Which of its events each call was.
    places: Vec<usize>,
    sent: Vec<usize>,
}

/// What the steps so far leave behind.
#[derive(Default)]
struct Notes {
    visits: Vec<Visit>,
    tape: Tape,
    texts: Vec<String>,
    step: usize,
}

type Values = HashMap<VarId, V>;

pub struct Replay<'a, 'm> {
    pub auth: &'a Authority<'m>,
    /// All constraints of the model that are in force.
    pub constraints: &'a [&'m Claim],
    /// Withdrawn clauses.
    pub off: &'a BTreeSet<String>,
    pub names: BTreeMap<Elem, String>,
    /// The first world is a start. Otherwise it only has to meet what holds in every world.
    pub from_start: bool,
    /// Something undefined kept a question about required calls open.
    pub unsure: Cell<bool>,
}

/// Orders of writes that are tried before giving up.
const ORDERS: usize = 2000;

impl<'m> Replay<'_, 'm> {
    fn m(&self) -> &'m Model {
        self.auth.model()
    }
    fn layout(&self) -> Layout<'m> {
        Layout::new(self.m())
    }

    /// Run `steps` from `start`. The last world must meet the constraints like all others.
    pub fn run(&self, start: WorldValue, steps: &[Invocation]) -> Result<Confirmed, Broken> {
        let script = (start.clone(), steps.to_vec());
        let mut world = start.completed(self.layout());
        world.rename(self.layout(), &self.names);
        self.meets(&world, if self.from_start { Before::Start } else { Before::Nothing })?;
        let mut out = Confirmed {
            from_start: self.from_start,
            worlds: vec![world.clone()],
            steps: vec![],
            visits: vec![],
            tape: Tape::default(),
            script,
        };
        let mut notes = Notes::default();
        for (i, inv) in steps.iter().enumerate() {
            let mut next = world.clone();
            notes.step = i;
            if inv.actor == Actor::External {
                if inv.events.is_empty() {
                    return Err("an external actor does nothing".into());
                }
            } else {
                let target = target_of(inv.actor).expect("not external");
                let d = self.auth.possible(Actor::External, Verb::Invokes, target);
                let nobody = Invocation {
                    actor: Actor::External,
                    object: None,
                    args: vec![],
                    result: None,
                    refused: false,
                    events: vec![],
                };
                self.ensure(
                    &d,
                    &Running { inv: &nobody, entry: world.clone(), calls: vec![], places: vec![], sent: vec![] },
                    &arguments(inv),
                    &world,
                    "invoke the action from outside",
                )?;
            }
            self.invoke(inv, &mut next, &mut vec![], &mut notes)?;
            self.meets(&next, Before::World(&world))?;
            out.steps.push(StepText { title: self.title(inv, &next), events: std::mem::take(&mut notes.texts) });
            out.worlds.push(next.clone());
            world = next;
        }
        (out.visits, out.tape) = (notes.visits, notes.tape);
        Ok(out)
    }

    fn meets(&self, now: &WorldValue, before: Before) -> Result<(), Broken> {
        let scene = Scene::new(self.layout(), now, before);
        let always = |c: &&&Claim| matches!(c.timing, Timing::Stable | Timing::World);
        for c in self.constraints.iter().filter(|c| !matches!(before, Before::Nothing) || always(c)) {
            match scene.violation(c) {
                Ok(None) => {}
                Err(why) if why.is_undefined() => return Err(self.untold(&c.id, &why)),
                _ => return Err(format!("a committed world breaks {}", c.id)),
            }
        }
        Ok(())
    }

    fn invoke<'r>(
        &self,
        inv: &'r Invocation,
        world: &mut WorldValue,
        stack: &mut Vec<Running<'r>>,
        notes: &mut Notes,
    ) -> Result<(), Broken> {
        let m = self.m();
        let depth = stack.len();
        let entry = world.clone();
        if !arguments(inv).iter().all(|v| is_live(world, v)) {
            return Err("an argument is not live".into());
        }
        let method = match inv.actor {
            Actor::Method(id) => Some(m.method(id)),
            _ => None,
        };
        match inv.actor {
            Actor::Method(id) => self.typed(m.method(id), inv)?,
            Actor::Unknown(o) => {
                let fits = match (m.owner(o).kind, inv.object) {
                    (_, None) => true,
                    (OwnerKind::Entity(t), Some(x)) => is_a(self.layout(), x, t),
                    _ => false,
                };
                if !fits || self.auth.has_sealed_methods(o) {
                    return Err("there is no such unknown action".into());
                }
            }
            Actor::External => {}
        }
        if let Some(x) = method {
            let runs = |r: &Running| {
                let Actor::Method(id) = r.inv.actor else { return false };
                let y = m.method(id);
                // Two objects of undeclared types can have two methods where only a contract is declared.
                let other = x.is_abstract && y.is_abstract && r.inv.object != inv.object;
                y.declaration == x.declaration && !other
            };
            if stack.iter().any(runs) {
                return Err(format!("{} is running already", x.path));
            }
        }
        if let Some(x) = method {
            // Guards that read an answer are for later.
            let holds = |guards: &[Clause<Expr>]| {
                let early = guards.iter().filter(|c| !self.off.contains(&c.id) && bindings_in(m, &c.body).is_empty());
                let all = early
                    .map(|c| self.at_entry(x, inv, &entry).truth(&c.body).map_err(|why| self.untold(&c.id, &why)))
                    .collect::<Result<Vec<bool>, _>>()?;
                Ok::<bool, Broken>(all.contains(&true))
            };
            if holds(&x.contract.rejects)? && !(inv.refused && inv.events.is_empty()) {
                return Err(format!("{} has to refuse this at once", x.path));
            }
            if holds(&x.contract.accepts)? && inv.refused {
                return Err(format!("{} owes a success", x.path));
            }
        } else if inv.refused {
            return Err("nothing is known about when this action refuses".into());
        }
        let first = notes.tape.sent.len();
        stack.push(Running { inv, entry: entry.clone(), calls: vec![], places: vec![], sent: vec![] });
        let mut at = 0;
        while at < inv.events.len() {
            let writes = inv.events[at..].iter().take_while(|e| matches!(e, Event::Write { .. })).count();
            if writes > 0 {
                let mut tries = 0;
                let order = self.order(&inv.events[at..at + writes], world, stack, &mut tries)?;
                for e in order {
                    let Event::Write { relation, args, value } = e else { unreachable!() };
                    world.facts.insert((*relation, args.clone()), Some(*value));
                    notes.texts.push(format!("{}{} := {value}", "  ".repeat(depth), self.row(world, *relation, args)));
                }
                at += writes;
                continue;
            }
            match &inv.events[at] {
                Event::Write { .. } => unreachable!("handled above"),
                Event::Introduce { elem, rows } => {
                    self.introduce(*elem, rows, world, stack)?;
                    notes.texts.push(format!("{}introduces {}", "  ".repeat(depth), world.show(m, *elem)));
                }
                Event::Emit { effect, args } => {
                    self.may_emit(*effect, args, world, stack)?;
                    notes.texts.push(format!(
                        "{}attempts {}({})",
                        "  ".repeat(depth),
                        m.effect(*effect).path,
                        args.iter().map(|x| world.show(m, *x)).collect::<Vec<_>>().join(", ")
                    ));
                    let beneath = stack.iter().filter_map(|r| r.inv.object).collect();
                    stack.last_mut().expect("just pushed").sent.push(notes.tape.sent.len());
                    notes.tape.sent.push(Sent {
                        step: notes.step,
                        effect: *effect,
                        args: args.clone(),
                        delivered: true,
                        world: world.clone(),
                        beneath,
                    });
                }
                Event::Call(child) => {
                    let (caller, above) = stack.split_last().expect("just pushed");
                    let target = target_of(child.actor).ok_or("an external actor inside a step")?;
                    let d = self.auth.possible(caller.inv.actor, Verb::Invokes, target);
                    self.ensure(&d, caller, &arguments(child), &*world, "make a call")?;
                    self.limits(above, caller.inv.actor, Verb::Invokes, target, &arguments(child), (&*world).into())?;
                    let own = std::slice::from_ref(caller);
                    self.in_time(own, caller.inv.actor, Verb::Invokes, target, &arguments(child), world)?;
                    let line = notes.texts.len();
                    self.invoke(child, world, stack, notes)?;
                    let own = stack.last_mut().expect("just pushed");
                    own.calls.push(notes.tape.ran.len() - 1);
                    own.places.push(at);
                    notes.texts.insert(line, format!("{}{}", "  ".repeat(depth), self.title(child, world)));
                }
            }
            at += 1;
        }
        let own = stack.pop().expect("pushed above");
        let above = stack.iter().filter(|r| r.inv.object.is_some()).count();
        let sent = if inv.refused { vec![] } else { delivered(&notes.tape.sent, first, above) };
        if let Some(x) = method {
            if inv.refused {
                self.refusal(x, inv, &own, &notes.tape)?;
            } else {
                let answers = self.contract(x, inv, &own, world, &notes.tape, &sent)?;
                notes.visits.push(Visit {
                    method: x.id,
                    step: notes.step,
                    object: inv.object,
                    args: inv.args.clone(),
                    result: inv.result.clone(),
                    answers,
                    entry: entry.clone(),
                    exit: world.clone(),
                    delivered: sent.clone(),
                });
            }
        }
        if inv.refused {
            *world = entry.clone();
            notes.tape.sent[first..].iter_mut().for_each(|s| s.delivered = false);
        }
        let calls = own.calls;
        notes.tape.ran.push(Ran {
            step: notes.step,
            outer: matches!(&stack[..], [] | [Running { inv: Invocation { actor: Actor::External, .. }, .. }]),
            whole: stack.is_empty(),
            actor: inv.actor,
            object: inv.object,
            args: inv.args.clone(),
            result: inv.result.clone(),
            refused: inv.refused,
            entry,
            exit: world.clone(),
            delivered: sent,
            calls,
        });
        Ok(())
    }

    fn typed(&self, x: &Method, inv: &Invocation) -> Result<(), Broken> {
        let m = self.m();
        let own = match (x.receiver, inv.object, x.ty) {
            (Receiver::Instance(_), Some(Elem::Object(c, _)), Some(t)) => c.ty() == t,
            (Receiver::Instance(_), ..) => false,
            (_, None, _) => true,
            _ => false,
        };
        let args = x.params.len() == inv.args.len()
            && x.params.iter().zip(&inv.args).all(|(p, v)| has_type(self.layout(), v, &m.var(*p).ty));
        // An abstract entry stands for the methods of undeclared descendants.
        let supported = !x.is_abstract || matches!(inv.object, Some(Elem::Object(Class::Unknown(_), _)));
        if !own || !args || !supported {
            return Err(format!("{} cannot run like this", x.path));
        }
        Ok(())
    }

    // ---- Actions ----

    /// A legal order for writes that commute in their result.
    fn order<'e>(
        &self,
        writes: &'e [Event],
        world: &WorldValue,
        stack: &[Running],
        tries: &mut usize,
    ) -> Result<Vec<&'e Event>, Broken> {
        fn go<'e>(
            r: &Replay,
            left: &[&'e Event],
            world: &WorldValue,
            stack: &[Running],
            tries: &mut usize,
        ) -> Result<Vec<&'e Event>, Broken> {
            if left.is_empty() {
                return Ok(vec![]);
            }
            let mut last = String::new();
            for i in 0..left.len() {
                *tries += 1;
                if *tries > ORDERS {
                    return Err("no legal order of the writes was found".into());
                }
                let Event::Write { relation, args, value } = left[i] else { unreachable!() };
                if let Err(why) = r.may_change(*relation, args, world, stack) {
                    last = why;
                    continue;
                }
                let mut next = world.clone();
                next.facts.insert((*relation, args.clone()), Some(*value));
                let rest: Vec<&Event> = left.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, e)| *e).collect();
                match go(r, &rest, &next, stack, tries) {
                    Ok(mut order) => {
                        order.insert(0, left[i]);
                        return Ok(order);
                    }
                    Err(why) => last = why,
                }
            }
            Err(last)
        }
        go(self, &writes.iter().collect::<Vec<_>>(), world, stack, tries)
    }

    /// Only an action of the fact's owner changes it, and nothing changes by itself (D74).
    fn may_change(&self, r: RelId, args: &[Elem], world: &WorldValue, stack: &[Running]) -> Result<(), Broken> {
        let who = stack.last().expect("a running invocation");
        let path = &self.m().relation(r).path;
        if !self.auth.is_changeable(r) || !args.iter().all(|x| world.is_live(*x)) {
            return Err(format!("{path} cannot change there"));
        }
        if self.auth.is_announced(r) {
            return Err(format!("{path} is abstract, so there are no tuples of it to change"));
        }
        let d = self.auth.possible(who.inv.actor, Verb::Changes, Target::Relation(r));
        let values: Vec<V> = args.iter().map(|x| V::Elem(Some(*x))).collect();
        self.ensure(&d, who, &values, world, &format!("change {path}"))?;
        self.framed(PlaceKind::Relation(r), args, stack)
    }

    fn may_emit(&self, e: EffectId, args: &[Elem], world: &WorldValue, stack: &[Running]) -> Result<(), Broken> {
        let m = self.m();
        let who = stack.last().expect("a running invocation");
        let types = m.effect(e).params.iter().map(|p| &m.var(*p).ty);
        let values: Vec<V> = args.iter().map(|x| V::Elem(Some(*x))).collect();
        if args.len() != m.effect(e).params.len()
            || !values.iter().zip(types).all(|(v, t)| has_type(self.layout(), v, t) && is_live(world, v))
        {
            return Err(format!("{} has another payload", m.effect(e).path));
        }
        let d = self.auth.possible(who.inv.actor, Verb::Generates, Target::Effect(e));
        self.ensure(&d, who, &values, world, &format!("attempt {}", m.effect(e).path))?;
        self.limits(
            &stack[..stack.len() - 1],
            who.inv.actor,
            Verb::Generates,
            Target::Effect(e),
            &values,
            world.into(),
        )?;
        self.in_time(stack, who.inv.actor, Verb::Generates, Target::Effect(e), &values, world)
    }

    /// Every `only while` of these invocations that may select an attempt by `doer` holds at this moment.
    fn in_time(
        &self,
        by: &[Running],
        doer: Actor,
        verb: Verb,
        target: Target,
        args: &[V],
        world: &WorldValue,
    ) -> Result<(), Broken> {
        for r in by {
            let Actor::Method(id) = r.inv.actor else { continue };
            for (c, d) in self.auth.restrictions(id, doer, verb, target) {
                let selects = match &d {
                    Decision::Always => true,
                    Decision::Never => false,
                    Decision::When(d) => self.certain(d, r, args, world.into(), false),
                };
                if !selects || self.off.contains(&c.id) {
                    continue;
                }
                let mut now = Scene::new(self.layout(), world, Before::World(&r.entry));
                bind(self.m().method(id), r.inv.object, &r.inv.args, &mut now.vars);
                if self.note(now.truth(&c.body.condition)) != Ok(true) {
                    return Err(format!("{} does not hold there", c.id));
                }
            }
        }
        Ok(())
    }

    /// Everyone in `above` lets `doer`, who runs beneath, do this.
    fn limits(
        &self,
        above: &[Running],
        doer: Actor,
        verb: Verb,
        target: Target,
        args: &[V],
        world: Around,
    ) -> Result<(), Broken> {
        for r in above {
            let Actor::Method(id) = r.inv.actor else { continue };
            self.ensure(&self.auth.beneath(id, doer, verb, target), r, args, world, "let this happen beneath it")?;
        }
        Ok(())
    }

    fn introduce(
        &self,
        x: Elem,
        rows: &[(RelId, Vec<Elem>)],
        world: &mut WorldValue,
        stack: &[Running],
    ) -> Result<(), Broken> {
        let m = self.m();
        let who = stack.last().expect("a running invocation");
        let Elem::Object(class, _) = x else { return Err("not an object".into()) };
        let possible = self.auth.targets(Verb::Creates).contains(&Target::New(class.ty()))
            && (matches!(class, Class::Exact(_)) || self.auth.has_unknown_descendants(class.ty()));
        if world.is_live(x) || !possible {
            return Err("not a fresh object of a possible type".into());
        }
        self.framed(PlaceKind::New(class.ty()), &[x], stack)?;
        let before = world.clone();
        world.admit(self.layout(), x, &self.names);
        for (r, args) in rows {
            let relation = m.relation(*r);
            let own = matches!(relation.scope, RelationScope::Instance) && args[0] == x;
            if !args.contains(&x) || !args.iter().all(|a| world.is_live(*a)) || relation.mutable && !own {
                return Err(format!("{} cannot hold from the beginning", relation.path));
            }
            world.facts.insert((*r, args.clone()), Some(true));
        }
        // Rules look at the world before, or at the newcomer as it is introduced.
        let target = Target::New(class.ty());
        let d = self.auth.possible(who.inv.actor, Verb::Creates, target);
        let (args, at) = ([V::Elem(Some(x))], Around { now: &before, grown: Some(world) });
        self.ensure(&d, who, &args, at, &format!("introduce a {}", m.ty(class.ty()).path))?;
        self.limits(&stack[..stack.len() - 1], who.inv.actor, Verb::Creates, target, &args, at)
    }

    /// Every frame on the stack lists the place.
    fn framed(&self, kind: PlaceKind, args: &[Elem], stack: &[Running]) -> Result<(), Broken> {
        for r in stack {
            let Actor::Method(id) = r.inv.actor else { continue };
            let Some(frame) = self.auth.frame(id) else { continue };
            let x = self.m().method(id);
            let fits = |p: &Place| {
                p.kind == kind
                    && p.args.iter().zip(args).all(|(pin, a)| match pin {
                        Pin::Any => true,
                        Pin::Receiver => r.inv.object == Some(*a),
                        Pin::Result => r.inv.result == Some(V::Elem(Some(*a))),
                        Pin::Is(e) => self.at_entry(x, r.inv, &r.entry).eval(e) == Ok(V::Elem(Some(*a))),
                    })
            };
            if !frame.iter().any(fits) {
                return Err(format!("outside the frame of {}", x.path));
            }
        }
        Ok(())
    }

    fn at_entry<'s>(&'s self, x: &Method, inv: &Invocation, entry: &'s WorldValue) -> Scene<'s> {
        let mut s = Scene::new(self.layout(), entry, Before::Nothing);
        bind(x, inv.object, &inv.args, &mut s.vars);
        s
    }

    // ---- Contracts ----

    /// The scene in which a condition of a contract is read that may use answers.
    fn with_answers<'s>(&'s self, x: &Method, inv: &Invocation, entry: &'s WorldValue, answers: &Values) -> Scene<'s> {
        let mut s = self.at_entry(x, inv, entry);
        s.vars.extend(answers.iter().map(|(v, a)| (*v, a.clone())));
        s
    }

    fn note<T>(&self, r: Res<T>) -> Res<T> {
        if matches!(&r, Err(why) if why.is_undefined()) {
            self.unsure.set(true);
        }
        r
    }

    fn untold(&self, id: &str, why: &Blocked) -> Broken {
        format!("{id} has no value: {}", blocked_text(self.m(), why))
    }

    /// The call `c` as made by `inv`: is it this invocation?
    fn is_call(&self, x: &Method, own: &Running, c: &Call, ran: &Ran, answers: &Values) -> bool {
        let Actor::Method(id) = ran.actor else { return false };
        let scene = self.with_answers(x, own.inv, &own.entry, answers);
        let object = c.receiver.as_ref().map(|r| self.note(scene.eval(r)));
        let on = match (&object, self.m().method(id).receiver) {
            (Some(Ok(V::Elem(Some(e)))), Receiver::Instance(_)) => ran.object == Some(*e),
            (None, Receiver::Instance(_)) => false,
            (Some(Err(_)), _) => false,
            _ => ran.object.is_none(),
        };
        let args = c.args.len() == ran.args.len()
            && c.args.iter().zip(&ran.args).all(|(e, v)| self.note(scene.eval(e)).as_ref() == Ok(v));
        let holds = c.condition.as_ref().is_none_or(|e| {
            let mut s = Scene::new(self.layout(), &ran.entry, Before::World(&own.entry));
            s.vars = scene.vars.clone();
            self.note(s.truth(e)) == Ok(true)
        });
        self.auth.dispatch(c).contains(&id) && on && args && holds
    }

    /// Give each required call of `left` an invocation that meets it, and hand the answers to
    /// `then`. Tries every way.
    fn assign(
        &self,
        x: &Method,
        own: &Running,
        tape: &Tape,
        left: &[usize],
        answers: &Values,
        then: &dyn Fn(&Values) -> Result<(), Broken>,
    ) -> Result<(), Broken> {
        if left.is_empty() {
            return then(answers);
        }
        let mut why = "a required call is missing".to_string();
        for i in left {
            let clause = &x.contract.calls[*i];
            let c = &clause.body;
            if !c.needs.iter().all(|v| answers.contains_key(v)) {
                continue;
            }
            why = format!("{} is not met", clause.id);
            let rest: Vec<usize> = left.iter().copied().filter(|j| j != i).collect();
            for (k, at) in own.calls.iter().enumerate() {
                let ran = &tape.ran[*at];
                if !self.is_call(x, own, &c.primary, ran, answers) {
                    continue;
                }
                let mut met = vec![];
                if !ran.refused {
                    met.push(ran);
                } else if let Some(b) = &c.backup {
                    // The backup begins where the primary refused, with nothing in between (D58).
                    let next = own.calls.get(k + 1).filter(|_| own.places[k + 1] == own.places[k] + 1);
                    let next = next.map(|at| &tape.ran[*at]);
                    met.extend(next.filter(|r| !r.refused && self.is_call(x, own, b, r, answers)));
                }
                for ran in met {
                    let mut answers = answers.clone();
                    if let (Some(v), Some(value)) = (c.binding, &ran.result) {
                        answers.insert(v, value.clone());
                    }
                    match self.assign(x, own, tape, &rest, &answers, then) {
                        Ok(()) => return Ok(()),
                        Err(w) => why = w,
                    }
                }
            }
            return Err(why);
        }
        Err(why)
    }

    fn calls_in_force(&self, x: &Method) -> Vec<usize> {
        (0..x.contract.calls.len()).filter(|i| !self.off.contains(&x.contract.calls[*i].id)).collect()
    }

    /// A refusal is forced by the last thing that happened and by nothing before it, or nobody asked for
    /// it. Then no success may be owed, and every call has to be answered on which a guard or a
    /// propagated refusal depends (D82).
    fn refusal(&self, x: &Method, inv: &Invocation, own: &Running, tape: &Tape) -> Result<(), Broken> {
        let m = self.m();
        let early = |c: &&Clause<Expr>| !self.off.contains(&c.id) && bindings_in(m, &c.body).is_empty();
        if x.contract.rejects.iter().filter(early).any(|c| self.at_entry(x, inv, &own.entry).truth(&c.body) == Ok(true))
        {
            return Ok(());
        }
        self.unsure.set(false);
        let sure = |s: &Self| {
            if s.unsure.get() {
                return Err(format!("it cannot be told whether {} has to refuse", x.path));
            }
            Ok(())
        };
        let mut forced = false;
        for n in 1..=own.calls.len() {
            let part = Running {
                inv,
                entry: own.entry.clone(),
                calls: own.calls[..n].to_vec(),
                places: own.places[..n].to_vec(),
                sent: vec![],
            };
            forced = self.stops(x, &part, tape);
            sure(self)?;
            if forced && (n < own.calls.len() || !matches!(inv.events.last(), Some(Event::Call(_)))) {
                return Err(format!("{} goes on after it has to refuse", x.path));
            }
        }
        let owes = self.fires(x, own, tape, &x.contract.accepts);
        sure(self)?;
        if owes {
            return Err(format!("{} owes a success", x.path));
        }
        if forced {
            return Ok(());
        }
        let calls = self.calls_in_force(x);
        let plain = calls.iter().map(|i| &x.contract.calls[*i].body).filter(|c| !c.fallible);
        if plain.into_iter().any(|c| self.is_refused(x, own, tape, c)) {
            return Err(format!("nothing handles what a required call of {} answered", x.path));
        }
        let guards = x.contract.accepts.iter().chain(&x.contract.rejects).filter(|g| !self.off.contains(&g.id));
        let mut wait = self.closure(x, &guards.flat_map(|g| bindings_in(m, &g.body)).collect::<Vec<_>>());
        for i in calls.iter().filter(|i| x.contract.calls[**i].body.fallible) {
            wait.extend(self.closure(x, &x.contract.calls[*i].body.needs));
            wait.push(*i);
        }
        wait.sort();
        wait.dedup();
        sure(self)?;
        self.assign(x, own, tape, &wait, &Values::new(), &|_| Ok(()))
            .map_err(|_| format!("{} refuses before its calls are answered", x.path))
    }

    /// The calls that must be answered before these can be.
    fn closure(&self, x: &Method, first: &[VarId]) -> Vec<usize> {
        let calls = self.calls_in_force(x);
        let mut need: Vec<usize> = vec![];
        let mut open: Vec<VarId> = first.to_vec();
        while let Some(v) = open.pop() {
            for i in calls.iter().filter(|i| x.contract.calls[**i].body.binding == Some(v)) {
                if !need.contains(i) {
                    need.push(*i);
                    open.extend(&x.contract.calls[*i].body.needs);
                }
            }
        }
        need
    }

    /// One of these guards holds with what the calls so far answered. Those that read no answer are not
    /// looked at.
    fn fires(&self, x: &Method, own: &Running, tape: &Tape, guards: &[Clause<Expr>]) -> bool {
        let closure = |first: &[VarId]| self.closure(x, first);
        for g in guards.iter().filter(|c| !self.off.contains(&c.id)) {
            let needs = bindings_in(self.m(), &g.body);
            let holds = |a: &Values| {
                if self.note(self.with_answers(x, own.inv, &own.entry, a).truth(&g.body)) == Ok(true) {
                    Ok(())
                } else {
                    Err(String::new())
                }
            };
            if !needs.is_empty() && self.assign(x, own, tape, &closure(&needs), &Values::new(), &holds).is_ok() {
                return true;
            }
        }
        false
    }

    /// The calls so far force a refusal.
    fn stops(&self, x: &Method, own: &Running, tape: &Tape) -> bool {
        let calls = self.calls_in_force(x);
        let passed_on = calls.iter().map(|i| &x.contract.calls[*i].body).filter(|c| c.fallible);
        self.fires(x, own, tape, &x.contract.rejects) || passed_on.into_iter().any(|c| self.is_refused(x, own, tape, c))
    }

    /// Both arms of the call refused, or the only one.
    fn is_refused(&self, x: &Method, own: &Running, tape: &Tape, c: &RequiredCall) -> bool {
        let refused = |k: usize| own.calls.get(k).map(|at| &tape.ran[*at]).filter(|r| r.refused);
        let refuses = |a: &Values| {
            let found = (0..own.calls.len()).any(|k| {
                let is = |k: usize, c: &Call| refused(k).is_some_and(|r| self.is_call(x, own, c, r, a));
                is(k, &c.primary)
                    && c.backup
                        .as_ref()
                        .is_none_or(|b| own.places.get(k + 1) == Some(&(own.places[k] + 1)) && is(k + 1, b))
            });
            if found {
                Ok(())
            } else {
                Err(String::new())
            }
        };
        self.assign(x, own, tape, &self.closure(x, &c.needs), &Values::new(), &refuses).is_ok()
    }

    /// A successful invocation keeps every promise. Returns what its calls answered.
    fn contract(
        &self,
        x: &Method,
        inv: &Invocation,
        own: &Running,
        exit: &WorldValue,
        tape: &Tape,
        sent: &[Sent],
    ) -> Result<Values, Broken> {
        let found = std::cell::RefCell::new(Values::new());
        self.assign(x, own, tape, &self.calls_in_force(x), &Values::new(), &|answers| {
            self.promises(x, inv, own, exit, tape, sent, answers)?;
            *found.borrow_mut() = answers.clone();
            Ok(())
        })?;
        Ok(found.into_inner())
    }

    #[allow(clippy::too_many_arguments)]
    fn promises(
        &self,
        x: &Method,
        inv: &Invocation,
        own: &Running,
        exit: &WorldValue,
        tape: &Tape,
        sent: &[Sent],
        answers: &Values,
    ) -> Result<(), Broken> {
        let m = self.m();
        let entry = &own.entry;
        let mut now = Scene { sent: Some(sent), ..Scene::new(self.layout(), exit, Before::World(entry)) };
        bind(x, inv.object, &inv.args, &mut now.vars);
        now.vars.extend(answers.iter().map(|(v, a)| (*v, a.clone())));
        if let Some(v) = x.result {
            let value = inv.result.as_ref().ok_or("no result")?;
            if !has_type(self.layout(), value, &m.var(v).ty) || !is_live(exit, value) {
                return Err(format!("{} returns something else", x.path));
            }
            now.vars.insert(v, value.clone());
        }
        let before = self.with_answers(x, inv, entry, answers);
        for c in x.contract.rejects.iter().filter(|c| !self.off.contains(&c.id)) {
            if before.truth(&c.body) != Ok(false) {
                return Err(format!("{} forces a refusal", c.id));
            }
        }
        for c in x.contract.ensures.iter().filter(|c| !self.off.contains(&c.id)) {
            match now.truth(&c.body) {
                Ok(true) => {}
                Err(why) if why.is_undefined() => return Err(self.untold(&c.id, &why)),
                _ => return Err(format!("{} does not hold", c.id)),
            }
        }
        let mut any = x.contract.returns.is_empty();
        for c in &x.contract.returns {
            let applies = c.body.condition.as_ref().map_or(Ok(true), |e| before.truth(e)).map_err(|_| c.id.clone())?;
            any |= applies || self.off.contains(&c.id);
            if !applies || self.off.contains(&c.id) {
                continue;
            }
            let matches = now.matching(c.body.element, &c.body.filter).map_err(|_| c.id.clone())?;
            let fits = match &inv.result {
                Some(V::Set(s)) if c.body.all => *s == matches.into_iter().collect(),
                Some(V::Elem(Some(r))) if !c.body.all => matches.contains(r),
                _ => false,
            };
            if !fits {
                return Err(format!("{} does not hold", c.id));
            }
        }
        for e in x.contract.emissions.iter().filter(|e| !self.off.contains(&e.id)) {
            let mut at_entry = before.clone();
            at_entry.vars = now.vars.clone();
            let args = e
                .body
                .args
                .iter()
                .map(|a| at_entry.eval(a))
                .collect::<Result<Vec<V>, _>>()
                .map_err(|_| e.id.clone())?;
            let met = own.sent.iter().map(|i| &tape.sent[*i]).any(|s| {
                let same = s.effect == e.body.effect && s.args.iter().zip(&args).all(|(x, v)| *v == V::Elem(Some(*x)));
                let around = Scene { now: &s.world, before: Before::World(entry), sent: None, ..now.clone() };
                same && e.body.condition.as_ref().is_none_or(|c| around.truth(c) == Ok(true))
            });
            if !met {
                return Err(format!("{} is not delivered", e.id));
            }
        }
        if any {
            Ok(())
        } else {
            Err(format!("no result case of {} applies", x.path))
        }
    }

    // ---- Policy ----

    fn ensure<'w>(
        &self,
        d: &Decision,
        who: &Running,
        args: &[V],
        now: impl Into<Around<'w>>,
        what: &str,
    ) -> Result<(), Broken> {
        let fine = match d {
            Decision::Always => true,
            Decision::Never => false,
            Decision::When(c) => self.certain(c, who, args, now.into(), true),
        };
        if fine {
            Ok(())
        } else {
            Err(format!("{} may not {what} here", self.auth.actor_path(who.inv.actor)))
        }
    }

    /// The condition holds; what cannot be told counts as `!sign`. Under a negation the sign flips.
    fn certain(&self, c: &Cond, who: &Running, args: &[V], now: Around, sign: bool) -> bool {
        match c {
            Cond::All(items) => items.iter().all(|c| self.certain(c, who, args, now, sign)),
            Cond::Any(items) => items.iter().any(|c| self.certain(c, who, args, now, sign)),
            Cond::Not(c) => !self.certain(c, who, args, now, !sign),
            Cond::Match(x) => self.matches(x, who, args, now, sign),
        }
    }

    fn matches(&self, x: &Match, who: &Running, args: &[V], now: Around, sign: bool) -> bool {
        let part = |p: Part| match p {
            Part::Actor => who.inv.object.map(|e| V::Elem(Some(e))),
            Part::ActorArg(i) => who.inv.args.get(i).cloned(),
            Part::Arg(i) => args.get(i).cloned(),
        };
        let mut scene = Scene::new(self.layout(), if x.at_entry { &who.entry } else { now.now }, Before::Nothing);
        // A rule about a newcomer reads the world with it.
        let there = if x.newborn { now.grown.unwrap_or(now.now) } else { now.now };
        for (v, p) in &x.bindings {
            scene.vars.insert(*v, part(*p).unwrap_or(V::Elem(None)));
        }
        fn all(
            r: &Replay,
            tests: &[Test],
            part: &dyn Fn(Part) -> Option<V>,
            s: &Scene,
            now: &WorldValue,
            sign: bool,
        ) -> bool {
            tests.iter().all(|t| match t {
                Test::Is(p, e) => match (part(*p), s.eval(e)) {
                    (None, _) => false,
                    (_, Err(_)) => !sign,
                    (Some(V::Elem(a)), Ok(V::Elem(b))) => a.is_some() && a == b,
                    (Some(a), Ok(b)) => a == b,
                },
                Test::HasType(p, t) => matches!(part(*p), Some(V::Elem(Some(x))) if is_a(r.layout(), x, *t)),
                Test::Holds(e) => Scene { now, before: Before::Nothing, ..s.clone() }.truth(e).unwrap_or(!sign),
                Test::Not(inner) => !all(r, inner, part, s, now, !sign),
                Test::During(_) => !sign,
            })
        }
        fn go<'s>(
            r: &Replay,
            x: &Match,
            sign: bool,
            free: &[VarId],
            s: &Scene<'s>,
            test: &dyn Fn(&Scene<'s>) -> bool,
        ) -> bool {
            let Some((v, rest)) = free.split_first() else { return test(s) };
            let (values, others) = s.values(*v);
            others && !sign
                || values.into_iter().any(|e| {
                    let mut s = s.clone();
                    s.vars.insert(*v, V::Elem(Some(e)));
                    go(r, x, sign, rest, &s, test)
                })
        }
        go(self, x, sign, &x.free, &scene, &|s| all(self, &x.tests, &part, s, there, sign))
    }

    // ---- Text ----

    fn title(&self, inv: &Invocation, w: &WorldValue) -> String {
        let m = self.m();
        let shown = |v: &V| show(m, w, v);
        let args = inv.args.iter().map(shown).collect::<Vec<_>>().join(", ");
        let on = inv.object.map(|x| w.show(m, x));
        let mut out = match (inv.actor, on) {
            (Actor::Method(id), Some(on)) => format!("{} on {on}({args})", m.method(id).path),
            (Actor::Method(id), None) => format!("{}({args})", m.method(id).path),
            (Actor::Unknown(o), on) => {
                let owner = if m.owner(o).path.is_empty() { "the file" } else { &m.owner(o).path };
                format!("an undeclared action of {owner}{}", on.map_or(String::new(), |x| format!(" on {x}")))
            }
            (Actor::External, _) if inv.events.len() > 1 => {
                format!("an external actor combines {} actions in one step", inv.events.len())
            }
            (Actor::External, _) => match inv.events.first() {
                Some(Event::Write { relation, .. }) => {
                    format!("an external actor changes {}", m.relation(*relation).path)
                }
                Some(Event::Introduce { elem, .. }) => format!("an external actor introduces {}", w.show(m, *elem)),
                Some(Event::Emit { effect, args }) => format!(
                    "an external actor attempts {}({})",
                    m.effect(*effect).path,
                    args.iter().map(|x| w.show(m, *x)).collect::<Vec<_>>().join(", ")
                ),
                _ => "an external actor".into(),
            },
        };
        if inv.refused {
            out += " refuses";
        } else if let Some(r) = &inv.result {
            out += &format!(" returns {}", shown(r));
        }
        out
    }

    fn row(&self, w: &WorldValue, r: RelId, args: &[Elem]) -> String {
        let m = self.m();
        format!("{}({})", m.relation(r).path, args.iter().map(|x| w.show(m, *x)).collect::<Vec<_>>().join(", "))
    }
}

pub fn show(m: &Model, w: &WorldValue, v: &V) -> String {
    match v {
        V::Bool(b) => b.to_string(),
        V::Elem(Some(x)) => w.show(m, *x),
        V::Elem(None) => "nothing".into(),
        V::Set(s) => format!("{{{}}}", s.iter().map(|x| w.show(m, *x)).collect::<Vec<_>>().join(", ")),
    }
}

/// Receiver first.
fn arguments(inv: &Invocation) -> Vec<V> {
    inv.object.map(|x| V::Elem(Some(x))).into_iter().chain(inv.args.iter().cloned()).collect()
}

pub fn target_of(a: Actor) -> Option<Target> {
    match a {
        Actor::Method(id) => Some(Target::Method(id)),
        Actor::Unknown(o) => Some(Target::Unknown(o)),
        Actor::External => None,
    }
}

/// Values of a method's variables.
pub fn bind(x: &Method, object: Option<Elem>, args: &[V], vars: &mut HashMap<VarId, V>) {
    if let Receiver::Instance(v) = x.receiver {
        vars.insert(v, V::Elem(object));
    }
    vars.extend(x.params.iter().copied().zip(args.iter().cloned()));
}

fn is_a(layout: Layout, x: Elem, t: TypeId) -> bool {
    matches!(x, Elem::Object(c, _) if layout.classes(t).contains(&c))
}

fn is_live(w: &WorldValue, v: &V) -> bool {
    match v {
        V::Bool(_) => true,
        V::Elem(x) => x.is_some_and(|x| w.is_live(x)),
        V::Set(s) => s.iter().all(|x| w.is_live(*x)),
    }
}

fn has_type(layout: Layout, v: &V, ty: &Ty) -> bool {
    match (v, ty) {
        (V::Elem(Some(Elem::Variant(t, _))), Ty::Named(u)) => t == u,
        (V::Elem(Some(x)), ty) => entity_type(layout.m, ty).is_some_and(|t| is_a(layout, *x, t)),
        (V::Set(s), Ty::Set(inner)) => s.iter().all(|x| has_type(layout, &V::Elem(Some(*x)), inner)),
        _ => false,
    }
}
