//! Histories and results as text and JSON.

use crate::act::Invocation;
use crate::behavior::{Explored, Place, Step};
use crate::eval::System;
use crate::exec::{Event, GoalKind, Trace};
use crate::layout::*;
use crate::*;

pub struct Printer<'a, 'm> {
    pub s: &'a System<'m>,
    pub x: &'a Explored,
    /// Names from an observation file.
    pub names: &'a HashMap<Atom, String>,
    pub goals: &'a [GoalKind],
}

impl Printer<'_, '_> {
    fn atom(&self, a: Atom) -> String {
        let l = &self.s.l;
        let ty = &l.m.ty(l.type_of(a));
        let short = ty.path.rsplit('.').next().unwrap_or(&ty.path);
        match l.atoms[a as usize].0 {
            AtomKind::Slot(g) if l.groups[g].unknown => format!("{short}?{}", a as usize - l.groups[g].first),
            AtomKind::Slot(g) => {
                self.names.get(&a).cloned().unwrap_or_else(|| format!("{short}#{}", a as usize - l.groups[g].first))
            }
            AtomKind::Participant => ty.path.clone(),
            AtomKind::Variant(i) => match &ty.kind {
                TypeKind::Enum(v) => format!("{short}.{}", v[i]),
                _ => unreachable!("variants belong to enums"),
            },
        }
    }

    /// `names` maps the slots of a renamed world to those of the start.
    fn value(&self, v: Val, names: Option<&[Atom]>) -> String {
        match names.map_or(v, |n| rename(v, n)) {
            Val::Bool(b) => b.to_string(),
            Val::Atom(a) => self.atom(a),
            Val::Set(s) => format!("{{{}}}", bits(s).map(|a| self.atom(a as Atom)).collect::<Vec<_>>().join(", ")),
            Val::Method(m, _) => self.s.m.methods[m as usize].path.clone(),
            Val::Step(i) => format!("step {i}"),
            Val::Event(_) => "this attempt".into(),
        }
    }

    fn values(&self, v: &[Val], names: Option<&[Atom]>) -> String {
        v.iter().map(|v| self.value(*v, names)).collect::<Vec<_>>().join(", ")
    }

    pub fn world(&self, w: &World, names: Option<&[Atom]>) -> Vec<String> {
        let l = &self.s.l;
        let mut out: Vec<String> = bits(w.live as u128).map(|a| self.value(Val::Atom(a as Atom), names)).collect();
        out.sort();
        let mut rows: Vec<_> = bits(w.cells)
            .map(|c| format!("{}({})", l.m.relation(l.cells[c].relation).path, self.values(&l.cells[c].args, names)))
            .collect();
        rows.sort();
        out.extend(rows);
        out
    }

    fn invocation(&self, i: &Invocation, names: &[Atom]) -> String {
        let on = i.receiver.map(|r| format!(" on {}", self.value(Val::Atom(r), Some(names)))).unwrap_or_default();
        match i.actor {
            Actor::Method(id) => format!("{}({}){on}", self.s.m.method(id).path, self.values(&i.args, Some(names))),
            Actor::Unknown(o) => format!("unknown action of {}{on}", self.s.m.owner(o).path),
            Actor::External => "external action".into(),
        }
    }

    fn events(&self, t: &Trace, names: &[Atom], indent: usize, out: &mut Vec<String>) {
        let l = &self.s.l;
        let mut items = vec![];
        let mut at = t.as_ref();
        while let Some(link) = at {
            items.push(&link.item);
            at = link.before.as_ref();
        }
        let pad = "  ".repeat(indent);
        for item in items.into_iter().rev() {
            match item {
                Event::Write { cell, value } => {
                    let c = &l.cells[*cell];
                    out.push(format!(
                        "{pad}write {}({}) = {value}",
                        l.m.relation(c.relation).path,
                        self.values(&c.args, Some(names))
                    ));
                }
                Event::Create { slot, world } => {
                    let rows = bits(world.cells).map(|c| &l.cells[c]).filter(|c| c.slots >> slot & 1 == 1);
                    let rows: Vec<_> = rows
                        .map(|c| format!("{}({})", l.m.relation(c.relation).path, self.values(&c.args, Some(names))))
                        .collect();
                    let with = if rows.is_empty() { String::new() } else { format!(" with {}", rows.join(", ")) };
                    out.push(format!("{pad}create {}{with}", self.value(Val::Atom(*slot), Some(names))));
                }
                Event::Attempt { payload, broken } => {
                    let (e, args) = &l.payloads[*payload];
                    let breaks = if broken.is_some() { ", breaking the goal" } else { "" };
                    out.push(format!(
                        "{pad}attempt {}({}){breaks}",
                        l.m.effect(*e).path,
                        self.values(args, Some(names))
                    ));
                }
                Event::Call { invocation, refused, result, inside } => {
                    let end = match (refused, result) {
                        (true, _) => " refuses".to_string(),
                        (false, Some(r)) => format!(" returns {}", self.value(*r, Some(names))),
                        (false, None) => String::new(),
                    };
                    out.push(format!("{pad}call {}{end}", self.invocation(invocation, names)));
                    self.events(inside, names, indent + 1, out);
                }
                Event::Broken { goal, .. } => {
                    if let GoalKind::Method(id) = &self.goals[*goal] {
                        out.push(format!("{pad}{id} fails at this exit"));
                    }
                }
            }
        }
    }

    pub fn step(&self, step: &Step) -> StepRecord {
        self.named_step(step, &(0..self.s.l.slots as Atom).collect::<Vec<_>>())
    }

    fn named_step(&self, step: &Step, names: &[Atom]) -> StepRecord {
        let mut events = vec![];
        self.events(&step.trace, names, 0, &mut events);
        StepRecord {
            action: self.invocation(&step.by, names),
            refused: step.refused,
            result: step.result.map(|r| self.value(r, Some(names))),
            events,
            world: self.world(&step.post, Some(names)),
        }
    }

    /// The history to a place. Objects keep the names they have in its first world.
    pub fn history(&self, place: Place, values: &[(String, Val)]) -> History {
        let mut path = vec![];
        let mut at = match place {
            Place::Node(n) => n,
            Place::Step(i) => {
                path.push(i);
                self.x.steps[i].from
            }
        };
        while let Some((i, _)) = &self.x.nodes[at].via {
            path.push(*i);
            at = self.x.steps[*i].from;
        }
        path.reverse();
        // From the slots of the current node to first names.
        let mut names: Vec<Atom> = (0..self.s.l.slots as Atom).collect();
        let start = self.world(&self.x.nodes[at].world, Some(&names));
        let mut steps = vec![];
        for (n, i) in path.iter().enumerate() {
            let step = &self.x.steps[*i];
            steps.push(self.named_step(step, &names));
            if n + 1 < path.len() || matches!(place, Place::Node(_)) {
                let via = self.x.nodes.iter().find_map(|x| x.via.as_ref().filter(|v| v.0 == *i));
                let renamed = &via.expect("inner steps lead to a world").1;
                let mut next = names.clone();
                renamed.iter().enumerate().for_each(|(from, to)| next[*to as usize] = names[from]);
                names = next;
            }
        }
        let values = values.iter().map(|(n, v)| (n.clone(), self.value(*v, Some(&names)))).collect();
        History { start, steps, values }
    }
}

// ---- JSON ----

fn list(x: &[String]) -> Json {
    Json::arr(x.iter().map(String::as_str))
}

fn number(n: usize) -> Json {
    Json::from(n as i64)
}

impl Bounds {
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("scope", Json::obj(self.scope.iter().map(|(t, n)| (t.clone(), number(*n))))),
            ("steps", number(self.steps)),
            ("children", number(self.children)),
            ("depth", number(self.depth)),
            ("complete", self.complete.into()),
        ])
    }
}

impl History {
    pub fn to_json(&self) -> Json {
        let step = |s: &StepRecord| {
            Json::obj([
                ("action", Json::from(s.action.as_str())),
                ("refused", s.refused.into()),
                ("result", s.result.as_deref().map_or(Json::Null, Json::from)),
                ("events", list(&s.events)),
                ("world", list(&s.world)),
            ])
        };
        Json::obj([
            ("start", list(&self.start)),
            ("steps", Json::arr(self.steps.iter().map(step))),
            ("values", Json::obj(self.values.iter().map(|(n, v)| (n.clone(), Json::from(v.as_str()))))),
        ])
    }

    pub fn text(&self) -> String {
        let mut out = format!("    start: {}\n", self.start.join(", "));
        for (i, s) in self.steps.iter().enumerate() {
            let end = match (&s.result, s.refused) {
                (_, true) => " refuses".to_string(),
                (Some(r), _) => format!(" returns {r}"),
                _ => String::new(),
            };
            out += &format!("    step {}: {}{end}\n", i + 1, s.action);
            s.events.iter().for_each(|e| out += &format!("      {e}\n"));
            out += &format!("      => {}\n", s.world.join(", "));
        }
        if !self.values.is_empty() {
            let v: Vec<_> = self.values.iter().map(|(n, v)| format!("{n} = {v}")).collect();
            out += &format!("    where {}\n", v.join(", "));
        }
        out
    }
}

impl RefResult {
    pub fn word(&self) -> &'static str {
        match self {
            RefResult::Holds => "holds",
            RefResult::Counterexample(_) => "counterexample",
            RefResult::Witness(_) => "witness",
            RefResult::NoWitness => "no_witness",
            RefResult::Undefined(_) => "undefined",
            RefResult::NoStart => "no_start",
        }
    }
    fn history(&self) -> Option<&History> {
        match self {
            RefResult::Counterexample(h) | RefResult::Witness(h) => Some(h),
            _ => None,
        }
    }
}

impl RefOutcome {
    pub fn to_json(&self) -> Json {
        let history = |h: Option<&History>| h.map_or(Json::Null, History::to_json);
        let claim = |c: &RefClaim| {
            let mut j = Json::obj([("id", Json::from(c.id.as_str())), ("result", c.result.word().into())]);
            if let Some(h) = c.result.history() {
                j.set("history", h.to_json());
            }
            if let RefResult::Undefined(why) = &c.result {
                j.set("reason", why.as_str());
            }
            j
        };
        let method = |m: &MethodReport| {
            Json::obj([
                ("action", Json::from(m.method.as_str())),
                ("succeeds", m.succeeds.into()),
                ("stuck", history(m.stuck.as_ref())),
                ("scope_too_small", m.scope_too_small.into()),
                ("undecided", m.undecided.into()),
            ])
        };
        let reach = |r: &(String, Option<History>)| {
            Json::obj([("relation", Json::from(r.0.as_str())), ("history", history(r.1.as_ref()))])
        };
        let undefined =
            |u: &(String, String)| Json::obj([("clause", Json::from(u.0.as_str())), ("reason", u.1.as_str().into())]);
        Json::obj([
            ("claims", Json::arr(self.claims.iter().map(claim))),
            ("reach", Json::arr(self.reach.iter().map(reach))),
            ("feasibility", Json::arr(self.feasibility.iter().map(method))),
            ("starts", number(self.starts)),
            ("worlds", number(self.worlds.len())),
            ("undefined", Json::arr(self.undefined.iter().map(undefined))),
            ("bounds", self.bounds.to_json()),
        ])
    }

    pub fn text(&self) -> String {
        let mut out = String::new();
        for c in &self.claims {
            out += &format!("{}: {}\n", c.id, c.result.word().replace('_', " "));
            if let RefResult::Undefined(why) = &c.result {
                out += &format!("    {why}\n");
            }
            out += &c.result.history().map(History::text).unwrap_or_default();
        }
        for (r, h) in &self.reach {
            out += &format!("reach {r}: {}\n", if h.is_some() { "witness" } else { "no witness" });
            out += &h.as_ref().map(History::text).unwrap_or_default();
        }
        for m in &self.feasibility {
            let notes = [
                (!m.succeeds, "no successful invocation"),
                (m.stuck.is_some(), "stuck input"),
                (m.scope_too_small, "scope too small for some input"),
                (m.undecided, "undecided for some input"),
            ];
            let notes: Vec<_> = notes.iter().filter(|n| n.0).map(|n| n.1).collect();
            out += &format!(
                "action {}: {}\n",
                m.method,
                if notes.is_empty() { "feasible".into() } else { notes.join("; ") }
            );
            out += &m.stuck.as_ref().map(History::text).unwrap_or_default();
        }
        for (id, why) in &self.undefined {
            out += &format!("no value in {id}: {why}\n");
        }
        out + &format!("{} starts, {} worlds. {}\n", self.starts, self.worlds.len(), self.bounds.to_json().to_compact())
    }
}

impl AuditOutcome {
    pub fn to_json(&self) -> Json {
        let claim = |(id, r): &(String, AuditResult)| {
            let mut j = Json::obj([("id", Json::from(id.as_str())), ("result", r.word().into())]);
            match r {
                AuditResult::False(w) => j.set("completion", list(w)),
                AuditResult::Mixed(t, f) => {
                    j.set("true_in", list(t));
                    j.set("false_in", list(f));
                }
                AuditResult::Undefined(why) => j.set("reason", why.as_str()),
                _ => {}
            }
            j
        };
        Json::obj([
            ("claims", Json::arr(self.claims.iter().map(claim))),
            ("completions", number(self.completions)),
            ("bounds", self.bounds.to_json()),
        ])
    }
}

impl AuditResult {
    pub fn word(&self) -> &'static str {
        match self {
            AuditResult::True => "true_in_all",
            AuditResult::False(_) => "false_in_all",
            AuditResult::Mixed(..) => "mixed",
            AuditResult::NotApplicable => "not_applicable",
            AuditResult::Undefined(_) => "undefined",
        }
    }
}
