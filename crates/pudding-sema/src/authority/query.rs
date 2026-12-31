//! Questions of the command line: who acts directly, by which route, and why.

use super::*;
use pudding_util::Json;
use std::collections::BTreeSet;

/// One actor in the answer to [`Authority::direct_actors`].
#[derive(Clone, Debug)]
pub struct DirectActor {
    pub actor: Actor,
    pub authority: Decision,
    pub inventory: Decision,
    /// The actor's own `only` and `never` clauses.
    pub own_bounds: Decision,
}

/// One call on a route.
#[derive(Clone, Debug)]
pub struct Link {
    pub decision: Decision,
    /// Clauses of the caller's contract that require the call. Empty: merely authorized.
    pub required_by: Vec<String>,
}

/// A chain of calls that ends in a direct action on the target.
#[derive(Clone, Debug)]
pub struct Route {
    /// From the outer actor to the direct one.
    pub actors: Vec<Actor>,
    /// One fewer than `actors`.
    pub links: Vec<Link>,
    /// The direct action itself.
    pub action: Link,
}

#[derive(Clone, Debug)]
pub struct Routes {
    /// Shortest first, then by names.
    pub routes: Vec<Route>,
    /// Some routes within the depth were left out.
    pub truncated: bool,
}

impl<'m> Authority<'m> {
    /// Actors that policy admits, with what inventories and own bounds say about each. Actors
    /// that are authorized but never act stay visible.
    pub fn direct_actors(&self, verb: Verb, target: Target) -> Vec<DirectActor> {
        let of = |actor| DirectActor {
            actor,
            authority: self.admitted(actor, verb, target),
            inventory: self.listed(actor, verb, target),
            own_bounds: self.bounded(actor, verb, target),
        };
        self.actors().into_iter().map(of).filter(|d| !d.authority.is_never()).collect()
    }

    /// Clauses by which a method owes this action itself.
    fn required_by(&self, a: Actor, target: Target) -> Vec<String> {
        let Actor::Method(id) = a else { return vec![] };
        let c = &self.m.method(id).contract;
        match target {
            Target::Method(t) => {
                let owes = |r: &RequiredCall| {
                    std::iter::once(&r.primary).chain(&r.backup).any(|call| self.dispatch(call).contains(&t))
                };
                c.calls.iter().filter(|c| owes(&c.body)).map(|c| c.id.clone()).collect()
            }
            Target::Effect(e) => c.emissions.iter().filter(|c| c.body.effect == e).map(|c| c.id.clone()).collect(),
            _ => vec![],
        }
    }

    /// Whether an actor on a chain of calls runs the method that the target would enter. That entry is
    /// refused (D61). Two objects can have two implementations of an abstract method.
    pub fn enters_itself(&self, a: Actor, target: Target) -> bool {
        let (Actor::Method(x), Target::Method(y)) = (a, target) else { return false };
        let (x, y) = (self.m.method(x), self.m.method(y));
        x.declaration == y.declaration && !(x.is_abstract && y.is_abstract)
    }

    /// Ways to cause an action through at most `depth` calls. No actor repeats on a route. A
    /// method whose frame or tree bounds exclude the action is on none, and no route enters a method
    /// that is running already.
    pub fn routes(&self, verb: Verb, target: Target, depth: usize, limit: usize) -> Routes {
        let kind = match target {
            Target::Relation(r) => Some(PlaceKind::Relation(r)),
            Target::New(t) => Some(PlaceKind::New(t)),
            Target::Effect(e) => Some(PlaceKind::Effect(e)),
            _ => None,
        };
        let actors = self.actors();
        let may_cause = |a: Actor| {
            let effect = matches!(kind, Some(PlaceKind::Effect(_)));
            kind.is_none_or(|k| if effect { self.effects(a) } else { self.reach(a) }.iter().any(|p| p.kind == k))
        };
        let able: Vec<Actor> = actors.into_iter().filter(|a| may_cause(*a)).collect();
        let calls: Vec<(Actor, Vec<CallEdge>)> = match depth {
            0 => vec![],
            _ => able.iter().map(|a| (*a, self.calls(*a))).collect(),
        };
        let mut out = vec![];
        for a in able.iter().filter(|a| !self.enters_itself(**a, target)) {
            let decision = self.possible(*a, verb, target);
            if !decision.is_never() {
                let action = Link { decision, required_by: self.required_by(*a, target) };
                out.push(Route { actors: vec![*a], links: vec![], action });
            }
        }
        out.sort_by_key(|r| self.route_name(r));
        let (mut from, mut truncated) = (0, false);
        for _ in 0..depth {
            let mut longer = vec![];
            for route in &out[from..] {
                let first = route.actors[0];
                let callee = match first {
                    Actor::Method(id) => Target::Method(id),
                    Actor::Unknown(o) => Target::Unknown(o),
                    Actor::External => continue,
                };
                let running = |c: Actor| {
                    let on = |a: &Actor| matches!(a, Actor::Method(x) if self.enters_itself(c, Target::Method(*x)));
                    route.actors.contains(&c) || self.enters_itself(c, target) || route.actors.iter().any(on)
                };
                for (caller, edges) in calls.iter().filter(|(c, _)| !running(*c)) {
                    let Some(e) = edges.iter().find(|e| e.callee == callee) else { continue };
                    let link = Link { decision: e.decision.clone(), required_by: self.required_by(*caller, callee) };
                    longer.push(Route {
                        actors: std::iter::once(*caller).chain(route.actors.iter().copied()).collect(),
                        links: std::iter::once(link).chain(route.links.iter().cloned()).collect(),
                        action: route.action.clone(),
                    });
                    truncated |= longer.len() + out.len() > limit;
                    if truncated {
                        break;
                    }
                }
            }
            longer.sort_by_key(|r| self.route_name(r));
            from = out.len();
            out.extend(longer);
            if truncated {
                break;
            }
        }
        truncated |= out.len() > limit;
        out.truncate(limit);
        Routes { routes: out, truncated }
    }

    /// Whether a route leads through an heir that nobody has declared.
    pub fn is_hypothetical(&self, r: &Route) -> bool {
        r.actors.iter().any(|a| match *a {
            Actor::Method(id) => self.is_undeclared(self.m.method(id).ty),
            Actor::Unknown(o) => {
                matches!(self.m.owner(o).kind, OwnerKind::Entity(t) if self.is_undeclared(Some(t)))
            }
            Actor::External => false,
        })
    }

    /// Routes through what is declared come first.
    fn route_name(&self, r: &Route) -> (bool, Vec<String>) {
        (self.is_hypothetical(r), r.actors.iter().map(|a| self.actor_path(*a)).collect())
    }

    // ---- JSON ----

    fn actor_json(&self, a: Actor) -> Json {
        match a {
            Actor::Method(id) => Json::obj([("action", Json::from(self.m.method(id).path.as_str()))]),
            Actor::Unknown(o) => Json::obj([("unknown_actions_of", Json::from(self.m.owner(o).path.as_str()))]),
            Actor::External => "external".into(),
        }
    }

    fn rules_json(&self, rules: &[RuleUse]) -> Json {
        Json::arr(
            rules.iter().map(|r| Json::obj([("id", Json::from(r.id.as_str())), ("applies", r.when.json(self.m))])),
        )
    }

    /// The answer about one action with its reasons, for `pudding explain`.
    pub fn admission_json(&self, actor: Actor, verb: Verb, target: Target) -> Json {
        let a = self.admission(actor, verb, target);
        let gate = |g: &GateUse| {
            let mut out = Json::obj([
                ("gate", Json::from(self.gate_path(target, g.item))),
                ("access", g.access.word().into()),
                ("grants", self.rules_json(&g.grants)),
            ]);
            if !g.needed.is_always() {
                out.set("needed", g.needed.json(self.m));
            }
            out
        };
        let ownership = match &a.ownership {
            Ownership::NotNeeded => Json::Null,
            Ownership::Fixed => "fixed".into(),
            Ownership::Owner => "owner".into(),
            Ownership::Foreign => "foreign".into(),
        };
        Json::obj([
            ("actor", self.actor_json(actor)),
            ("verb", verb.keyword().into()),
            ("target", self.target_path(target).into()),
            ("admitted", a.decision.json(self.m)),
            ("gates", Json::arr(a.gates.iter().map(gate))),
            ("blocks", self.rules_json(&a.blocks)),
            ("ownership", ownership),
            ("inventory", self.listed(actor, verb, target).json(self.m)),
            ("own_bounds", self.bounded(actor, verb, target).json(self.m)),
        ])
    }

    /// Everything about one target and verb, for `pudding scope --json`.
    pub fn target_json(&self, verb: Verb, target: Target) -> Json {
        // Rules that matter for some actor.
        let (mut grants, mut blocks) = (BTreeSet::new(), BTreeSet::new());
        let mut actors = vec![];
        for actor in self.actors() {
            let a = self.admission(actor, verb, target);
            for g in &a.gates {
                grants.extend(g.grants.iter().map(|r| (self.gate_path(target, g.item), r.id.clone())));
            }
            blocks.extend(a.blocks.iter().map(|r| r.id.clone()));
            if !a.decision.is_never() {
                actors.push((self.actor_path(actor), actor, a.decision));
            }
        }
        actors.sort_by(|a, b| a.0.cmp(&b.0));
        let gates = self.path_to(target).into_iter().filter(|c| c.access != Access::Open);
        let gate = |c: Crossing| {
            let path = self.gate_path(target, c.item);
            let by = grants.iter().filter(|g| g.0 == path).map(|g| g.1.as_str());
            let mut out = Json::obj([
                ("gate", path.as_str().into()),
                ("access", c.access.word().into()),
                ("grants", Json::arr(by)),
            ]);
            let heirs = actors.iter().filter(|a| self.passes_as_heir(a.1, target, &c)).map(|a| a.0.as_str());
            let heirs: Vec<_> = heirs.collect();
            if !heirs.is_empty() {
                out.set("inherited_by", Json::arr(heirs));
            }
            if let Some(kinds) = &c.kinds {
                out.set("on", Json::arr(kinds.iter().map(|k| self.m.ty(*k).path.as_str())));
            }
            out
        };
        let covers = |i: &&Inventory| {
            self.actors()
                .into_iter()
                .any(|actor| !self.selects(&i.target, &Action::new(actor, verb, target), Frame::default()).is_never())
        };
        let inventories: Vec<_> = self.inventories(verb).filter(covers).map(|i| i.id.as_str()).collect();
        let one = |(_, actor, authority): (String, Actor, Decision)| {
            Json::obj([
                ("actor", self.actor_json(actor)),
                ("authority", authority.json(self.m)),
                (
                    "inventory",
                    if inventories.is_empty() { Json::Null } else { self.listed(actor, verb, target).json(self.m) },
                ),
                ("own_bounds", self.bounded(actor, verb, target).json(self.m)),
            ])
        };
        let gates = Json::arr(gates.map(gate));
        let actors = Json::Array(actors.into_iter().map(one).collect());
        let mut out = Json::obj([
            ("verb", Json::from(verb.keyword())),
            ("target", self.target_path(target).into()),
            ("gates", gates),
        ]);
        out.set("blocks", Json::arr(blocks));
        out.set("inventories", Json::arr(inventories));
        out.set("direct_actors", actors);
        let family = self.introduced_as(verb, target);
        if !family.is_empty() {
            let one = |t: &Target| {
                let who = self.direct_actors(verb, *t);
                let who = who
                    .iter()
                    .map(|d| Json::obj([("actor", self.actor_json(d.actor)), ("authority", d.authority.json(self.m))]));
                Json::obj([("type", self.target_path(*t).into()), ("direct_actors", Json::arr(who))])
            };
            out.set("family", Json::arr(family.iter().map(one)));
        }
        if matches!(target, Target::Relation(r) if self.is_announced(r)) {
            out.set("future", self.future_text(target));
        }
        out
    }

    /// An override has a gate of its own, which goes by its own name.
    pub(super) fn gate_path(&self, t: Target, gate: Item) -> String {
        match (t, gate) {
            (Target::Method(id), Item::Slot(_)) => self.m.method(id).declaration.clone(),
            _ => self.m.item_path(gate).to_string(),
        }
    }

    /// The heirs by which an object of the type can come about as well. Each has gates of its own, so
    /// what holds for the type says nothing about them.
    pub fn introduced_as(&self, verb: Verb, target: Target) -> Vec<Target> {
        let (Verb::Creates, Target::New(t)) = (verb, target) else { return vec![] };
        let all = self.targets(verb).into_iter();
        all.filter(|x| matches!(x, Target::New(x) if *x != t && self.m.is_subtype(*x, t))).collect()
    }

    /// Who may change what an abstract attribute stands for.
    pub fn future_text(&self, t: Target) -> String {
        format!(
            "{} has no tuples of its own. An undeclared heir may realize it with an attribute, which its own actions may then change",
            self.target_path(t)
        )
    }

    /// [`Authority::target_json`] for every verb and target, by verb and path.
    pub fn to_json(&self) -> Json {
        let verbs = [Verb::Changes, Verb::Creates, Verb::Invokes, Verb::Generates];
        let all = verbs.into_iter().flat_map(|v| {
            let mut targets: Vec<_> = self.targets(v).into_iter().map(|t| (self.target_path(t), t)).collect();
            targets.sort();
            targets.into_iter().map(move |(_, t)| (v, t))
        });
        Json::arr(all.map(|(v, t)| self.target_json(v, t)))
    }

    /// The whole relation, refusals included, and what each actor's synchronous tree may do. Only
    /// for comparing versions of the rules: `pudding scope --json` adds it when `PD_ACCESS_DUMP` is set.
    pub fn audit_json(&self) -> Json {
        let verbs = [Verb::Changes, Verb::Creates, Verb::Invokes, Verb::Generates];
        let targets: Vec<(Verb, Target)> = verbs
            .into_iter()
            .flat_map(|v| {
                let mut all = self.targets(v);
                all.sort_by_key(|t| self.target_path(*t));
                all.into_iter().map(move |t| (v, t))
            })
            .collect();
        let mut actors = self.actors();
        actors.sort_by_key(|a| self.actor_path(*a));
        let sorted = |mut lines: Vec<String>| {
            lines.sort();
            Json::arr(lines)
        };
        let places = |all: Vec<Place>| sorted(all.iter().map(|p| self.place_text(p)).collect());
        let one = |a: Actor| {
            let calls = self.calls(a);
            let call = |e: &CallEdge| {
                let args: Vec<String> = e.args.iter().map(|p| self.pin_text(p)).collect();
                format!("{}({})", self.target_path(e.callee), args.join(", "))
            };
            Json::obj([
                ("actor", self.actor_path(a).into()),
                ("actions", Json::arr(targets.iter().map(|(v, t)| self.admission_json(a, *v, *t)))),
                ("calls", sorted(calls.iter().map(call).collect())),
                ("reach", places(self.reach(a))),
                ("tree", places(self.tree(a))),
                ("effects", places(self.effects(a))),
            ])
        };
        Json::arr(actors.into_iter().map(one))
    }

    fn pin_text(&self, p: &Pin) -> String {
        match p {
            Pin::Any => "*".into(),
            Pin::Receiver => "receiver".into(),
            Pin::Result => "result".into(),
            Pin::Is(e) => self.m.expr_text(e),
        }
    }

    fn place_text(&self, p: &Place) -> String {
        let (verb, path) = match p.kind {
            PlaceKind::Relation(r) => ("changes", &self.m.relation(r).path),
            PlaceKind::New(t) => ("creates", &self.m.ty(t).path),
            PlaceKind::Effect(e) => ("generates", &self.m.effect(e).path),
        };
        let args: Vec<String> = p.args.iter().map(|p| self.pin_text(p)).collect();
        format!("{verb} {path}({})", args.join(", "))
    }

    pub fn routes_json(&self, r: &Routes) -> Json {
        let link = |l: &Link| {
            Json::obj([
                ("authority", l.decision.json(self.m)),
                ("required_by", Json::arr(l.required_by.iter().map(String::as_str))),
            ])
        };
        let route = |r: &Route| {
            Json::obj([
                ("actors", Json::arr(r.actors.iter().map(|a| self.actor_json(*a)))),
                ("calls", Json::arr(r.links.iter().map(link))),
                ("action", link(&r.action)),
            ])
        };
        Json::obj([("routes", Json::arr(r.routes.iter().map(route))), ("truncated", r.truncated.into())])
    }
}
