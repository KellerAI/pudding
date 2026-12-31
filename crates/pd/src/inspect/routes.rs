//! `pudding ways --routes`: who can perform an action, directly or through calls.
//!
//! Three things are kept apart for each route: whether policy lets it happen, what the contracts
//! on it say, and whether a bounded history actually takes it.

use super::explain::authority;
use super::*;
use crate::engine::Answer;
use crate::exit::Exit;
use pudding_sema::authority::{Actor, Authority, Decision, Route, Target};
use pudding_verify::explain::{ability, Ability, Performed, Performer, Touch};

/// Calls on a route, and routes, without and with `--all`.
const FEW: (usize, usize) = (1, 24);
const MANY: (usize, usize) = (3, 200);
/// Routes for which a history is looked for.
const WITNESSES: usize = 24;
/// Asked of the engine before routes from outside are folded.
const RAW: usize = 2000;

/// What can be the target of `--routes`, with the verb it is asked about.
fn targets(auth: &Authority) -> Vec<(String, (Verb, Target))> {
    let verbs = [Verb::Generates, Verb::Changes, Verb::Creates, Verb::Invokes];
    let all = verbs.into_iter().flat_map(|v| auth.targets(v).into_iter().map(move |t| (v, t)));
    all.filter(|(_, t)| !matches!(t, Target::Unknown(_))).map(|(v, t)| (auth.target_path(t), (v, t))).collect()
}

pub(super) fn is_target(m: &Model, id: &str) -> bool {
    pick("target", id, targets(&Authority::new(m))).is_ok()
}

struct Contract {
    word: &'static str,
    feasible: Option<bool>,
    detail: Vec<String>,
}

pub(super) fn routes(d: &Design, request: &Request, id: &str) -> Result<Answer, Stop> {
    let m = &d.model;
    let run = run_options(d, request)?;
    let auth = authority(m, &run)?;
    let (verb, target) = pick("effect, stored relation, type or action", id, targets(&auth))?;
    let path = auth.target_path(target);
    let (calls, limit) = if request.options.all { MANY } else { FEW };

    let raw = auth.routes(verb, target, calls + 1, RAW);
    // A route that begins outside only says that its first method may be invoked from there.
    let from_outside = |r: &Route| r.actors.len() > 1 && r.actors[0] == Actor::External;
    let mut all: Vec<&Route> = raw.routes.iter().filter(|r| !from_outside(r) && r.links.len() <= calls).collect();
    let deeper = raw.routes.iter().any(|r| !from_outside(r) && r.links.len() > calls);
    all.sort_by_key(|r| auth.is_hypothetical(r));
    let left = all.len().saturating_sub(limit);
    all.truncate(limit);

    // Policy may let a method invoke itself, and still nothing enters it a second time.
    let itself = match target {
        Target::Method(x) => {
            let same = Actor::Method(x);
            auth.enters_itself(same, target) && !auth.possible(same, verb, target).is_never()
        }
        _ => false,
    };

    let outcome = check(m, &run)?;
    let mut performer = Performer::new(m, &run).map_err(failed)?;
    let mut p = Page(String::new());
    p.line(0, format!("routes to `{} {path}`", verb.keyword()));
    p.line(2, "\"authorized\" is what policy and bounds admit. Only \"witnessed\" shows that an execution does it.");
    let mut list = vec![];
    let mut heading = "";
    for (i, r) in all.iter().enumerate() {
        let title = match (auth.is_hypothetical(r), r.links.is_empty()) {
            (true, _) => "through descendants that nobody has declared",
            (_, true) => "direct",
            (_, false) => "indirect",
        };
        if title != heading {
            p.heading(&title.to_uppercase());
            heading = title;
        }
        let names: Vec<String> = r.actors.iter().map(|a| auth.actor_path(*a)).collect();
        p.line(2, format!("{} -> {} {path}", names.join(" -> "), verb.keyword()));

        let parts: Vec<&Decision> = r.links.iter().map(|l| &l.decision).chain([&r.action.decision]).collect();
        let conditions: Vec<String> = parts.iter().filter(|d| !d.is_always()).map(|d| d.text(m)).collect();
        let authorized = if conditions.is_empty() { "authorized" } else { "authorized under a condition" };
        p.line(
            6,
            format!(
                "{authorized}{}",
                if conditions.is_empty() { String::new() } else { format!(": {}", conditions.join("; ")) }
            ),
        );

        let contract = contract(m, &outcome, r, target);
        let feasible = match contract.feasible {
            Some(true) => "contract-feasible",
            Some(false) => "not contract-feasible",
            None => "contract feasibility undecided",
        };
        p.line(6, format!("{feasible}: {}", contract.detail.join("; ")));

        let performed = match i < WITNESSES {
            true => performer.route(&r.actors, target).map_err(failed)?,
            false => Performed::NotSeen(format!("not searched for: only the first {WITNESSES} routes are")),
        };
        let history = match &performed {
            Performed::Seen(x) => {
                p.line(
                    6,
                    format!(
                        "witnessed: a history of {} step{} does it",
                        x.steps.len(),
                        if x.steps.len() == 1 { "" } else { "s" }
                    ),
                );
                x.steps.iter().for_each(|s| p.line(10, crate::verdicts::action_text(s)));
                Some(shown(m, x, "start"))
            }
            Performed::NotSeen(why) => {
                p.line(6, format!("not witnessed within bounds: {why}"));
                None
            }
        };
        let link = |l: &pudding_sema::authority::Link| {
            Json::obj([("authority", l.decision.json(m)), ("required_by", strings(&l.required_by))])
        };
        let first = match r.actors[0] {
            Actor::Method(x) => auth.possible(Actor::External, Verb::Invokes, Target::Method(x)),
            Actor::Unknown(o) => auth.possible(Actor::External, Verb::Invokes, Target::Unknown(o)),
            Actor::External => Decision::Always,
        };
        list.push(Json::obj([
            ("actors", strings(&names)),
            ("direct", r.links.is_empty().into()),
            ("from_outside", first.json(m)),
            ("authorized", if conditions.is_empty() { "always" } else { "conditionally" }.into()),
            ("calls", Json::Array(r.links.iter().map(link).collect())),
            ("action", link(&r.action)),
            (
                "contract",
                Json::obj([
                    ("action", contract.word.into()),
                    ("feasible", contract.feasible.into()),
                    ("detail", strings(&contract.detail)),
                ]),
            ),
            ("witnessed", history.is_some().into()),
            ("history", history.map_or(Json::Null, |x| x.to_json())),
            ("witness_note", if let Performed::NotSeen(why) = &performed { why.as_str().into() } else { Json::Null }),
        ]));
    }
    if list.is_empty() {
        p.line(0, "");
        let who = if itself { "no other actor" } else { "no actor" };
        p.line(2, format!("none: {who} may do it, given the policies, inventories and bounds in force"));
    }

    let excluded = excluded(d, &auth, verb, target);
    if !excluded.is_empty() {
        p.heading("AUTHORIZED, BUT EXCLUDED BY BOUNDS");
        excluded.iter().for_each(|(who, by, _)| p.line(2, format!("{who}: {by}")));
    }
    let gaps = gaps(&auth, verb, target);
    p.heading("COVERAGE");
    if gaps.is_empty() {
        p.line(2, "no undeclared actor can take part");
    }
    gaps.iter().for_each(|(_, _, text)| p.line(2, text));
    let mut cut = vec!["no actor is listed twice on a route, so repeated calls are left out".to_string()];
    if itself {
        cut.push(format!("{path} is not entered while it runs, so routes through itself are left out"));
    }
    if left > 0 || raw.truncated {
        cut.push(if raw.truncated {
            format!("only the first {limit} routes are shown; the enumeration stopped at {RAW}")
        } else {
            format!("{left} more routes of this length are not shown")
        });
    }
    if deeper {
        cut.push(format!(
            "routes with more than {calls} call{} exist{}",
            if calls == 1 { "" } else { "s" },
            if request.options.all { "" } else { "; see `--all`" }
        ));
    }
    cut.iter().for_each(|c| p.line(2, c));
    // Without repetition the longest route has every actor once.
    let complete = left == 0 && !raw.truncated && !deeper;

    let result = Json::obj([
        ("id", path.as_str().into()),
        ("mode", "routes".into()),
        ("verb", verb.keyword().into()),
        ("routes", Json::Array(list)),
        (
            "excluded",
            Json::Array(
                excluded
                    .iter()
                    .map(|(who, by, ids)| {
                        Json::obj([
                            ("actor", who.as_str().into()),
                            ("reason", by.as_str().into()),
                            ("by", strings(ids)),
                        ])
                    })
                    .collect(),
            ),
        ),
        (
            "gaps",
            Json::Array(
                gaps.iter()
                    .map(|(kind, what, text)| {
                        Json::obj([
                            ("kind", (*kind).into()),
                            ("of", what.as_str().into()),
                            ("text", text.as_str().into()),
                        ])
                    })
                    .collect(),
            ),
        ),
        ("complete", complete.into()),
        ("incomplete", strings(&cut)),
    ]);
    Ok(Answer { exit: Exit::Pass, text: p.0, result })
}

/// What the contracts on a route say about it.
fn contract(m: &Model, o: &Outcome, r: &Route, target: Target) -> Contract {
    let mut out = Contract { word: "allowed", feasible: Some(true), detail: vec![] };
    let owed: Vec<&str> =
        r.links.iter().chain([&r.action]).flat_map(|l| l.required_by.iter().map(String::as_str)).collect();
    if r.links.iter().chain([&r.action]).all(|l| !l.required_by.is_empty()) {
        out.word = "required";
        out.detail.push(format!("required by {}", owed.join(", ")));
    } else if owed.is_empty() {
        let about = promises(m, *r.actors.last().expect("a route has an actor"), target);
        let more =
            if about.is_empty() { String::new() } else { format!("; {} says something about it", about.join(", ")) };
        out.detail.push(format!("no required call or delivery covers it, and nothing excludes it{more}"));
    } else {
        out.detail.push(format!("{} requires part of it, and nothing excludes the rest", owed.join(", ")));
    }
    for a in &r.actors {
        let x = match a {
            Actor::Method(x) => m.method(*x),
            Actor::Unknown(o) => {
                out.detail.push(format!("undeclared actions of {} have no contract", m.owner(*o).path));
                continue;
            }
            Actor::External => {
                out.detail.push("external actors have no contract".into());
                continue;
            }
        };
        match ability(o, x) {
            Ability::Feasible if o.unbounded.contains(&x.path) => {}
            Ability::Feasible => {
                let within =
                    o.feasibility_bound.map_or(String::new(), |n| format!(", with up to {n} objects per type"));
                out.detail.push(format!("that {} can finish was searched, not proved{within}", x.path));
            }
            Ability::Stuck => {
                out.feasible = Some(false);
                out.detail.push(format!("{} has a reachable input that it cannot finish", x.path));
            }
            Ability::Conflicted(why) => {
                out.feasible = Some(false);
                out.detail.push(format!("{} cannot keep its contract: {why}", x.path));
            }
            Ability::NeverSucceeds => {
                out.feasible = Some(false);
                out.detail.push(format!("{} can never succeed", x.path));
            }
            Ability::Undecided(why) => {
                out.feasible = out.feasible.filter(|f| !*f);
                out.detail.push(format!("not decided for {why}"));
            }
        }
    }
    out
}

/// Promises of an actor that speak about a relation.
fn promises(m: &Model, a: Actor, target: Target) -> Vec<&str> {
    let (Actor::Method(x), Target::Relation(r)) = (a, target) else { return vec![] };
    let about = |e: &Expr| Touch::formula(m, e).relations.contains(&r);
    m.method(x).contract.ensures.iter().filter(|c| about(&c.body)).map(|c| c.id.as_str()).collect()
}

/// Actors with authority that an inventory or their own clauses rule out: name, reason and ids.
fn excluded(d: &Design, auth: &Authority, verb: Verb, target: Target) -> Vec<(String, String, Vec<String>)> {
    let m = &d.model;
    let json = auth.target_json(verb, target);
    let inventories: Vec<String> = json
        .get("inventories")
        .and_then(Json::as_array)
        .unwrap_or_default()
        .iter()
        .filter_map(Json::as_str)
        .map(String::from)
        .collect();
    let mut out = vec![];
    for a in auth.direct_actors(verb, target).iter().filter(|a| a.inventory.is_never() || a.own_bounds.is_never()) {
        let (mut why, mut ids) = (vec![], vec![]);
        if a.inventory.is_never() {
            why.push(format!("not listed by {}", inventories.join(", ")));
            ids.extend(inventories.iter().cloned());
        }
        if let (true, Actor::Method(x)) = (a.own_bounds.is_never(), a.actor) {
            let own: Vec<String> = m.method(x).contract.bounds.iter().map(|c| c.id.clone()).collect();
            why.push(format!("ruled out by {}", own.join(", ")));
            ids.extend(own);
        }
        let owes = promises(m, a.actor, target);
        let more = if owes.is_empty() {
            String::new()
        } else {
            format!(", although {} promises something about it", owes.join(", "))
        };
        out.push((
            auth.actor_path(a.actor),
            format!("its authority is intact, but it is {}{more}", why.join(" and ")),
            ids,
        ));
    }
    out
}

/// Who may take part without being declared: kind, of what, and a sentence.
fn gaps(auth: &Authority, verb: Verb, target: Target) -> Vec<(&'static str, String, String)> {
    let m = auth.model();
    let mut out = vec![];
    for a in auth.actors() {
        let direct = !auth.possible(a, verb, target).is_never();
        match a {
            Actor::Unknown(o) => {
                let path = &m.owner(o).path;
                let how = if direct {
                    "may do it directly"
                } else {
                    "may not do it directly, but may call whoever does if policy admits that"
                };
                out.push((
                    "unsealed-owner",
                    path.clone(),
                    format!("the actions of {path} are not sealed: undeclared ones {how}"),
                ));
            }
            Actor::External if direct => {
                out.push(("external", String::new(), "external actors may do it directly".into()))
            }
            _ => {}
        }
    }
    for t in m
        .types
        .iter()
        .filter(|t| auth.has_unknown_descendants(t.id) && m.entity(t.id).is_some_and(|e| e.is_abstract || !e.is_finite))
    {
        // Undeclared descendants of a concrete type matter where it can be specialized.
        out.push(("unknown-descendants", t.path.clone(), format!("{} may have undeclared descendants", t.path)));
    }
    out
}
