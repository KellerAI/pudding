//! `pudding explain`: from a requirement through definitions, contracts, permissions and closure to its
//! supports, or to the step of the argument that fails.

use super::*;
use crate::engine::{design, Answer};
use crate::exit::Exit;
use crate::render;
use pudding_sema::authority::{Authority, Target};
use pudding_verify::explain::{ability, supports, Ability, Limits, Support, Touch};
use std::collections::BTreeSet;

const GROUPS: &[&str] = &["guarantees", "contracts", "frames", "policies", "inventories", "seals", "role bindings"];

pub(crate) fn explain(request: &Request) -> Result<Answer, Stop> {
    let d = design(request)?;
    let run = run_options(&d, request)?;
    let id = asked(&d, request)?;
    let (text, result) = match targeted(request, &id, resolve(&d.model, &id))? {
        Subject::Goal(id) => goal(&d, request, &run, &id)?,
        Subject::Premise(id) => premise(&d, request, &run, &id)?,
        Subject::Method(id) => method(&d, &run, &id)?,
    };
    Ok(Answer { exit: Exit::Pass, text, result })
}

/// The status of the evidence for a declaration, for people and in a word.
fn evidence_of(r: &Report, id: &str) -> (String, String) {
    let own: Vec<_> = r.evidence.items.iter().filter(|i| i.id == id).collect();
    if own.is_empty() {
        let gap = r.evidence.gaps.iter().find(|g| g.id == id).and_then(|g| g.detail.clone());
        return ("missing".into(), gap.unwrap_or_else(|| "no evidence supplied".into()));
    }
    // One bad check is what a reader has to know about.
    let worst = own.iter().find(|i| i.status != report::EvidenceStatus::Passed).unwrap_or(&own[0]);
    let detail = worst.detail.as_ref().map_or(String::new(), |d| format!(": {d}"));
    (worst.status.name().into(), format!("{}{detail}", worst.annotation))
}

fn goal(d: &Design, request: &Request, run: &verify::Options, id: &str) -> Result<(String, Json), Stop> {
    let m = &d.model;
    let run = verify::Options { claim: Some(id.into()), ..run.clone() };
    let outcome = check(m, &run)?;
    let found = results(m, &outcome, id);
    let r = full_report(d, request, &outcome, id);
    if found.is_empty() {
        let why = format!("{id} has no meaning in this mode: it is about steps or starts, and a snapshot has none");
        return Ok((why.clone() + "\n", Json::obj([("id", id.into()), ("verdict", Json::Null), ("note", why.into())])));
    }
    let mut p = Page(String::new());
    let mut copies = vec![];
    for c in &found {
        title(&mut p, r.claims.iter().find(|x| x.id == c.id).expect("the report has every claim"));
        copies.push(r.claims.iter().find(|x| x.id == c.id).expect("the report has every claim").to_json());
    }
    let mut json = Json::obj([("id", id.into()), ("kind", "goal".into()), ("claims", Json::Array(copies))]);

    let (reach, listed) = definitions(d, &mut p, id);
    json.set("definitions", listed);
    json.set("permissions", if run.world.is_some() { Json::Null } else { permissions(d, &mut p, &run, &reach)? });

    let proved = found.iter().all(|c| is_satisfied(c));
    if proved {
        p.heading("WHY IT HOLDS");
        for j in found.iter().flat_map(|c| &c.judgments) {
            p.line(2, format!("{}: {}", j.name, j.check.detail.as_deref().unwrap_or("passed")));
        }
        let limits = Limits { runs: 80, time: std::time::Duration::from_secs(60), ..Limits::default() };
        let minimal = supports(m, &run, id, Some(&outcome), false, limits).map_err(failed)?;
        let one = minimal.and_then(|s| s.found.into_iter().next());
        let used: BTreeSet<String> =
            found.iter().flat_map(|c| &c.supports).map(|s| element_id(m, s).to_string()).collect();
        let one = one.unwrap_or(Support { ids: used.into_iter().collect(), unsure: vec![], cut: true });
        json.set("supports", supported(d, &mut p, &r, &one, &reach));
        let vacuous = found.iter().find_map(|c| c.vacuity).filter(|v| *v != verify::Vacuity::Applies);
        if let Some(v) = vacuous {
            let text = match v {
                verify::Vacuity::Vacuous => "it never applies to anything, so it says nothing",
                _ => "no world was found in which it applies, so it may say nothing",
            };
            p.line(2, format!("caution: {text}"));
        }
        json.set("failure", Json::Null);
    } else {
        json.set("supports", Json::Null);
        let bad = found.iter().find(|c| !is_satisfied(c)).expect("some copy is not proved");
        json.set("failure", failure(m, &mut p, bad));
        p.line(0, "");
        p.line(0, format!("For the decisions that bear on this, see `pudding why-not {id}`."));
    }
    let needs: BTreeSet<&String> = found.iter().flat_map(|c| c.dependencies.iter().chain(&c.unestablished)).collect();
    if !needs.is_empty() {
        p.heading("OTHER CLAIMS IT NEEDS");
        for n in &needs {
            let open = found.iter().any(|c| c.unestablished.contains(n));
            p.line(2, format!("{n}: {}", if open { "not established" } else { "established" }));
        }
    }
    let need = |n: &&String| {
        Json::obj([
            ("id", n.as_str().into()),
            ("established", (!found.iter().any(|c| c.unestablished.contains(n))).into()),
        ])
    };
    json.set("needs", Json::Array(needs.iter().map(need).collect()));
    let (status, detail) = evidence_of(&r, id);
    p.heading("EVIDENCE FOR THE CLAIM ITSELF");
    p.line(2, format!("{status}: {detail}"));
    json.set("evidence", Json::obj([("status", status.into()), ("detail", detail.into())]));
    Ok((p.0, json))
}

/// Definitions that the claim reads, each with what reads it.
fn definitions(d: &Design, p: &mut Page, id: &str) -> (Touch, Json) {
    let m = &d.model;
    let mut reach = Touch::default();
    let mut own: Vec<&Expr> = vec![];
    for c in m.claims_named(id) {
        reach = merge(reach, Touch::claim(m, c));
        own.push(&c.formula);
    }
    for c in m.methods.iter().flat_map(|x| &x.contract.requires).filter(|c| c.id == id) {
        reach = merge(reach, Touch::formula(m, &c.body));
        own.push(&c.body);
    }
    // What a formula reads itself, without following definitions.
    let reads = |bodies: &[&Expr], r: Option<RelId>, g: Option<GivenId>| {
        let mut hit = false;
        bodies.iter().for_each(|e| {
            e.walk(&mut |e| match &e.kind {
                ExprKind::Read(x, _) => hit |= r.is_some_and(|r| r == *x || realizes(m, r, *x)),
                ExprKind::Given(x, _) => hit |= g == Some(*x),
                _ => {}
            })
        });
        hit
    };
    let cases = |r: &Relation| -> Vec<&Expr> {
        match &m.relation(r.id).definition {
            Definition::Derived(cases) => cases.iter().map(|c| &c.body).collect(),
            _ => vec![],
        }
    };
    let readers = |r: Option<RelId>, g: Option<GivenId>| -> Vec<String> {
        let mut by = vec![];
        if reads(&own, r, g) {
            by.push(id.to_string());
        }
        by.extend(
            reach.relations.iter().map(|x| m.relation(*x)).filter(|x| reads(&cases(x), r, g)).map(|x| x.path.clone()),
        );
        let filters = |x: &GivenId| m.given(*x).cases.iter().map(|c| &c.filter).collect::<Vec<_>>();
        by.extend(reach.givens.iter().filter(|x| reads(&filters(x), r, g)).map(|x| m.given(*x).path.clone()));
        by
    };
    let mut rows = vec![];
    for g in &reach.givens {
        let g = m.given(*g);
        let text = g.cases.first().map(|c| m.expr_text(&c.filter)).unwrap_or_default();
        rows.push((g.path.clone(), "given", format!("where {text}"), readers(None, Some(g.id)), g.span));
    }
    for r in &reach.relations {
        let r = m.relation(*r);
        let kind = match r.kind {
            RelationKind::Attribute => "attribute",
            RelationKind::State => "state",
            RelationKind::View => "given",
        };
        let text = match &r.definition {
            Definition::Primitive(Some(text)) => format!("stored: \"{text}\""),
            Definition::Primitive(None) => "stored".into(),
            Definition::Abstract => "abstract; undeclared realizations are unknown".into(),
            Definition::Derived(cases) => format!(
                "defined as {}",
                cases.iter().map(|c| m.expr_text(&c.body)).collect::<Vec<_>>().join("; or as ")
            ),
        };
        rows.push((r.path.clone(), kind, text, readers(Some(r.id), None), r.span));
    }
    for e in &reach.effects {
        let e = m.effect(*e);
        rows.push((e.path.clone(), "effect", "external".into(), vec![id.to_string()], e.span));
    }
    if !rows.is_empty() {
        p.heading("WHAT IT IS ABOUT");
    }
    let mut out = vec![];
    for (path, kind, text, by, span) in rows {
        p.line(2, format!("{path} [{kind}]{}", place(d, span)));
        p.line(6, &text);
        let through: Vec<String> = by.iter().filter(|b| *b != id).cloned().collect();
        p.list(6, "read by", &through);
        out.push(Json::obj([
            ("id", path.into()),
            ("kind", kind.into()),
            ("text", text.into()),
            ("read_by", strings(&by)),
            ("span", d.set.locate(span).to_json()),
        ]));
    }
    (reach, Json::Array(out))
}

fn realizes(m: &Model, by: RelId, slot: RelId) -> bool {
    m.types.iter().filter_map(|t| m.entity(t.id)).any(|t| t.realizations.contains(&(slot, by)))
}

fn merge(mut a: Touch, b: Touch) -> Touch {
    a.relations.extend(b.relations);
    a.givens.extend(b.givens);
    a.types.extend(b.types);
    a.effects.extend(b.effects);
    a.methods.extend(b.methods);
    a
}

/// Actions that can change what the claim is about.
pub(super) fn actions(auth: &Authority, reach: &Touch) -> Vec<(Verb, Target)> {
    let m = auth.model();
    let mut out: Vec<(Verb, Target)> = reach
        .relations
        .iter()
        .filter(|r| auth.is_changeable(**r))
        .map(|r| (Verb::Changes, Target::Relation(*r)))
        .collect();
    let made = auth
        .targets(Verb::Creates)
        .into_iter()
        .filter(|t| matches!(t, Target::New(t) if reach.types.iter().any(|x| m.is_subtype(*t, *x))));
    out.extend(made.map(|t| (Verb::Creates, t)));
    out.extend(reach.effects.iter().map(|e| (Verb::Generates, Target::Effect(*e))));
    out
}

fn permissions(d: &Design, p: &mut Page, run: &verify::Options, reach: &Touch) -> Result<Json, Stop> {
    let auth = authority(&d.model, run)?;
    let all = actions(&auth, reach);
    if !all.is_empty() {
        p.heading("WHO MAY CHANGE THAT DIRECTLY");
    }
    let mut out = vec![];
    for (verb, t) in all {
        p.line(2, format!("{} {}: {}", verb.keyword(), auth.target_path(t), super::scope::actors(&auth, verb, t)));
        let json = auth.target_json(verb, t);
        for key in ["blocks", "inventories"] {
            let ids: Vec<String> = json
                .get(key)
                .and_then(Json::as_array)
                .unwrap_or_default()
                .iter()
                .filter_map(Json::as_str)
                .map(String::from)
                .collect();
            p.list(6, key, &ids);
        }
        out.push(json);
    }
    Ok(Json::Array(out))
}

/// The policies of a run, with the same things withdrawn.
pub(super) fn authority<'m>(m: &'m Model, run: &verify::Options) -> Result<Authority<'m>, Stop> {
    let without = verify::explain::explicit(m, run).map_err(failed)?.without;
    Ok(Authority::with(
        m,
        pudding_sema::authority::Options {
            open_inventories: false,
            without: without.into_iter().collect(),
            ..Default::default()
        },
    ))
}

/// The supports of a proof by kind.
fn supported(d: &Design, p: &mut Page, r: &Report, one: &Support, reach: &Touch) -> Json {
    let m = &d.model;
    let all: Vec<Element> = elements(m).into_iter().filter(|e| one.ids.contains(&e.id)).collect();
    let note = if one.is_minimal() {
        "Each is needed: without any one of them there is a counterexample. Another proof may use others; see `pudding ways`.".to_string()
    } else if one.cut {
        "A limit was reached before every one of them was tried without.".into()
    } else {
        format!("Without {} no proof was found, but no counterexample either.", one.unsure.join(", "))
    };
    p.heading("WHAT IT RESTS ON");
    p.line(2, if all.is_empty() { "nothing beyond the declarations" } else { note.as_str() });
    let mut json = Json::obj([("minimal", one.is_minimal().into()), ("unsure", strings(&one.unsure))]);
    for group in GROUPS {
        let own: Vec<&Element> = all.iter().filter(|e| e.sort.group() == *group).collect();
        if !own.is_empty() {
            p.line(2, group);
        }
        let mut out = vec![];
        for e in own {
            let (status, detail) = evidence_of(r, &e.id);
            let touch = Touch::element(m, &e.id);
            let mut on: Vec<&str> =
                touch.relations.intersection(&reach.relations).map(|r| m.relation(*r).path.as_str()).collect();
            on.extend(
                touch
                    .types
                    .iter()
                    .filter(|t| reach.types.iter().any(|x| m.is_subtype(**t, *x)))
                    .map(|t| m.ty(*t).path.as_str()),
            );
            on.extend(touch.effects.intersection(&reach.effects).map(|e| m.effect(*e).path.as_str()));
            p.line(4, format!("{} [{}]{}", e.id, e.sort.word(), place(d, e.span)));
            p.line(8, &e.text);
            if let Some(why) = &e.assumption {
                p.line(8, format!("ASSUMPTION: {why}"));
            }
            p.line(8, format!("evidence {status}: {detail}"));
            let mut j = element_json(d, e);
            j.set("bears_on", strings(&on));
            j.set("evidence", Json::obj([("status", status.into()), ("detail", detail.into())]));
            out.push(j);
        }
        json.set(*group, Json::Array(out));
    }
    json
}

/// The judgment that failed and what is known about it.
pub(super) fn failure(m: &Model, p: &mut Page, c: &ClaimResult) -> Json {
    let trouble = Trouble::of(c).expect("not proved");
    p.heading("WHY IT IS NOT ESTABLISHED");
    p.line(2, trouble.text());
    let judgment = failing(c);
    if let Some(j) = judgment {
        p.line(2, format!("failing judgment \"{}\": {}", j.name, j.check.detail.as_deref().unwrap_or("no detail")));
    }
    if let Some(l) = &c.limitation {
        p.line(2, format!("limitation {}: {}", l.code.code(), l.text));
    }
    let label = if trouble == Trouble::ObservedViolation { "snapshot" } else { "start" };
    let real = c.counterexample().map(|x| shown(m, x, label));
    if let Some(x) = &real {
        render::counterexample(p, x);
    }
    let near =
        c.unreached.as_ref().map(|x| shown(m, x, if c.kind == verify::Kind::Method { "entry" } else { "before" }));
    if let Some(x) = &near {
        let what = if c.kind == verify::Kind::Method {
            "the input that cannot be finished:"
        } else {
            "NOT KNOWN TO BE REACHABLE. The proof fails on this step:"
        };
        p.line(2, what);
        render::counterexample(p, x);
    }
    let action =
        c.counterexample().or(c.unreached.as_ref()).and_then(|x| x.steps.last()).map(crate::verdicts::action_text);
    Json::obj([
        ("class", trouble.code().into()),
        ("text", trouble.text().into()),
        (
            "judgment",
            judgment.map_or(Json::Null, |j| {
                Json::obj([("name", j.name.as_str().into()), ("detail", j.check.detail.clone().into())])
            }),
        ),
        (
            "limitation",
            c.limitation
                .as_ref()
                .map_or(Json::Null, |l| Json::obj([("code", l.code.code().into()), ("text", l.text.as_str().into())])),
        ),
        ("action", action.into()),
        ("counterexample", real.map_or(Json::Null, |x| x.to_json())),
        ("unreached", near.map_or(Json::Null, |x| x.to_json())),
    ])
}

/// A declaration that proofs rest on: which ones do.
fn premise(d: &Design, request: &Request, run: &verify::Options, id: &str) -> Result<(String, Json), Stop> {
    let m = &d.model;
    let e = elements(m).into_iter().find(|e| e.id == id).expect("a known element");
    let outcome = check(m, run)?;
    let r = full_report(d, request, &outcome, id);
    let users: Vec<String> = outcome
        .claims
        .iter()
        .filter(|c| c.supports.iter().any(|s| element_id(m, s) == id))
        .map(|c| c.id.clone())
        .collect();
    let (status, detail) = evidence_of(&r, id);
    let mut p = Page(String::new());
    p.line(0, format!("{id} [{}]{}", e.sort.word(), place(d, e.span)));
    p.line(2, &e.text);
    if let Some(why) = &e.assumption {
        p.line(2, format!("ASSUMPTION: {why}"));
    }
    p.line(2, "It is part of the model. Nothing about it is proved.");
    p.list(2, "used in the proofs found for", &users);
    if users.is_empty() {
        p.line(2, "no proof that was found uses it");
    }
    p.line(2, format!("evidence {status}: {detail}"));
    let mut json = element_json(d, &e);
    json.set("premise", true);
    json.set("used_by", strings(&users));
    json.set("evidence", Json::obj([("status", status.into()), ("detail", detail.into())]));
    Ok((p.0, json))
}

/// Whether a method can keep its contract.
fn method(d: &Design, run: &verify::Options, id: &str) -> Result<(String, Json), Stop> {
    let m = &d.model;
    let x = m.methods.iter().find(|x| x.path == id).expect("a known action");
    let outcome = check(m, run)?;
    let mut p = Page(String::new());
    p.line(0, format!("{} [action]{}", m.signature(x), place(d, x.span)));
    let k = &x.contract;
    let own: BTreeSet<&str> = (k.accepts.iter().map(|c| &c.id))
        .chain(k.rejects.iter().map(|c| &c.id))
        .chain(k.ensures.iter().map(|c| &c.id))
        .chain(k.returns.iter().map(|c| &c.id))
        .chain(k.frames.iter().map(|c| &c.id))
        .chain(k.calls.iter().map(|c| &c.id))
        .chain(k.emissions.iter().map(|c| &c.id))
        .chain(k.bounds.iter().map(|c| &c.id))
        .chain(k.restrictions.iter().map(|c| &c.id))
        .chain(k.policies.iter().map(|c| &c.id))
        .map(String::as_str)
        .collect();
    let contract: Vec<Element> = elements(m).into_iter().filter(|e| own.contains(e.id.as_str())).collect();
    contract.iter().for_each(|e| p.line(2, format!("{}: {}", e.id, e.text)));
    let proved = outcome.unbounded.contains(&x.path);
    let able = ability(&outcome, x);
    let bound = (able == Ability::Feasible && !proved).then(|| run.room_before());
    let (status, detail) = match able {
        Ability::Feasible => {
            let how = match bound {
                None => ": proved for any number of objects".into(),
                Some(n) => format!(", with up to {n} objects per type before (a bounded search, not a proof)"),
            };
            ("feasible", format!("it has a legal outcome for every input{how}"))
        }
        Ability::Stuck => ("stuck", "a reachable input leaves it without a legal outcome".into()),
        Ability::Conflicted(why) => ("conflicted", why),
        Ability::NeverSucceeds => ("never-succeeds", "it can never succeed".into()),
        Ability::Undecided(why) => ("undecided", why),
    };
    p.line(0, "");
    p.line(0, format!("{}: {detail}", status.replace('-', " ")));
    let mut json = Json::obj([
        ("id", id.into()),
        ("kind", "action".into()),
        ("contract", Json::Array(contract.iter().map(|e| element_json(d, e)).collect())),
    ]);
    json.set(
        "feasibility",
        Json::obj([
            ("status", status.into()),
            ("detail", detail.into()),
            ("bound", bound.map_or(Json::Null, |n| n.into())),
        ]),
    );
    let conflict = outcome.claims.iter().find(|c| c.id == id && c.kind == verify::Kind::Method);
    json.set("failure", conflict.map_or(Json::Null, |c| failure(m, &mut p, c)));
    json.set("span", d.set.locate(x.span).to_json());
    Ok((p.0, json))
}
