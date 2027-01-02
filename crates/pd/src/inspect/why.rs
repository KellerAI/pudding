//! `pudding why-not`: why a claim is not established, which decisions bear on that, and which changes
//! would repair it.
//!
//! A change counts as a *verified remedy* only after the whole design was checked again with it.
//! Everything else is a suggestion and says so. Assuming the goal is never a remedy.

use super::explain::{actions, authority, failure};
use super::*;
use crate::engine::{design, Answer};
use crate::exit::Exit;
use pudding_sema::authority::{Actor, Authority, Target};
use pudding_verify::explain::{explicit, focus, mentioned, Focus, Performer, Sort, Touch};
use std::collections::BTreeSet;

/// Changes tried together.
const TOGETHER: usize = 3;
/// Sets of changes tried.
const TRIES: usize = 60;
/// Candidates taken when none are named.
const DEFAULTS: usize = 6;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Act {
    /// It is in the source and withdrawn for this run.
    Restore,
    Withdraw,
}

impl Act {
    fn word(self) -> &'static str {
        match self {
            Act::Restore => "restore",
            Act::Withdraw => "withdraw",
        }
    }
}

struct Candidate {
    element: Element,
    act: Act,
}

/// What a set of changes does.
struct Trial {
    changes: Vec<usize>,
    proves: bool,
    /// Why it is no remedy although the claim is proved, or what became of the claim.
    problems: Vec<String>,
    checked: Vec<(&'static str, bool, String)>,
}

impl Trial {
    fn is_remedy(&self) -> bool {
        self.proves && self.problems.is_empty()
    }
}

pub(crate) fn why_not(request: &Request) -> Result<Answer, Stop> {
    let d = design(request)?;
    let m = &d.model;
    let id = asked(&d, request)?;
    let (id, is_method) = match targeted(request, &id, resolve(m, &id))? {
        Subject::Goal(id) => (id, false),
        Subject::Method(id) => (id, true),
        Subject::Premise(id) => {
            return Err(Stop::Environment(format!(
                "`{id}` is a premise of the model, not something to prove; see `pudding explain {id}`"
            )))
        }
    };
    // Everything withdrawn is named from here on, so that it can be restored one by one.
    let asked_for = run_options(&d, request)?;
    let run = explicit(m, &asked_for).map_err(failed)?;
    let candidates = named(m, &run, &id, &request.options.candidates)?;
    let outcome = check(m, &run)?;
    let found = results(m, &outcome, &id);
    let bad = found.iter().copied().find(|c| !is_satisfied(c));

    let mut p = Page(String::new());
    let mut json = Json::obj([("id", id.as_str().into()), ("withdrawn", strings(&run.without))]);
    // What `--no-assumptions` refuses though it holds without the marked restrictions. Nothing that could be
    // restored would help.
    let strict = if bad.is_none() && asked_for.no_assumptions { Some(check(m, &asked_for)?) } else { None };
    let refused = strict.as_ref().and_then(|o| results(m, o, &id).into_iter().find(|c| !is_satisfied(c)));
    if let Some(bad) = refused {
        let claim = crate::verdicts::claim(m, &d.set, bad, "start");
        title(&mut p, &claim);
        json.set("claim", claim.to_json());
        json.set("failure", failure(m, &mut p, bad));
        let why = "--no-assumptions refuses it, and withdraws nothing whose return would help";
        p.line(2, why);
        json.set("note", why);
        for key in ["relevant", "candidates", "trials", "suggestions"] {
            json.set(key, Json::Array(vec![]));
        }
        return Ok(Answer { exit: Exit::Pass, text: p.0, result: json });
    }
    let Some(bad) = bad else {
        let why = match (found.is_empty(), is_method) {
            (false, _) => format!("{id} is satisfied, so there is nothing to explain. See `pudding explain {id}`."),
            (true, true) => {
                format!(
                    "no conflict was found in {id}. See `pudding explain {id}` for whether its feasibility is decided."
                )
            }
            (true, false) => format!("{id} has no meaning in this mode."),
        };
        p.line(0, &why);
        json.set(
            "claim",
            found.first().map_or(Json::Null, |c| crate::verdicts::claim(m, &d.set, c, "start").to_json()),
        );
        json.set("failure", Json::Null);
        json.set("note", why);
        for key in ["relevant", "candidates", "trials", "suggestions"] {
            json.set(key, Json::Array(vec![]));
        }
        return Ok(Answer { exit: Exit::Pass, text: p.0, result: json });
    };
    let claim = crate::verdicts::claim(m, &d.set, bad, "start");
    title(&mut p, &claim);
    json.set("claim", claim.to_json());
    json.set("failure", failure(m, &mut p, bad));
    if !bad.unestablished.is_empty() {
        p.list(2, "it needs these first", &bad.unestablished);
    }

    let auth = authority(m, &run)?;
    let reach = subject(m, &id);
    let seen = look(m, bad);
    json.set("action", focus_json(&auth, &seen));
    let relevant = relevant(m, &auth, &run, &reach, &seen, is_method);
    p.heading("DECISIONS THAT BEAR ON THIS");
    if relevant.is_empty() {
        p.line(2, "none: nothing in the design speaks about it");
    }
    let mut list = vec![];
    for (e, on, why) in &relevant {
        p.line(2, format!("{} [{}]{}{}", e.id, e.sort.word(), if *on { "" } else { " WITHDRAWN" }, place(&d, e.span)));
        p.line(6, &e.text);
        p.line(6, format!("-> {why}"));
        let mut j = element_json(&d, e);
        j.set("in_force", *on);
        j.set("why", why.as_str());
        list.push(j);
    }
    json.set("relevant", Json::Array(list));

    let by_default = candidates.is_empty();
    let (candidates, left) = if by_default { defaults(&relevant, is_method) } else { (candidates, 0) };
    let trials = if run.world.is_some() { vec![] } else { attempt(m, &run, &id, &outcome, &candidates)? };
    present(&d, &mut p, &mut json, &candidates, &trials, by_default);
    if left > 0 {
        p.line(2, format!("{left} more could be tried; name them with --candidates."));
    }
    json.set("candidates_left", left);

    let ideas = ideas(&auth, bad, &seen, &reach);
    p.heading("SUGGESTIONS (not tested)");
    if ideas.is_empty() {
        p.line(2, "none");
    }
    ideas.iter().for_each(|s| p.line(2, format!("- {s}")));
    json.set(
        "suggestions",
        Json::Array(ideas.iter().map(|s| Json::obj([("text", s.as_str().into()), ("tested", false.into())])).collect()),
    );
    Ok(Answer { exit: Exit::Pass, text: p.0, result: json })
}

/// What the claim is about, or what the method promises.
fn subject(m: &Model, id: &str) -> Touch {
    let mut out = Touch::default();
    let mut add = |t: Touch| {
        out.relations.extend(t.relations);
        out.types.extend(t.types);
        out.effects.extend(t.effects);
        out.methods.extend(t.methods);
    };
    m.claims_named(id).for_each(|c| add(Touch::claim(m, c)));
    let clauses = |x: &Method| {
        x.contract.requires.iter().filter(|c| c.id == id).map(|c| Touch::formula(m, &c.body)).collect::<Vec<_>>()
    };
    m.methods.iter().flat_map(clauses).for_each(&mut add);
    for x in m.methods.iter().filter(|x| x.path == id) {
        x.contract.ensures.iter().for_each(|c| add(Touch::formula(m, &c.body)));
    }
    out
}

/// The failing action, from a history or, without one, from what the verifier says.
fn look(m: &Model, c: &ClaimResult) -> Focus {
    if c.kind == verify::Kind::Method {
        let own = m.methods.iter().find(|x| x.path == c.id).map(|x| Actor::Method(x.id));
        return Focus { actors: own.into_iter().collect(), ..Focus::default() };
    }
    match c.counterexample().or(c.unreached.as_ref()) {
        Some(x) => focus(m, x),
        None => {
            let text = c.limitation.as_ref().map_or("", |l| l.text.as_str());
            // Only what may break it. The rest says what was not tried.
            Focus {
                actors: mentioned(m, text.split(" may break it").next().filter(|t| t.len() < text.len()).unwrap_or("")),
                ..Focus::default()
            }
        }
    }
}

fn focus_json(auth: &Authority, f: &Focus) -> Json {
    let m = auth.model();
    Json::obj([
        ("actors", strings(f.actors.iter().map(|a| auth.actor_path(*a)))),
        ("changes", strings(f.written.iter().map(|r| &m.relation(*r).path))),
        ("introduces", strings(f.born.iter().map(|t| &m.ty(*t).path))),
    ])
}

/// Elements that speak about the failing action, whether they are in force, and in what way.
fn relevant(
    m: &Model,
    auth: &Authority,
    run: &verify::Options,
    reach: &Touch,
    seen: &Focus,
    is_method: bool,
) -> Vec<(Element, bool, String)> {
    let at_start = seen.actors.is_empty() && seen.written.is_empty() && seen.born.is_empty();
    let mut about = Touch {
        relations: seen.written.iter().copied().collect(),
        types: seen.born.iter().copied().collect(),
        ..Touch::default()
    };
    if about == Touch::default() {
        about = reach.clone();
        about.givens.clear();
    }
    let acting: Vec<&Method> =
        seen.actors.iter().filter_map(|a| if let Actor::Method(x) = a { Some(m.method(*x)) } else { None }).collect();
    let doing = seen.actors.last().map(|a| auth.actor_path(*a)).unwrap_or_default();
    // Rules that decide whether the actors may do it.
    let mut deciding: BTreeSet<String> = BTreeSet::new();
    let shown = |t: &Touch| {
        let relations = t.relations.intersection(&about.relations).map(|r| m.relation(*r).path.as_str());
        let types = t.types.intersection(&about.types).map(|t| m.ty(*t).path.as_str());
        relations.chain(types).collect::<Vec<_>>().join(", ")
    };
    for (verb, t) in actions(auth, &about) {
        for a in &seen.actors {
            let x = auth.admission(*a, verb, t);
            let grants = x.gates.iter().flat_map(|g| &g.grants);
            deciding.extend(grants.chain(&x.blocks).map(|r| r.id.clone()));
        }
    }
    let mut out = vec![];
    for e in elements(m) {
        let on = !run.without.contains(&e.id);
        let touch = Touch::element(m, &e.id);
        let mut what = shown(&touch);
        let elsewhere = what.is_empty() && !on && (e.sort.closes() || e.sort == Sort::Block) && touch.meets(reach);
        if elsewhere {
            // Not about this step, but another step may break the claim once this one is excluded.
            let relations = touch.relations.intersection(&reach.relations).map(|r| m.relation(*r).path.as_str());
            let types = touch.types.intersection(&reach.types).map(|t| m.ty(*t).path.as_str());
            what = relations.chain(types).collect::<Vec<_>>().join(", ");
        }
        let own = acting.iter().any(|x| clause_ids(x).any(|id| id == e.id));
        let why = match e.sort {
            Sort::Guarantee if !touch.meets(&about) => continue,
            Sort::Guarantee if on => format!("limits {what}, and does not exclude this"),
            Sort::Guarantee => format!("would limit {what}"),
            _ if at_start && !elsewhere => continue,
            Sort::Inventory if is_method && on && !what.is_empty() => {
                let out = actions(auth, &touch).iter().any(|(verb, t)| {
                    seen.actors
                        .iter()
                        .any(|a| auth.direct_actors(*verb, *t).iter().any(|d| d.actor == *a && d.inventory.is_never()))
                });
                format!("{} {doing} act on {what}", if out { "does not let" } else { "limits when it lets" })
            }
            Sort::Block if is_method && on && deciding.contains(&e.id) => {
                format!("may stop {doing} from acting on {what}")
            }
            Sort::Promise
            | Sort::Result
            | Sort::Acceptance
            | Sort::Guard
            | Sort::Call
            | Sort::Delivery
            | Sort::Bound
            | Sort::Frame
                if is_method && own && on =>
            {
                "is part of the contract that cannot be kept".into()
            }
            Sort::Grant if on && deciding.contains(&e.id) => format!("lets {doing} act on {what}"),
            Sort::Block if on && deciding.contains(&e.id) => "applies only in some cases, and not in this one".into(),
            Sort::Block if !on && !what.is_empty() => format!("would bear on who may act on {what}"),
            Sort::Inventory if what.is_empty() => continue,
            Sort::Inventory if on => format!("bounds who acts on {what}, and has room for this"),
            Sort::Inventory => format!("would bound who acts on {what}"),
            Sort::MethodSeal | Sort::DescendantSeal | Sort::Finality if !on && !what.is_empty() => {
                format!("without it undeclared actors may act on {what}")
            }
            Sort::Frame if own && on => format!("lets the action change {what}"),
            Sort::Promise
            | Sort::Result
            | Sort::Acceptance
            | Sort::Guard
            | Sort::Call
            | Sort::Delivery
            | Sort::Bound
                if own && on =>
            {
                "is what the action promises here; it leaves room for this".into()
            }
            _ if own && !on => "would bind the acting action".into(),
            _ => continue,
        };
        out.push((e, on, why));
    }
    out
}

fn clause_ids(x: &Method) -> impl Iterator<Item = &str> {
    let k = &x.contract;
    let promises = k.accepts.iter().chain(&k.rejects).chain(&k.ensures).map(|c| c.id.as_str());
    let others = k
        .returns
        .iter()
        .map(|c| c.id.as_str())
        .chain(k.frames.iter().map(|c| c.id.as_str()))
        .chain(k.calls.iter().map(|c| c.id.as_str()));
    promises
        .chain(others)
        .chain(k.emissions.iter().map(|c| c.id.as_str()))
        .chain(k.bounds.iter().map(|c| c.id.as_str()))
        .chain(k.restrictions.iter().map(|c| c.id.as_str()))
        .chain(k.policies.iter().map(|p| p.id.as_str()))
}

// ---- Candidates ----

/// The changes that the user names.
fn named(m: &Model, run: &verify::Options, goal: &str, ids: &[String]) -> Result<Vec<Candidate>, Stop> {
    let mut out: Vec<Candidate> = vec![];
    for asked in ids {
        let id = match resolve(m, asked)? {
            Subject::Premise(id) => id,
            Subject::Goal(id) if id == goal => {
                return Err(Stop::Environment(format!("`{id}` is the goal; assuming it is no remedy")))
            }
            Subject::Goal(id) => {
                return Err(Stop::Environment(format!("`{id}` is a goal; it can be neither withdrawn nor assumed")))
            }
            Subject::Method(id) => {
                return Err(Stop::Environment(format!("`{id}` is an action; name one of its clauses")))
            }
        };
        if out.iter().all(|c| c.element.id != id) {
            let element = elements(m).into_iter().find(|e| e.id == id).expect("a known element");
            out.push(Candidate { act: if run.without.contains(&id) { Act::Restore } else { Act::Withdraw }, element });
        }
    }
    Ok(out)
}

/// Withdrawn bounds and blocks to restore, then grants to withdraw. For a method that cannot do
/// what it promises, bounds and blocks to withdraw. Also how many were left out.
fn defaults(relevant: &[(Element, bool, String)], is_method: bool) -> (Vec<Candidate>, usize) {
    let excludes = |e: &Element| e.sort == Sort::Inventory || e.sort == Sort::Block;
    if is_method {
        let all: Vec<_> = relevant
            .iter()
            .filter(|(e, on, _)| *on && excludes(e))
            .map(|(e, ..)| Candidate { element: e.clone(), act: Act::Withdraw })
            .collect();
        let left = all.len().saturating_sub(DEFAULTS);
        return (all.into_iter().take(DEFAULTS).collect(), left);
    }
    let bounds = relevant
        .iter()
        .filter(|(e, on, _)| !on && (e.sort.closes() || e.sort == Sort::Block))
        .map(|(e, ..)| (e, Act::Restore));
    let grants = relevant.iter().filter(|(e, on, _)| *on && e.sort == Sort::Grant).map(|(e, ..)| (e, Act::Withdraw));
    let mut all: Vec<_> = bounds.chain(grants).map(|(e, act)| Candidate { element: e.clone(), act }).collect();
    let left = all.len().saturating_sub(DEFAULTS);
    all.truncate(DEFAULTS);
    (all, left)
}

/// Sets of changes, small ones first. A set that contains a remedy is not tried.
fn attempt(
    m: &Model,
    run: &verify::Options,
    id: &str,
    before: &Outcome,
    candidates: &[Candidate],
) -> Result<Vec<Trial>, Stop> {
    let mut out: Vec<Trial> = vec![];
    let mut alive: Option<Vec<MethodId>> = None;
    for size in 1..=TOGETHER.min(candidates.len()) {
        for changes in subsets(candidates.len(), size) {
            if out.iter().any(|t| t.is_remedy() && t.changes.iter().all(|c| changes.contains(c))) {
                continue;
            }
            if out.len() >= TRIES {
                return Ok(out);
            }
            let mut now = run.clone();
            for c in changes.iter().map(|i| &candidates[*i]) {
                match c.act {
                    Act::Restore => now.without.retain(|w| *w != c.element.id),
                    Act::Withdraw => now.without.push(c.element.id.clone()),
                }
            }
            let after = check(m, &now)?;
            let mut t = judge(m, id, before, &after, &changes.iter().map(|i| &candidates[*i]).collect::<Vec<_>>());
            t.changes = changes;
            if t.is_remedy() {
                // Something that could be done before must still be possible.
                if alive.is_none() {
                    alive = Some(successes(m, run)?);
                }
                let could = alive.as_ref().expect("just set");
                let can = successes(m, &now)?;
                let lost: Vec<&str> =
                    could.iter().filter(|x| !can.contains(x)).map(|x| m.method(*x).path.as_str()).collect();
                let fine = lost.is_empty();
                let detail = match (fine, could.is_empty()) {
                    (true, true) => "no action had a history with a success before".into(),
                    (true, false) => "every action that had a history with a success still has one".into(),
                    _ => format!("no history with a success of {} is found any more", lost.join(", ")),
                };
                if !fine {
                    t.problems.push(format!("witnesses: {detail}"));
                }
                t.checked.push(("witnesses", fine, detail));
            }
            out.push(t);
        }
    }
    Ok(out)
}

fn successes(m: &Model, run: &verify::Options) -> Result<Vec<MethodId>, Stop> {
    let mut p = Performer::new(m, run).map_err(failed)?;
    let mut out = vec![];
    for x in m.methods.iter().filter(|x| !x.is_abstract) {
        if p.succeeds(x.id).map_err(failed)? {
            out.push(x.id);
        }
    }
    Ok(out)
}

fn subsets(n: usize, size: usize) -> Vec<Vec<usize>> {
    if size == 0 {
        return vec![vec![]];
    }
    let mut out = vec![];
    for first in 0..n {
        out.extend(
            subsets(n - first - 1, size - 1)
                .into_iter()
                .map(|rest| std::iter::once(first).chain(rest.into_iter().map(|i| i + first + 1)).collect()),
        );
    }
    out
}

/// Compare a run with the changes to the run before.
fn judge(m: &Model, id: &str, before: &Outcome, after: &Outcome, changes: &[&Candidate]) -> Trial {
    let own = results(m, after, id);
    let is_method = m.methods.iter().any(|x| x.path == id);
    let proves = if is_method {
        own.is_empty() && after.feasibility.status == verify::Status::Passed
    } else {
        !own.is_empty() && own.iter().all(|c| is_satisfied(c))
    };
    let mut t = Trial { changes: vec![], proves, problems: vec![], checked: vec![] };
    if !proves {
        let why = own.iter().find_map(|c| Trouble::of(c)).map_or("it is not decided", Trouble::text);
        t.problems.push(why.into());
        return t;
    }
    let mut note = |name: &'static str, fine: bool, detail: String| {
        if !fine {
            t.problems.push(format!("{name}: {detail}"));
        }
        t.checked.push((name, fine, detail));
    };
    let restored: Vec<&Element> = changes.iter().filter(|c| c.act == Act::Restore).map(|c| &c.element).collect();
    let guarantees: Vec<&str> = restored.iter().filter(|e| e.sort == Sort::Guarantee).map(|e| e.id.as_str()).collect();
    let assumes = restates(m, id, &guarantees, &own);
    let detail = if assumes {
        format!("the proof is nothing but {}, so this would assume the goal", guarantees.join(" and "))
    } else {
        "the goal is not assumed".into()
    };
    note("independence", !assumes, detail);

    let said = |c: &verify::Check| c.detail.clone().unwrap_or_else(|| "no detail".into());
    note("consistency", after.consistency.status == verify::Status::Passed, said(&after.consistency));
    note("feasibility", after.feasibility.status == verify::Status::Passed, said(&after.feasibility));

    let goal = |c: &&ClaimResult| {
        matches!(c.kind, verify::Kind::Goal | verify::Kind::Given) && c.id != id && element_id(m, &c.id) != id
    };
    let now = |c: &ClaimResult| after.claims.iter().find(|x| x.id == c.id).is_some_and(is_satisfied);
    let lost: Vec<&str> =
        before.claims.iter().filter(goal).filter(|c| is_satisfied(c) && !now(c)).map(|c| c.id.as_str()).collect();
    let open: Vec<&str> =
        after.claims.iter().filter(goal).filter(|c| !is_satisfied(c)).map(|c| c.id.as_str()).collect();
    let detail = match (lost.is_empty(), open.is_empty()) {
        (false, _) => format!("no longer proved: {}", lost.join(", ")),
        (true, false) => format!("none is lost; still open as before: {}", open.join(", ")),
        (true, true) => "all proved".into(),
    };
    note("other goals", lost.is_empty(), detail);

    // A claim that no longer says anything is not repaired.
    let empty: Vec<&str> = after
        .claims
        .iter()
        .filter(|c| c.vacuity == Some(verify::Vacuity::Vacuous))
        .filter(|c| {
            before.claims.iter().find(|x| x.id == c.id).is_none_or(|x| x.vacuity != Some(verify::Vacuity::Vacuous))
        })
        .map(|c| c.id.as_str())
        .collect();
    note(
        "meaning",
        empty.is_empty(),
        if empty.is_empty() { "no claim became vacuous".into() } else { format!("now vacuous: {}", empty.join(", ")) },
    );
    let dead: Vec<&str> =
        after.no_success.iter().filter(|x| !before.no_success.contains(x)).map(String::as_str).collect();
    note(
        "actions",
        dead.is_empty(),
        if dead.is_empty() {
            "none became unable to succeed".into()
        } else {
            format!("can never succeed any more: {}", dead.join(", "))
        },
    );
    t
}

/// Whether the restored guarantees carry the goal alone: one has its text, or the proof uses
/// nothing else.
fn restates(m: &Model, goal: &str, guarantees: &[&str], own: &[&ClaimResult]) -> bool {
    let body = |t: &str| t.split_once(' ').map_or(t, |(_, rest)| rest).to_string();
    let text = |id: &str| {
        let clauses =
            m.methods.iter().flat_map(|x| &x.contract.requires).filter(|c| c.id == id).map(|c| c.text.as_str());
        m.claims_named(id).map(|c| c.text.as_str()).chain(clauses).map(body).next()
    };
    // Without a proof of its own, as for a method, there is nothing to look at.
    let rests =
        |c: &&ClaimResult| !c.supports.is_empty() && c.supports.iter().all(|s| guarantees.contains(&element_id(m, s)));
    !guarantees.is_empty() && (guarantees.iter().any(|g| text(g) == text(goal)) || own.iter().all(rests))
}

fn present(d: &Design, p: &mut Page, json: &mut Json, candidates: &[Candidate], trials: &[Trial], by_default: bool) {
    let change = |c: &Candidate| format!("{} {}", c.act.word(), c.element.id);
    let names = |t: &Trial| t.changes.iter().map(|i| change(&candidates[*i])).collect::<Vec<_>>().join(" and ");
    p.heading(if by_default { "CHANGES TRIED (chosen by default from the decisions above)" } else { "CHANGES TRIED" });
    if trials.is_empty() {
        p.line(2, if candidates.is_empty() { "none: only withdrawn blocks, inventories and seals and existing grants are tried by default, and none bears on this; name others with --candidates" } else { "none: changes are not tried on a snapshot" });
    }
    for t in trials {
        let verdict = match (t.is_remedy(), t.proves) {
            (true, _) => "VERIFIED REMEDY",
            (_, true) => "proves the claim, but is no remedy",
            _ => "does not prove the claim",
        };
        p.line(2, format!("{}: {verdict}", names(t)));
        if t.is_remedy() {
            t.checked.iter().for_each(|(name, _, detail)| p.line(6, format!("{name}: {detail}")));
            if t.changes.iter().any(|i| candidates[*i].act == Act::Restore) {
                p.line(6, "what is restored is a premise: whether the system keeps to it is for evidence to show");
            }
        } else {
            t.problems.iter().for_each(|x| p.line(6, x));
        }
    }
    let largest = TOGETHER.min(candidates.len());
    let total: usize = (1..=largest).map(|k| subsets(candidates.len(), k).len()).sum();
    let complete = !trials.is_empty() && trials.len() < TRIES && candidates.len() <= TOGETHER;
    if !candidates.is_empty() && !trials.is_empty() {
        p.line(
            2,
            format!(
                "{} of {total} sets of up to {largest} changes tried; those that contain a remedy were skipped.",
                trials.len()
            ),
        );
    }
    let list = |c: &Candidate| {
        let mut j = element_json(d, &c.element);
        j.set("change", c.act.word());
        j
    };
    json.set("candidates", Json::Array(candidates.iter().map(list).collect()));
    json.set("default_candidates", by_default);
    let one = |t: &Trial| {
        let changes = t.changes.iter().map(|i| {
            Json::obj([("change", candidates[*i].act.word().into()), ("id", candidates[*i].element.id.as_str().into())])
        });
        let checked = t.checked.iter().map(|(name, fine, detail)| {
            Json::obj([("name", (*name).into()), ("passed", (*fine).into()), ("detail", detail.as_str().into())])
        });
        Json::obj([
            ("changes", Json::Array(changes.collect())),
            ("proves_claim", t.proves.into()),
            ("verified_remedy", t.is_remedy().into()),
            ("problems", strings(&t.problems)),
            ("rechecked", Json::Array(checked.collect())),
        ])
    };
    json.set("trials", Json::Array(trials.iter().map(one).collect()));
    json.set("exhausted", complete);
}

// ---- Ideas ----

/// Declarations that are not in the design. Nobody has tested them.
fn ideas(auth: &Authority, c: &ClaimResult, seen: &Focus, reach: &Touch) -> Vec<String> {
    let m = auth.model();
    let mut out: Vec<String> = vec![];
    let mut add = |s: String| {
        if !out.contains(&s) {
            out.push(s);
        }
    };
    let name = |r: RelId| {
        let r = m.relation(r);
        let (owner, name) =
            r.path.rsplit_once('.').map_or((String::new(), r.path.as_str()), |(o, n)| (format!("{o}."), n));
        format!("{owner}{}{name}()", if r.mutable { "~" } else { "" })
    };
    if c.kind == verify::Kind::Method {
        add(format!("weaken or guard what {} promises, or give it the authority that its promise needs", c.id));
        return out;
    }
    let trouble = Trouble::of(c);
    if c.counterexample().is_some_and(|x| x.steps.is_empty()) {
        let about: Vec<String> = reach
            .relations
            .iter()
            .filter(|r| !matches!(m.relation(**r).definition, Definition::Derived(_)))
            .map(|r| name(*r))
            .collect();
        if trouble == Some(Trouble::ReachableViolation) && !about.is_empty() {
            add(format!("the start is unconstrained here: a guarantee about how {} begins would exclude it, if that is a fact about the starts and not the goal under another name", about.join(", ")));
        }
        return out;
    }
    for a in &seen.actors {
        let who = auth.actor_path(*a);
        for r in &seen.written {
            let t = Target::Relation(*r);
            if auth.possible(*a, Verb::Changes, t).is_never() {
                continue;
            }
            let known: Vec<String> = auth
                .direct_actors(Verb::Changes, t)
                .iter()
                .filter(|d| matches!(d.actor, Actor::Method(_)) && !d.inventory.is_never())
                .map(|d| auth.actor_path(d.actor))
                .collect();
            match a {
                Actor::Unknown(o) => {
                    add(format!(
                        "an inventory `closed * changes {}:` that lists {}",
                        name(*r),
                        if known.is_empty() { "nobody".into() } else { known.join(", ") }
                    ));
                    add(format!("`closes action *` in {}, if its actions are all declared", m.owner(*o).path));
                }
                Actor::Method(x) => {
                    add(format!("a frame in {who} that leaves {} out, if it has no need to change it", name(*r)));
                    add(format!("a guarantee or a refusal in {} that excludes this result", m.method(*x).path));
                }
                Actor::External => {}
            }
        }
        for t in &seen.born {
            if !auth.possible(*a, Verb::Creates, Target::New(*t)).is_never() {
                add(format!("`blocks * creates {}`, or a guarantee about its objects as they arrive", m.ty(*t).path));
            }
        }
    }
    if trouble == Some(Trouble::InductionGap) {
        add("a stronger goal that holds at every start, is kept by every step and excludes the world before this step"
            .into());
    }
    if trouble == Some(Trouble::BoundReached) || trouble == Some(Trouble::SolverInconclusive) {
        add("larger limits: --scope, --steps or --timeout".into());
    }
    if trouble == Some(Trouble::MissingCoverage) {
        add("more complete observations of what the limitation names".into());
    }
    out
}
