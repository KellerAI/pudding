//! From the verifier's [`Outcome`] to the [`Report`], in source names and positions.

use crate::report::{self, Report};
use crate::source::SourceSet;
use pudding_sema::core::{Model, SealKind, Timing};
use pudding_util::Json;
use pudding_verify as v;
use pudding_verify::world::WorldValue;
use pudding_verify::{Outcome, Vacuity, Witness};

/// Beyond this many rows only the true facts of a world are listed.
const MANY_FACTS: usize = 24;

fn status(s: v::Status) -> report::Status {
    match s {
        v::Status::Passed => report::Status::Passed,
        v::Status::Failed => report::Status::Failed,
        v::Status::Inconclusive => report::Status::Inconclusive,
        v::Status::NotApplicable => report::Status::NotApplicable,
        v::Status::NotRun => report::Status::NotRun,
    }
}

fn check(c: &v::Check) -> report::Check {
    report::Check { status: status(c.status), detail: c.detail.clone() }
}

/// `Job.~owner` for the relation `Job.owner`.
fn relation_name(m: &Model, r: pudding_sema::core::RelId) -> String {
    let relation = m.relation(r);
    match (relation.mutable, relation.path.rsplit_once('.')) {
        (false, _) => relation.path.clone(),
        (true, Some((owner, name))) => format!("{owner}.~{name}"),
        (true, None) => format!("~{}", relation.path),
    }
}

pub(crate) fn world(m: &Model, w: &WorldValue, label: &str) -> report::World {
    let objects = w
        .objects
        .iter()
        .filter(|o| !o.finite)
        .map(|o| report::Object { name: o.name.clone(), entity: o.entity.clone() });
    let own = || w.facts.iter().filter(|((r, args), _)| WorldValue::is_stored(m, *r, args));
    let many = own().count() > MANY_FACTS;
    let facts = own().filter(|(_, value)| !many || **value == Some(true));
    let facts = facts.map(|((r, args), value)| report::Fact {
        relation: relation_name(m, *r),
        arguments: args.iter().map(|x| w.show(m, *x)).collect(),
        value: *value,
    });
    report::World {
        label: label.into(),
        step: None,
        events: vec![],
        objects: objects.collect(),
        facts: facts.collect(),
    }
}

pub(crate) fn claim(m: &Model, set: &SourceSet, c: &v::ClaimResult, label: &str) -> report::Claim {
    let kind = match c.kind {
        v::Kind::Goal => report::ClaimKind::Goal,
        v::Kind::Given => report::ClaimKind::Given,
        v::Kind::Constraint => report::ClaimKind::Constraint,
        v::Kind::Method => report::ClaimKind::Method,
    };
    let verdict = c.verdict.as_ref().map(|v| match v {
        v::Verdict::Satisfied(_) => report::Verdict::Satisfied,
        v::Verdict::Violated(_) => report::Verdict::Violated,
        v::Verdict::Conflicted => report::Verdict::Conflicted,
        v::Verdict::Unsupported => report::Verdict::Unsupported,
    });
    let mut out = report::Claim::new(&c.id, kind, verdict);
    out.statement = Some(c.text.clone());
    out.span = Some(set.locate(c.span));
    out.judgments = c
        .judgments
        .iter()
        .map(|j| report::Judgment {
            name: j.name.clone(),
            status: status(j.check.status),
            detail: j.check.detail.clone(),
        })
        .collect();
    out.supports = c.supports.clone();
    out.assumptions_relied_on = c.assumptions_relied_on.clone();
    out.transaction_boundaries = (!c.transaction_boundaries.is_empty()).then(|| c.transaction_boundaries.clone());
    out.unestablished = c.unestablished.clone();
    let applies =
        |status, detail: &str| report::Judgment { name: "applies".into(), status, detail: Some(detail.into()) };
    match c.vacuity {
        None => {}
        Some(Vacuity::Vacuous) => {
            out.vacuity = Some("no world that meets the constraints has anything it applies to".into())
        }
        Some(Vacuity::Applies) => {
            out.judgments.push(applies(report::Status::Passed, "a world exists in which it says something"))
        }
        Some(Vacuity::Unknown) => {
            out.judgments.push(applies(report::Status::Inconclusive, "it may hold only because it never applies"))
        }
    }
    out.limitation =
        c.limitation.as_ref().map(|l| report::Limitation { code: l.code.code().into(), text: l.text.clone() });
    out.counterexample = c.counterexample().map(|x| report::Counterexample {
        bindings: x
            .bindings
            .iter()
            .map(|(name, value)| report::Binding { name: name.clone(), value: value.clone() })
            .collect(),
        worlds: history(m, x, label),
        note: x.note.clone(),
    });
    if let Some(x) = &c.unreached {
        let name = if c.kind == v::Kind::Method { "stuck input" } else { "unreached counterexample" };
        out.judgments.push(report::Judgment {
            name: name.into(),
            status: report::Status::Inconclusive,
            detail: Some(sketch(m, x)),
        });
    }
    out.open_inventories = opened(m, c);
    out
}

/// `--open-inventories`, claim by claim. The verifier names the bounds in the text of a judgment.
fn opened(m: &Model, c: &v::ClaimResult) -> Option<report::OpenInventories> {
    let check = &c.judgments.iter().find(|j| j.name == "open inventories")?.check;
    let outcome = match check.status {
        v::Status::Passed => report::OpenOutcome::Survived,
        v::Status::Failed => report::OpenOutcome::Depended,
        v::Status::NotApplicable => report::OpenOutcome::NotProved,
        v::Status::Inconclusive | v::Status::NotRun => report::OpenOutcome::Undecided,
    };
    let detail = check.detail.as_deref().unwrap_or_default();
    let named: Vec<&str> = detail.split([',', ' ']).collect();
    let ids =
        m.seals.iter().filter(|s| s.kind.is_inventory()).map(|s| &s.id).chain(m.inventories.iter().map(|i| &i.id));
    let bounds = ids.filter(|id| named.contains(&id.as_str())).cloned().collect();
    let shown = c.counterexample().or(c.unreached.as_ref());
    let open = matches!(outcome, report::OpenOutcome::Depended | report::OpenOutcome::Undecided);
    let action = shown.filter(|_| open).and_then(|x| x.steps.last()).map(action_text);
    Some(report::OpenInventories { outcome, bounds, action, reachable: open && c.counterexample().is_some() })
}

/// A step with what happens inside, in one line.
pub(crate) fn action_text(s: &v::replay::StepText) -> String {
    let events: Vec<&str> = s.events.iter().map(|e| e.trim()).collect();
    if events.is_empty() {
        s.title.clone()
    } else {
        format!("{} [{}]", s.title, events.join("; "))
    }
}

/// Worlds labelled with the steps between them. Several without steps are alternatives.
pub fn history(m: &Model, x: &v::search::Counterexample, label: &str) -> Vec<report::World> {
    let mut worlds: Vec<report::World> = x.worlds.iter().map(|w| world(m, w, label)).collect();
    for (i, (w, s)) in worlds.iter_mut().skip(1).zip(&x.steps).enumerate() {
        w.label = format!("after {}", i + 1);
        w.step = Some(s.title.clone());
        w.events = s.events.clone();
    }
    if x.steps.is_empty() && worlds.len() > 1 {
        worlds.iter_mut().enumerate().for_each(|(i, w)| w.label = format!("{label} {}", i + 1));
    }
    worlds
}

/// A step from a world that nobody has reached, in one line.
fn sketch(m: &Model, x: &v::search::Counterexample) -> String {
    let named = |list: Vec<String>, none: &str| if list.is_empty() { none.to_string() } else { list.join(", ") };
    let with = named(x.bindings.iter().map(|(n, v)| format!("{n} = {v}")).collect(), "no values");
    let Some(first) = x.worlds.first().map(|w| world(m, w, "")) else { return String::new() };
    let facts = |w: &report::World| {
        let on = w.facts.iter().filter(|f| f.value == Some(true));
        named(on.map(|f| format!("{}({})", f.relation, f.arguments.join(", "))).collect(), "nothing true")
    };
    let objects = named(first.objects.iter().map(|o| o.name.clone()).collect(), "no objects");
    let steps = x.steps.iter().map(|s| {
        if s.events.is_empty() {
            s.title.clone()
        } else {
            format!("{} [{}]", s.title, s.events.join("; "))
        }
    });
    let steps: String = steps.map(|s| format!(", then {s}")).collect();
    // Without steps, further worlds are alternatives to the first.
    let others = x.worlds.iter().skip(1).filter(|_| x.steps.is_empty());
    let others: String = others.map(|w| format!(", or with {}", facts(&world(m, w, "")))).collect();
    let text = format!("{with}; before: {objects}, with {}{others}{steps}", facts(&first));
    x.note.as_ref().map_or(text.clone(), |n| format!("{text}; {n}"))
}

/// What a snapshot lacks to judge a goal.
fn missing_context(m: &Model, id: &str) -> String {
    let Some(c) = m.claims.iter().find(|c| c.id == id) else {
        let carrier = m.methods.iter().find(|x| x.contract.requires.iter().any(|c| c.id == id));
        return carrier.map_or("a history".into(), |x| format!("a run of {}", x.path));
    };
    match c.timing {
        Timing::Start => "an initial world",
        Timing::Arrival => "the creation of an object",
        Timing::StartOrArrival => "an initial world or the creation of an object",
        Timing::Step => "two consecutive worlds",
        Timing::Attempt => "an attempt of its effect",
        Timing::Stable | Timing::World | Timing::Behavior => "a history",
    }
    .into()
}

/// Fill the formal sections of a report. Evidence and acceptance are left to the caller.
pub fn fill(r: &mut Report, m: &Model, set: &SourceSet, o: &Outcome) {
    r.checks.link = report::Check::new(report::Status::Passed);
    r.checks.consistency = check(&o.consistency);
    r.checks.feasibility = check(&o.feasibility);
    r.checks.feasibility_bound = o.feasibility_bound;
    r.checks.feasibility_proved = Some(o.unbounded.clone());
    r.checks.usability = report::Usability(o.usability.clone());
    r.checks.stuck = o.stuck.clone();
    r.checks.no_success = o.no_success.clone();
    r.checks.not_applicable = o.not_applicable.clone();
    let missing = |id: &String| report::MissingContext { id: id.clone(), requires: missing_context(m, id) };
    r.checks.missing_context = Some(o.not_applicable.iter().map(missing).collect());
    r.checks.dependencies = dependencies(&o.dependency_checks);
    let label = if o.feasibility.status == v::Status::NotApplicable { "snapshot" } else { "start" };
    r.claims = o.claims.iter().map(|c| claim(m, set, c, label)).collect();
    r.assumptions = o
        .assumptions
        .iter()
        .map(|a| report::Assumption { id: a.id.clone(), reason: a.reason.clone(), span: Some(set.locate(a.span)) })
        .collect();
    let users = |id: &str| -> Vec<String> {
        o.claims.iter().filter(|c| c.supports.iter().any(|s| s == id)).map(|c| c.id.clone()).collect()
    };
    let seals = m.seals.iter().map(|s| {
        let kind = match s.kind {
            SealKind::Methods { .. } => "action seal",
            SealKind::Descendants { .. } => "descendant seal",
            SealKind::Final { .. } => "final entity",
            SealKind::Bound { .. } => "bound role",
        };
        (&s.id, kind, s.span)
    });
    let rows = m.inventories.iter().map(|i| (&i.id, "direct inventory", i.span));
    r.inventories = seals
        .chain(rows)
        .map(|(id, kind, span)| report::Inventory {
            id: id.clone(),
            kind: kind.into(),
            relied_on_by: users(id),
            span: Some(set.locate(span)),
        })
        .filter(|i| !i.relied_on_by.is_empty())
        .collect();
    r.source.selections = m
        .roles
        .iter()
        .map(|c| report::Selection { role: c.role.clone(), realization: c.implementation.clone() })
        .collect();
}

fn dependencies(checks: &[v::DependencyCheck]) -> Option<report::Check> {
    let rank = |s: v::Status| match s {
        v::Status::Failed => 0,
        v::Status::Inconclusive | v::Status::NotRun => 1,
        v::Status::Passed => 2,
        v::Status::NotApplicable => 3,
    };
    let worst = checks.iter().map(|c| c.check.status).min_by_key(|s| rank(*s))?;
    let one = |c: &v::DependencyCheck| {
        format!("{} without {}: {}", c.claim, c.without, c.check.detail.as_deref().unwrap_or("no detail"))
    };
    Some(report::Check { status: status(worst), detail: Some(checks.iter().map(one).collect::<Vec<_>>().join("; ")) })
}

/// Text and JSON for `pudding witness`.
pub fn witness(m: &Model, name: &str, w: &Witness) -> (String, Json) {
    let mut json = Json::obj([("id", name.into()), ("found", w.found.is_some().into())]);
    let mut text = String::new();
    if let Some(x) = &w.history {
        let list: Vec<String> = x.bindings.iter().map(|(n, v)| format!("{n} = {v}")).collect();
        let with = if list.is_empty() { String::new() } else { format!(" with {}", list.join(", ")) };
        text.push_str(&format!("{name} is reached{with}\n"));
        let worlds = history(m, x, "start");
        for shown in &worlds {
            text.push_str(&format!(
                "  {}{}\n",
                shown.label,
                shown.step.as_ref().map_or(String::new(), |s| format!(": {s}"))
            ));
            shown.events.iter().for_each(|e| text.push_str(&format!("      {e}\n")));
            for o in &shown.objects {
                text.push_str(&format!("    {}: {}\n", o.name, o.entity));
            }
            for f in shown.facts.iter().filter(|f| f.value == Some(true)) {
                text.push_str(&format!("    {}({})\n", f.relation, f.arguments.join(", ")));
            }
        }
        json.set("bindings", Json::obj(x.bindings.iter().map(|(n, v)| (n.clone(), v.as_str().into()))));
        json.set("worlds", Json::arr(worlds.iter().map(report::Codec::to_json)));
    } else if let Some((value, bindings)) = &w.found {
        let shown = world(m, value, "snapshot");
        text.push_str(&format!("{name} holds in this world"));
        let list: Vec<String> = bindings.iter().map(|(n, v)| format!("{n} = {v}")).collect();
        text.push_str(&if list.is_empty() { "\n".to_string() } else { format!(" with {}\n", list.join(", ")) });
        for o in &shown.objects {
            text.push_str(&format!("  {}: {}\n", o.name, o.entity));
        }
        for f in &shown.facts {
            let value = f.value.map_or("either", |b| if b { "true" } else { "false" });
            text.push_str(&format!("  {}({})  {value}\n", f.relation, f.arguments.join(", ")));
        }
        text.push_str("It satisfies the constraints of the model. Whether a history reaches it is not claimed.\n");
        json.set("bindings", Json::obj(bindings.iter().map(|(n, v)| (n.clone(), v.as_str().into()))));
        json.set("world", report::Codec::to_json(&shown));
    }
    if let Some(note) = &w.note {
        text.push_str(&format!("{name}: {note}\n"));
        json.set("note", note.as_str());
    }
    (text, json)
}
