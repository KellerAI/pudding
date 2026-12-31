//! `pudding scope`: the resolved design, and who may act directly on what.

use super::diff;
use crate::engine::{design, Answer, Request, Stop};
use crate::exit::Exit;
use crate::source;
use pudding_sema::authority::{Actor, Authority, Decision, Target};
use pudding_sema::core::*;
use pudding_util::Json;
use std::fmt::Write;
use std::path::Path;

pub(crate) fn scope(request: &Request) -> Result<Answer, Stop> {
    let d = design(request)?;
    if let Some(id) = &request.target.id {
        let models: Vec<&str> =
            d.model.owners.iter().filter(|o| o.kind == OwnerKind::Model).map(|o| o.path.as_str()).collect();
        let there =
            if models.is_empty() { "there are none".into() } else { format!("there are {}", models.join(", ")) };
        return Err(Stop::Environment(format!(
            "`pudding scope` shows a whole design and takes no `{id}`; select a model with --model NAME: {there}"
        )));
    }
    let m = &d.model;
    let auth = Authority::new(m);
    let mut result =
        Json::obj([("root", m.root_name.as_str().into()), ("model", m.to_json()), ("authority", auth.to_json())]);
    if std::env::var_os("PD_ACCESS_DUMP").is_some() && request.options.diff.is_none() {
        result.set("access", auth.audit_json());
        let redundant = auth.issued().filter(|p| auth.redundant(p).is_some()).map(|p| p.id.as_str());
        result.set("redundant_grants", Json::arr(redundant));
    }
    let Some(path) = &request.options.diff else {
        return Ok(Answer { exit: Exit::Pass, text: format!("{}\n{}", m.scope_text(), targets(&auth)), result });
    };
    let file = source::read(Path::new(path)).map_err(Stop::Environment)?;
    let baseline = Json::parse(&file.text).map_err(|e| Stop::Environment(format!("{path}:{e}")))?;
    let (text, result) =
        diff::compare(path, &baseline, &result).map_err(|e| Stop::Environment(format!("{path}: {e}")))?;
    Ok(Answer { exit: Exit::Pass, text, result })
}

/// One line per verb and target with the actors that policy admits, and the gates on the way.
fn targets(auth: &Authority) -> String {
    let m = auth.model();
    let mut out = String::from("direct acts (what policy admits, not what happens):\n");
    for verb in [Verb::Changes, Verb::Creates, Verb::Invokes, Verb::Generates] {
        let mut all: Vec<(String, Target)> = auth.targets(verb).into_iter().map(|t| (auth.target_path(t), t)).collect();
        all.sort();
        for (path, t) in all {
            let _ = writeln!(out, "  {} {path}: {}", verb.keyword(), actors(auth, verb, t));
            let json = auth.target_json(verb, t);
            let list = |key: &str, of: &Json| {
                of.get(key)
                    .and_then(Json::as_array)
                    .map(|a| a.iter().filter_map(Json::as_str).collect::<Vec<_>>().join(", "))
                    .unwrap_or_default()
            };
            for gate in json.get("gates").and_then(Json::as_array).unwrap_or_default() {
                let text = |k: &str| gate.get(k).and_then(Json::as_str).unwrap_or_default();
                let grants = list("grants", gate);
                let grants = if grants.is_empty() { "no grant".into() } else { grants };
                let on = list("on", gate);
                let on = if on.is_empty() { on } else { format!(" on {on}") };
                let _ = writeln!(out, "    {} gate {}{on}: {grants}", text("access"), text("gate"));
                let heirs = list("inherited_by", gate);
                if !heirs.is_empty() {
                    let _ = writeln!(out, "      open to descendants, which inherit it: {heirs}");
                }
            }
            for key in ["blocks", "inventories"] {
                let ids = list(key, &json);
                if !ids.is_empty() {
                    let _ = writeln!(out, "    {key}: {ids}");
                }
            }
            for heir in auth.introduced_as(verb, t) {
                let _ = writeln!(out, "    of its family, {}: {}", auth.target_path(heir), actors(auth, verb, heir));
            }
            if let Some(text) = json.get("future").and_then(Json::as_str) {
                let _ = writeln!(out, "    {text}");
            }
        }
    }
    let _ = write!(out, "{}", if m.methods.is_empty() { "  there are no declared actions\n" } else { "" });
    out
}

/// Admitted actors with their conditions and with bounds that exclude them all the same.
pub(super) fn actors(auth: &Authority, verb: Verb, t: Target) -> String {
    let m = auth.model();
    let all = auth.direct_actors(verb, t);
    let free = |d: &pudding_sema::authority::DirectActor| {
        d.authority.is_always() && d.inventory.is_always() && d.own_bounds.is_always()
    };
    if all.iter().any(|d| d.actor == Actor::External) && all.len() == auth.actors().len() && all.iter().all(free) {
        return "anyone".into();
    }
    if all.is_empty() {
        return "nobody".into();
    }
    let when = |what: &str, d: &Decision| match d {
        Decision::Always => String::new(),
        Decision::Never => format!(" (excluded by {what})"),
        Decision::When(_) => format!(" ({what}: {})", d.text(m)),
    };
    let one = |d: &pudding_sema::authority::DirectActor| {
        format!(
            "{}{}{}{}",
            auth.actor_path(d.actor),
            when("if", &d.authority),
            when("inventory", &d.inventory),
            when("its own bounds", &d.own_bounds)
        )
    };
    let mut lines: Vec<String> = all.iter().map(one).collect();
    lines.sort();
    lines.join(", ")
}
