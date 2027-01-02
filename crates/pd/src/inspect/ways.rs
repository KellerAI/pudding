//! `pudding ways`: logical supports of a claim, or operational routes to an action.

use super::*;
use crate::engine::{design, Answer};
use crate::exit::Exit;
use pudding_verify::explain::{explicit, supports, Limits, Sort};

pub(crate) fn ways(request: &Request) -> Result<Answer, Stop> {
    let d = design(request)?;
    let id = asked(&d, request)?;
    if request.options.routes {
        return routes::routes(&d, request, &id);
    }
    let run = run_options(&d, request)?;
    let m = &d.model;
    let id = match targeted(request, &id, resolve(m, &id)) {
        Ok(Subject::Goal(id)) => id,
        Ok(Subject::Premise(id)) => {
            return Err(Stop::Environment(format!(
            "`{id}` is a premise of the model, so nothing supports it; `pudding explain {id}` shows what rests on it"
        )))
        }
        Ok(Subject::Method(id)) => return Err(Stop::Environment(format!("`{id}` is an action; ask for `--routes`"))),
        Err(e) => {
            return Err(if routes::is_target(m, &id) {
                Stop::Environment(format!("`{id}` is not a claim; ask for `--routes`"))
            } else {
                e
            })
        }
    };
    let all = request.options.all;
    let limits = Limits::default();
    // `--no-assumptions` can refuse what is proved without the marked restrictions.
    let stands = !run.no_assumptions || {
        let outcome = check(m, &verify::Options { claim: Some(id.clone()), ..run.clone() })?;
        results(m, &outcome, &id).iter().all(|c| is_satisfied(c))
    };
    let found = if stands { supports(m, &run, &id, None, all, limits).map_err(failed)? } else { None };
    let mut p = Page(String::new());
    let mut json = Json::obj([("id", id.as_str().into()), ("mode", "supports".into())]);
    let withdrawn = explicit(m, &run).map_err(failed)?.without;
    if !withdrawn.is_empty() {
        p.list(0, "withdrawn", &withdrawn);
    }
    json.set("withdrawn", strings(&withdrawn));
    let Some(found) = found else {
        // Without a proof there is no support. Whether there can be one is another matter.
        let outcome = check(m, &verify::Options { claim: Some(id.clone()), ..run.clone() })?;
        let copies = results(m, &outcome, &id);
        let refuted = copies.iter().any(|c| matches!(c.verdict, Some(verify::Verdict::Violated(_))));
        let trouble = copies.iter().find_map(|c| Trouble::of(c));
        let (status, why) = match (refuted, trouble) {
            (true, _) => ("refuted", format!("{id} is refuted, so it has no support")),
            (false, Some(t)) => {
                ("incomplete", format!("{id} is not established, so it has no known support. {}", t.text()))
            }
            (false, None) => ("incomplete", format!("{id} has no meaning in this mode, so nothing supports it")),
        };
        p.line(0, format!("{why}. See `pudding why-not {id}`."));
        json.set("proved", false);
        json.set("status", status);
        json.set("supports", Json::Array(vec![]));
        json.set("complete", false);
        json.set("incomplete", strings([why.as_str()]));
        return Ok(Answer { exit: Exit::Fail, text: p.0, result: json });
    };
    let known = elements(m);
    let complete = found.incomplete.is_empty();
    let n = found.found.len();
    p.line(
        0,
        match (all, complete) {
            (false, _) => format!("one support of {id}; `--all` looks for others"),
            (true, true) => format!("{id} has {n} minimal support{}, and no others", if n == 1 { "" } else { "s" }),
            (true, false) => format!("{n} support{} of {id} found; there may be others", if n == 1 { "" } else { "s" }),
        },
    );
    let mut list = vec![];
    for (i, s) in found.found.iter().enumerate() {
        p.line(0, "");
        p.line(
            2,
            format!(
                "{}. {}",
                i + 1,
                if s.ids.is_empty() { "nothing beyond the declarations".into() } else { s.ids.join(" and ") }
            ),
        );
        let own: Vec<&Element> = known.iter().filter(|e| s.ids.contains(&e.id)).collect();
        for e in &own {
            p.line(5, format!("{} [{}]{}", e.id, e.sort.word(), place(&d, e.span)));
            p.line(9, &e.text);
            if let Some(why) = &e.assumption {
                p.line(9, format!("ASSUMPTION: {why}"));
            }
        }
        if s.cut {
            p.line(5, "not shown to be minimal: a limit was reached");
        }
        if !s.unsure.is_empty() {
            p.line(
                5,
                format!(
                    "not shown to be minimal: without {} there is neither a proof nor a counterexample",
                    s.unsure.join(", ")
                ),
            );
        }
        list.push(Json::obj([
            ("ids", strings(&s.ids)),
            ("minimal", s.is_minimal().into()),
            ("unsure", strings(&s.unsure)),
            ("cut", s.cut.into()),
            ("elements", Json::Array(own.iter().map(|e| element_json(&d, e)).collect())),
        ]));
    }
    p.line(0, "");
    if all {
        found.incomplete.iter().for_each(|why| p.line(0, format!("not explored: {why}")));
    }
    p.line(
        0,
        format!(
            "{} restrictions in force; the proof was repeated {} times with some of them withdrawn.",
            found.considered, found.runs
        ),
    );
    let grants = known.iter().filter(|e| e.sort == Sort::Grant).count();
    if grants > 0 {
        p.line(0, "Grants stay in force throughout: they allow acts and support nothing.");
    }
    json.set("proved", true);
    json.set("status", "proved");
    json.set("supports", Json::Array(list));
    json.set("complete", complete);
    json.set("incomplete", strings(&found.incomplete));
    json.set("considered", found.considered);
    json.set("runs", found.runs);
    Ok(Answer { exit: Exit::Pass, text: p.0, result: json })
}
