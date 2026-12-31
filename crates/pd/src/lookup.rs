//! How the command line finds a declaration: by its whole ID, or by the end of it if that is
//! unambiguous. Every command that takes the ID of a declaration uses [`pick`].
//!
//! IDs are canonical: module path and lexical path. Import aliases belong to the source and are not
//! looked at. The candidates come from the selected design, so nothing inactive is ever found.

use crate::engine::Stop;
use pudding_sema::core::Model;
use pudding_syntax::ast::ClaimKind;
use pudding_verify::explain::{elements, Sort};
use std::collections::BTreeSet;

const GIVEN: &str = "#given";

/// The entry with this name, or the only one that ends in it, counting whole components.
pub(crate) fn pick<T>(what: &str, asked: &str, all: Vec<(String, T)>) -> Result<T, Stop> {
    // Clauses of a file belong to `root`.
    let wanted = if asked.starts_with('#') { format!("root{asked}") } else { asked.to_string() };
    let goal = format!("{wanted}{GIVEN}");
    let exact = all.iter().position(|(id, _)| *id == wanted).or_else(|| all.iter().position(|(id, _)| *id == goal));
    let ends =
        |id: &str| [&wanted, &goal].iter().any(|w| id.strip_suffix(w.as_str()).is_some_and(|rest| rest.ends_with('.')));
    let close: Vec<usize> = match exact {
        Some(i) => vec![i],
        None => {
            let mut close: Vec<usize> = (0..all.len()).filter(|i| ends(&all[*i].0)).collect();
            // A `given` and the goal that it is unique are one declaration.
            let found: BTreeSet<&str> = close.iter().map(|i| all[*i].0.as_str()).collect();
            close.retain(|i| all[*i].0.strip_suffix(GIVEN).is_none_or(|given| !found.contains(given)));
            close
        }
    };
    let names = |of: &[usize]| of.iter().map(|i| all[*i].0.as_str()).collect::<Vec<_>>().join(", ");
    Err(Stop::Environment(match close.as_slice() {
        [one] => return Ok(all.into_iter().nth(*one).expect("in range").1),
        [] if all.is_empty() => format!("no {what} `{asked}`: this design has none"),
        [] => {
            let some: Vec<usize> = (0..all.len().min(8)).collect();
            let more = if all.len() > some.len() { ", …" } else { "" };
            format!("no {what} `{asked}` in this design; there are {}{more}", names(&some))
        }
        many => format!("`{asked}` is ambiguous: it could be {}", names(many)),
    }))
}

/// [`pick`] where the ID is all there is to know.
pub(crate) fn id(what: &str, asked: &str, all: impl IntoIterator<Item = String>) -> Result<String, Stop> {
    let mut seen = BTreeSet::new();
    pick(what, asked, all.into_iter().filter(|id| seen.insert(id.clone())).map(|id| (id.clone(), id)).collect())
}

/// Something that evidence can be attached to or asked for.
pub(crate) fn declaration(m: &Model, asked: &str) -> Result<String, Stop> {
    if pudding_evidence::is_known(m, asked) {
        return Ok(asked.into());
    }
    id("claim or declaration", asked, pudding_evidence::known_ids(m))
}

/// Something that `--without` can withdraw.
pub(crate) fn support(m: &Model, asked: &str) -> Result<String, Stop> {
    let goals = m.claims.iter().filter(|c| c.kind == ClaimKind::Requires).map(|c| &c.declaration);
    let goals = goals.chain(m.methods.iter().flat_map(|x| &x.contract.requires).map(|c| &c.id));
    if let Some(r) = m.roles.iter().find(|r| r.id == asked) {
        let why = format!("`{asked}` says what the source means, so it cannot be withdrawn from it. Edit `uses` instead and check again");
        return Err(Stop::Environment(format!("{why} (`{}` as `{}`)", r.implementation, r.role)));
    }
    let found = id(
        "constraint, clause, policy, inventory or seal",
        asked,
        elements(m).into_iter().filter(|e| e.sort != Sort::Binding).map(|e| e.id),
    );
    // The verifier says better why a goal cannot be withdrawn.
    found.or_else(|e| if goals.into_iter().any(|g| g == asked) { Ok(asked.into()) } else { Err(e) })
}

/// Something that `pudding witness` can look for.
pub(crate) fn predicate(m: &Model, asked: &str) -> Result<String, Stop> {
    let claims = m.claims.iter().map(|c| c.declaration.clone());
    id("predicate or claim", asked, m.relations.iter().map(|r| r.path.clone()).chain(claims))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_first_then_a_unique_end() {
        let find = |asked: &str, all: &[&str]| match id("claim", asked, all.iter().map(|s| s.to_string())) {
            Ok(id) => id,
            Err(Stop::Environment(why)) => format!("error: {why}"),
            Err(e) => panic!("{e:?}"),
        };
        let one = ["services.Billing.Ledger.summary", "services.Billing.OldLedger.summary"];
        assert_eq!(find("Ledger.summary", &one), one[0]);
        assert_eq!(find("services.Billing.Ledger.summary", &one), one[0]);
        // Parts of a component do not count, nor does the middle of an ID.
        assert!(find("edger.summary", &one).contains("no claim"));
        assert!(find("Billing.Ledger", &one).contains("no claim"));
        let two = ["a.Ledger.summary", "b.Ledger.summary", "b.Ledger.total"];
        let why = find("Ledger.summary", &two);
        assert!(why.contains("ambiguous") && why.ends_with("a.Ledger.summary, b.Ledger.summary"), "{why}");
        assert_eq!(find("Ledger.summary", &["a.Ledger.summary", "Ledger.summary"]), "Ledger.summary");
        assert_eq!(find("#requires[1]", &["root#requires[1]", "Q#requires[1]"]), "root#requires[1]");
        assert_eq!(find("owner", &["Job.owner", "Job.owner#given"]), "Job.owner");
        assert_eq!(find("owner", &["Job.owner#given"]), "Job.owner#given");
        assert!(find("owner", &["Job.owner", "Task.owner#given"]).contains("ambiguous"));
    }
}
