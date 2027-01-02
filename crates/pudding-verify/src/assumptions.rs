//! What is marked `:: assumption`, and what stands under `--no-assumptions`.
//!
//! A marked clause is something that results rely on. `--no-assumptions` takes it away as a premise. It must not
//! take away behaviour or a duty with it, or a design could be accepted because what it does wrong is assumed. So
//! there are two classes of clauses:
//!
//! - A *restriction* only forbids. Without it the design can do more, and the analysis is made again without it.
//! - A *grant or demand* lets somebody do something or makes them do it. It stays in the model, and whatever is
//!   proved with it counts as not shown. Proofs do not name all that they use, so the analysis is also made
//!   without these clauses, and without all that is marked, since one mark of each class can stand in for the
//!   other. These can only refuse. What they find is no fact about the design, so whatever is worse there is
//!   `Unsupported` and not refuted.
//!
//! Even without a restriction something can become possible that the design owes. What a plain check refuses is
//! therefore refused here as well: of all the analyses the worst answer stands.

use crate::result::{Check, *};
use pudding_sema::core::*;
use pudding_util::Span;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Class {
    Restriction,
    /// Without it the design does less or owes less.
    GrantOrDemand,
    /// Nothing rests on a goal, so the mark changes nothing (W2002).
    Goal,
}

struct Mark<'m> {
    id: &'m str,
    class: Class,
    reason: &'m str,
    span: Span,
}

/// Every mark once, whatever kind of clause it is on.
fn marked(m: &Model) -> Vec<Mark<'_>> {
    use Class::*;
    struct Marks<'m>(Vec<Mark<'m>>, BTreeSet<&'m str>);
    impl<'m> Marks<'m> {
        fn add(&mut self, class: Class, id: &'m str, reason: &'m Option<String>, span: Span) {
            if let Some(reason) = reason.as_deref().filter(|_| !self.1.contains(id)) {
                self.1.insert(id);
                self.0.push(Mark { id, class, reason, span });
            }
        }
        fn clauses<T>(&mut self, class: Class, all: &'m [Clause<T>]) {
            all.iter().for_each(|c| self.add(class, &c.id, &c.assumption, c.span));
        }
        fn policies(&mut self, all: &'m [Policy]) {
            for p in all.iter().filter(|p| !p.dormant) {
                let class = if p.kind == PolicyKind::Permits { GrantOrDemand } else { Restriction };
                self.add(class, &p.id, &p.assumption, p.span);
            }
        }
    }
    let mut out = Marks(vec![], BTreeSet::new());
    for c in &m.claims {
        let class = if c.kind == ClaimKind::Ensures { Restriction } else { Goal };
        out.add(class, &c.id, &c.assumption, c.span);
    }
    for x in &m.methods {
        // Every kind is named, so that a new one has to be given a class. A `requires` is a goal.
        let Contract {
            accepts,
            rejects,
            ensures,
            requires: _,
            returns,
            frames,
            calls,
            emissions,
            bounds,
            restrictions,
            policies,
        } = &x.contract;
        out.clauses(GrantOrDemand, accepts);
        out.clauses(Restriction, rejects);
        out.clauses(Restriction, ensures);
        out.clauses(Restriction, returns);
        out.clauses(Restriction, frames);
        out.clauses(GrantOrDemand, calls);
        out.clauses(GrantOrDemand, emissions);
        out.clauses(Restriction, bounds);
        out.clauses(Restriction, restrictions);
        out.policies(policies);
    }
    out.policies(&m.policies);
    m.inventories.iter().for_each(|i| out.add(Restriction, &i.id, &i.assumption, i.span));
    m.seals.iter().for_each(|s| out.add(Restriction, &s.id, &s.assumption, s.span));
    out.0
}

pub(crate) fn listed(m: &Model) -> Vec<Assumption> {
    let one = |a: Mark| Assumption { id: a.id.into(), reason: a.reason.into(), span: a.span };
    marked(m).into_iter().map(one).collect()
}

/// Ids of the marked premises of either class.
pub(crate) fn premises(m: &Model) -> BTreeSet<&str> {
    marked(m).into_iter().filter(|a| a.class != Class::Goal).map(|a| a.id).collect()
}

/// Ids of the marked restrictions, which `--no-assumptions` withdraws.
pub(crate) fn restrictions(m: &Model) -> BTreeSet<&str> {
    marked(m).into_iter().filter(|a| a.class == Class::Restriction).map(|a| a.id).collect()
}

/// Ids of the marked clauses that grant or demand something.
pub(crate) fn grants_and_demands(m: &Model) -> BTreeSet<String> {
    marked(m).into_iter().filter(|a| a.class == Class::GrantOrDemand).map(|a| a.id.to_string()).collect()
}

/// The outcomes of a design that has marks.
pub(crate) struct Analyses {
    /// Of the design as it is.
    pub plain: Outcome,
    /// Without the marked restrictions, if there are any.
    pub unrestricted: Option<Outcome>,
    /// Without the marked grants and demands, if there are any.
    pub ungranted: Option<Outcome>,
    /// Without anything that is marked, if there are marks of both classes.
    pub unmarked: Option<Outcome>,
}

/// The outcome under `--no-assumptions`.
pub(crate) fn strict(m: &Model, all: Analyses) -> Outcome {
    let Analyses { plain, unrestricted, ungranted, unmarked } = all;
    let kept = grants_and_demands(m);
    let mut out = without_proofs_by(&kept, plain, unrestricted);
    if let Some(other) = ungranted {
        out = refused_without(&kept, out, other);
    }
    if let Some(other) = unmarked {
        let all = premises(m).into_iter().map(String::from).collect();
        out = refused_without(&all, out, other);
    }
    out
}

/// `out`, where whatever is worse in `other`, the outcome without the clauses `ids`, is not shown.
fn refused_without(ids: &BTreeSet<String>, mut out: Outcome, other: Outcome) -> Outcome {
    const WHY: &str = "it is not established without what is marked as an assumption";
    let text = relies("it", "one of the assumptions", ids);
    let refuse = |c: &mut ClaimResult| {
        c.vacuity = None;
        c.judge("assumptions", Status::Inconclusive, WHY);
        c.unsupported(Limitation::new(Limit::Assumption, text.clone()));
    };
    let check = |mine: &mut Check, other: &Check| {
        if is_good(mine.status) && !is_good(other.status) {
            *mine = Check::new(Status::Inconclusive, format!("{text} ({})", Limit::Assumption.code()));
        }
    };
    check(&mut out.consistency, &other.consistency);
    if is_bounded_by(&out, &other) {
        out.feasibility = other.feasibility.clone();
    }
    check(&mut out.feasibility, &other.feasibility);
    for (mine, other) in out.dependency_checks.iter_mut().zip(&other.dependency_checks) {
        check(&mut mine.check, &other.check);
    }
    for c in other.claims.iter().filter(|c| badness(c) > 0) {
        match out.claims.iter_mut().find(|x| x.id == c.id) {
            Some(mine) if badness(mine) > 0 => {}
            Some(mine) => refuse(mine),
            // An action is listed only if something is wrong with it.
            None => {
                let mut r = ClaimResult::new(&c.id, c.kind, &c.text, c.span);
                refuse(&mut r);
                out.claims.push(r);
            }
        }
    }
    out.unbounded.retain(|path| other.unbounded.contains(path));
    out.feasibility_bound = bound(&out.feasibility, out.feasibility_bound, other.feasibility_bound);
    out.solver.checks += other.solver.checks;
    out
}

/// The worse of the first two analyses, without the proofs that name one of the clauses `kept`.
fn without_proofs_by(kept: &BTreeSet<String>, plain: Outcome, less: Option<Outcome>) -> Outcome {
    let uses = |supports: &[String]| supports.iter().filter(|id| kept.contains(*id)).cloned().collect::<BTreeSet<_>>();

    // What each proof in either analysis owes to a clause that stays.
    let mut owed: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for o in std::iter::once(&plain).chain(&less) {
        for c in o.claims.iter().filter(|c| is_satisfied(c)) {
            owed.entry(c.id.clone()).or_default().extend(uses(&c.supports));
        }
    }

    let mut out = match less {
        Some(less) => worse(plain, less),
        None => plain,
    };
    for c in out.claims.iter_mut().filter(|c| is_satisfied(c)) {
        if let Some(ids) = owed.get(&c.id).filter(|ids| !ids.is_empty()) {
            let named: BTreeSet<String> = ids.iter().chain(&c.assumptions_relied_on).cloned().collect();
            c.assumptions_relied_on = named.into_iter().collect();
            c.vacuity = None;
            c.judge("assumptions", Status::Inconclusive, "what is marked as an assumption does not count");
            c.unsupported(Limitation::new(Limit::Assumption, relies("its proof", "the assumptions", ids)));
        }
    }
    out
}

fn relies(what: &str, several: &str, ids: &BTreeSet<String>) -> String {
    let all: Vec<&str> = ids.iter().map(String::as_str).collect();
    format!("{what} relies on {} {}", if all.len() == 1 { "the assumption" } else { several }, all.join(", "))
}

fn is_satisfied(c: &ClaimResult) -> bool {
    matches!(c.verdict, Some(Verdict::Satisfied(_)))
}

fn is_good(s: Status) -> bool {
    matches!(s, Status::Passed | Status::NotApplicable)
}

/// Up to how many objects per type two analyses together show that actions can finish. Both search equally far.
fn bound(feasibility: &Check, one: Option<u32>, other: Option<u32>) -> Option<u32> {
    one.or(other).filter(|_| is_good(feasibility.status))
}

/// Actions can finish by both analyses, which `o` proves of all of them and `other` of some. Then the text of
/// `other` says what both show.
fn is_bounded_by(o: &Outcome, other: &Outcome) -> bool {
    let good = is_good(o.feasibility.status) && is_good(other.feasibility.status);
    good && o.feasibility_bound.is_none() && other.feasibility_bound.is_some()
}

/// How bad a verdict is. A constraint has none unless it is part of a contradiction.
fn badness(c: &ClaimResult) -> u8 {
    match c.verdict {
        None | Some(Verdict::Satisfied(_)) => 0,
        Some(Verdict::Unsupported) => 1,
        Some(Verdict::Violated(_) | Verdict::Conflicted) => 2,
    }
}

/// Everything that one of the two outcomes refuses. Where they are equally bad, that of the design as it is.
fn worse(plain: Outcome, less: Outcome) -> Outcome {
    fn check(plain: Check, less: Check) -> Check {
        let bad = |c: &Check| match c.status {
            Status::Failed => 2,
            s if is_good(s) => 0,
            _ => 1,
        };
        if bad(&plain) > 0 && bad(&plain) >= bad(&less) {
            plain
        } else {
            less
        }
    }
    fn union(mut a: Vec<String>, b: Vec<String>) -> Vec<String> {
        a.extend(b);
        a.sort();
        a.dedup();
        a
    }
    let both = |a: &[String], b: Vec<String>| b.into_iter().filter(|x| a.contains(x)).collect::<Vec<_>>();

    let searched = is_bounded_by(&less, &plain);
    let mut claims = plain.claims;
    for c in less.claims {
        match claims.iter_mut().find(|p| p.id == c.id) {
            Some(p) if badness(p) > 0 && badness(p) >= badness(&c) => {}
            Some(p) => *p = c,
            None => claims.push(c),
        }
    }
    // An action is listed only if something is wrong with it. They stay behind the claims.
    claims.sort_by_key(|c| Reverse(c.kind != Kind::Method));
    let mut others = less.dependency_checks.into_iter();
    let dependency_checks = plain.dependency_checks.into_iter().map(|p| match others.next() {
        Some(l) => DependencyCheck { check: check(p.check, l.check), ..l },
        None => p,
    });
    let feasibility = if searched { plain.feasibility } else { check(plain.feasibility, less.feasibility) };
    let feasibility_bound = bound(&feasibility, plain.feasibility_bound, less.feasibility_bound);
    Outcome {
        consistency: check(plain.consistency, less.consistency),
        feasibility,
        stuck: union(plain.stuck, less.stuck),
        no_success: less.no_success,
        unbounded: both(&plain.unbounded, less.unbounded),
        feasibility_bound,
        usability: less.usability,
        claims,
        dependency_checks: dependency_checks.collect(),
        not_applicable: plain.not_applicable,
        assumptions: plain.assumptions,
        solver: SolverInfo { checks: plain.solver.checks + less.solver.checks, ..plain.solver },
    }
}
