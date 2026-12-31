//! Countermodels with few elements.
//!
//! Almost every query that Z3 does not answer about the unbounded encoding is a proof attempt that
//! has to fail, and has a countermodel of two or three elements per sort that instantiation from
//! models does not find. Over so few elements a quantifier is a
//! conjunction or disjunction, and what is left is easy.
//!
//! A model found here is a model of the original formulas: its elements are the values of the
//! constants, every constant is one of them, no function leads out of them, and each quantifier
//! was written out over all of them. That there is none says nothing, because a larger one may exist.
//! So the only answer that anybody may use is "there is a countermodel", which means what `sat` for
//! the original means: not proved. It is never shown to be reachable.

use pudding_smt::{Quantifier, Sort, Term, TermKind};
use std::collections::{BTreeMap, HashMap};

/// Elements per sort.
const ELEMENTS: usize = 3;

/// Instances of quantified formulas that are written out for one query.
const MOST: usize = 60_000;

/// These formulas over a universe of at most [`ELEMENTS`] elements per uninterpreted sort. `None` if
/// that is too large, or if functions could lead out of the universe.
pub(crate) fn confined<'a>(formulas: impl IntoIterator<Item = &'a Term>) -> Option<Vec<Term>> {
    let mut at = Confine { left: MOST, known: HashMap::new(), constants: BTreeMap::new() };
    let mut out = formulas.into_iter().map(|t| at.expand(t)).collect::<Option<Vec<Term>>>()?;
    for c in at.constants.into_values() {
        out.push(Term::or(elements(c.sort())?.into_iter().map(|e| Term::eq(c.clone(), e))));
    }
    Some(out)
}

struct Confine {
    left: usize,
    known: HashMap<Term, Term>,
    /// Constants of uninterpreted sorts, by name.
    constants: BTreeMap<String, Term>,
}

/// Everything that a variable of this sort can stand for.
fn elements(s: &Sort) -> Option<Vec<Term>> {
    Some(match s {
        Sort::Bool => vec![Term::tru(), Term::fals()],
        Sort::Uninterpreted(name) => {
            (0..ELEMENTS).map(|i| Term::constant(format!("element:{name}:{i}"), s.clone())).collect()
        }
        Sort::Enum(e) => e.constructors().iter().map(|c| Term::enum_value(e, c)).collect(),
    })
}

impl Confine {
    fn all(&mut self, items: &[Term]) -> Option<Vec<Term>> {
        items.iter().map(|t| self.expand(t)).collect()
    }

    fn expand(&mut self, t: &Term) -> Option<Term> {
        if let Some(done) = self.known.get(t) {
            return Some(done.clone());
        }
        let out = match t.kind() {
            TermKind::True | TermKind::False | TermKind::Constructor(..) | TermKind::Var(_) => t.clone(),
            TermKind::App(f, args) => {
                if matches!(f.result(), Sort::Uninterpreted(_)) {
                    if !args.is_empty() {
                        return None;
                    }
                    self.constants.insert(f.name().into(), t.clone());
                }
                Term::app(f, self.all(args)?)
            }
            TermKind::Not(a) => Term::not(self.expand(a)?),
            TermKind::And(items) => Term::and(self.all(items)?),
            TermKind::Or(items) => Term::or(self.all(items)?),
            TermKind::Implies(a, b) => Term::implies(self.expand(a)?, self.expand(b)?),
            TermKind::Xor(a, b) => Term::xor(self.expand(a)?, self.expand(b)?),
            TermKind::Eq(a, b) => Term::eq(self.expand(a)?, self.expand(b)?),
            TermKind::Distinct(items) => Term::distinct(self.all(items)?),
            TermKind::Ite(a, b, c) => Term::ite(self.expand(a)?, self.expand(b)?, self.expand(c)?),
            TermKind::Quant { quantifier, vars, body, .. } => {
                let mut rows: Vec<HashMap<_, _>> = vec![HashMap::new()];
                for v in vars {
                    let values = elements(&v.sort)?;
                    if rows.len() * values.len() > self.left {
                        return None;
                    }
                    let with = |row: &HashMap<_, _>, e: &Term| {
                        let mut row = row.clone();
                        row.insert(v.clone(), e.clone());
                        row
                    };
                    rows =
                        rows.iter().flat_map(|row| values.iter().map(|e| with(row, e)).collect::<Vec<_>>()).collect();
                }
                self.left -= rows.len();
                let copies = rows.iter().map(|row| self.expand(&body.substitute(row))).collect::<Option<Vec<_>>>()?;
                match quantifier {
                    Quantifier::Forall => Term::and(copies),
                    Quantifier::Exists => Term::or(copies),
                }
            }
        };
        self.known.insert(t.clone(), out.clone());
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::session::{Answer, Kind, Session};
    use pudding_smt::{FuncDecl, Var};
    use std::time::Duration;

    /// The answer for a universe of a few elements, if there is one.
    fn small(formulas: &[Term]) -> Option<Answer> {
        let mut s = Session::new(Kind::Small, Duration::from_secs(10), None).unwrap();
        for t in confined(formulas)? {
            s.assert(&t).unwrap();
        }
        Some(s.check(&|_| false, &[]).unwrap())
    }

    #[test]
    fn finds_what_is_there_and_claims_nothing_else() {
        let t = Sort::uninterpreted("T");
        let (x, y) = (Var::new("x", t.clone()), Var::new("y", t.clone()));
        let r = FuncDecl::predicate("r", [t.clone(), t.clone()]);
        let next = Term::forall([x.clone()], Term::exists([y.clone()], r.apply([x.term(), y.term()])));
        assert_eq!(small(&[next.clone()]), Some(Answer::Sat));
        // At least three elements, and at least four.
        let some = |n: usize| -> Vec<Term> { (0..n).map(|i| Term::constant(format!("c{i}"), t.clone())).collect() };
        assert_eq!(small(&[Term::distinct(some(3))]), Some(Answer::Sat));
        assert_eq!(small(&[Term::distinct(some(4))]), Some(Answer::Unsat));
        // A function leads to elements about which nothing was written out.
        let f = FuncDecl::new("f", [t.clone()], t.clone());
        let moved = Term::forall([x.clone()], Term::neq(f.apply([x.term()]), x.term()));
        assert_eq!(small(&[moved]), None);
        let many: Vec<Var> = (0..20).map(|i| Var::new(&format!("v{i}"), t.clone())).collect();
        let large = Term::forall(many.clone(), Term::or(many.windows(2).map(|w| r.apply([w[0].term(), w[1].term()]))));
        assert_eq!(small(&[large]), None);
    }
}
