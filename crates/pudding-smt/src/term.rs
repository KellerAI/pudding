//! Sorts, declarations and terms.
//!
//! Terms are immutable trees with shared nodes: cloning is a reference count, and hash,
//! size and free variables are computed once per node. Smart constructors check sorts
//! (a mismatch is a bug in the caller and panics) and simplify trivial cases.

use std::collections::{HashMap, HashSet};
use std::fmt::{self, Write};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use crate::symbol::encode;

/// A finite enumeration datatype. Its constructors are distinct and exhaustive.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct EnumSort(Arc<(String, Vec<String>)>);

impl EnumSort {
    /// # Panics
    /// If there are no constructors or one is repeated.
    pub fn new<S: Into<String>>(name: impl Into<String>, constructors: impl IntoIterator<Item = S>) -> EnumSort {
        let (name, constructors) = (name.into(), constructors.into_iter().map(Into::into).collect::<Vec<String>>());
        assert!(!constructors.is_empty(), "enumeration {name} has no constructors");
        let unique: HashSet<&String> = constructors.iter().collect();
        assert_eq!(unique.len(), constructors.len(), "enumeration {name} repeats a constructor");
        EnumSort(Arc::new((name, constructors)))
    }
    pub fn name(&self) -> &str {
        &self.0 .0
    }
    pub fn constructors(&self) -> &[String] {
        &self.0 .1
    }
    pub fn sort(&self) -> Sort {
        Sort::Enum(self.clone())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    Bool,
    Uninterpreted(Arc<str>),
    Enum(EnumSort),
}

impl Sort {
    pub fn uninterpreted(name: &str) -> Sort {
        Sort::Uninterpreted(name.into())
    }
    pub fn name(&self) -> &str {
        match self {
            Sort::Bool => "Bool",
            Sort::Uninterpreted(n) => n,
            Sort::Enum(e) => e.name(),
        }
    }
}

/// SMT-LIB spelling.
impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Sort::Bool => f.write_str("Bool"),
            _ => f.write_str(&encode(self.name())),
        }
    }
}

/// A declared function, predicate (`result` is Bool) or constant (no parameters).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FuncDecl(Arc<(String, Vec<Sort>, Sort)>);

impl FuncDecl {
    pub fn new(name: impl Into<String>, params: impl IntoIterator<Item = Sort>, result: Sort) -> FuncDecl {
        FuncDecl(Arc::new((name.into(), params.into_iter().collect(), result)))
    }
    pub fn predicate(name: impl Into<String>, params: impl IntoIterator<Item = Sort>) -> FuncDecl {
        FuncDecl::new(name, params, Sort::Bool)
    }
    pub fn constant(name: impl Into<String>, sort: Sort) -> FuncDecl {
        FuncDecl::new(name, [], sort)
    }
    pub fn name(&self) -> &str {
        &self.0 .0
    }
    pub fn params(&self) -> &[Sort] {
        &self.0 .1
    }
    pub fn result(&self) -> &Sort {
        &self.0 .2
    }
    /// Shorthand for [`Term::app`].
    pub fn apply(&self, args: impl IntoIterator<Item = Term>) -> Term {
        Term::app(self, args)
    }
}

/// A variable for a quantifier to bind. Declared constants are not variables: they are
/// applications of a [`FuncDecl`] without parameters.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Var {
    pub name: Arc<str>,
    pub sort: Sort,
}

impl Var {
    pub fn new(name: &str, sort: Sort) -> Var {
        Var { name: name.into(), sort }
    }
    pub fn term(&self) -> Term {
        Term::var(self)
    }
}

/// Deterministic supply of distinct bound-variable names: `x!0`, `y!1`, …
#[derive(Clone, Debug, Default)]
pub struct FreshNames {
    next: u64,
}

impl FreshNames {
    pub fn new() -> FreshNames {
        FreshNames::default()
    }
    pub fn var(&mut self, prefix: &str, sort: Sort) -> Var {
        let name = format!("{prefix}!{}", self.next);
        self.next += 1;
        Var::new(&name, sort)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Quantifier {
    Forall,
    Exists,
}

#[derive(Debug, PartialEq, Eq, Hash)]
pub enum TermKind {
    True,
    False,
    Var(Var),
    App(FuncDecl, Vec<Term>),
    /// A constructor of an enumeration, by index.
    Constructor(EnumSort, usize),
    Not(Term),
    And(Vec<Term>),
    Or(Vec<Term>),
    Implies(Term, Term),
    Xor(Term, Term),
    /// Equality at any sort; at Bool it is `iff`.
    Eq(Term, Term),
    Distinct(Vec<Term>),
    Ite(Term, Term, Term),
    Quant {
        quantifier: Quantifier,
        vars: Vec<Var>,
        body: Term,
        patterns: Vec<Vec<Term>>,
    },
}

struct Node {
    kind: TermKind,
    sort: Sort,
    hash: u64,
    size: u64,
    free: Arc<[Var]>,
}

#[derive(Clone)]
pub struct Term(Arc<Node>);

impl PartialEq for Term {
    fn eq(&self, other: &Term) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || (self.0.hash == other.0.hash && self.0.kind == other.0.kind)
    }
}
impl Eq for Term {}
impl Hash for Term {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.hash);
    }
}

pub type Substitution = HashMap<Var, Term>;

impl Term {
    fn new(kind: TermKind, sort: Sort) -> Term {
        // Fixed keys, so hashes do not vary between runs.
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        kind.hash(&mut hasher);
        let size = kind.children().iter().fold(1u64, |n, t| n.saturating_add(t.size()));
        let free = free_vars_of(&kind);
        Term(Arc::new(Node { kind, sort, hash: hasher.finish(), size, free }))
    }

    pub fn kind(&self) -> &TermKind {
        &self.0.kind
    }
    pub fn sort(&self) -> &Sort {
        &self.0.sort
    }
    /// Number of nodes of the printed tree; shared subterms count every time. Saturates.
    pub fn size(&self) -> u64 {
        self.0.size
    }
    /// Unbound variables in order of first occurrence.
    pub fn free_vars(&self) -> &[Var] {
        &self.0.free
    }
    pub fn is_true(&self) -> bool {
        matches!(self.kind(), TermKind::True)
    }
    pub fn is_false(&self) -> bool {
        matches!(self.kind(), TermKind::False)
    }
    /// A Boolean constant or its negation, which is what `check-sat-assuming` accepts.
    pub fn is_literal(&self) -> bool {
        match self.kind() {
            TermKind::Not(t) => t.is_bool_constant(),
            _ => self.is_bool_constant(),
        }
    }
    fn is_bool_constant(&self) -> bool {
        matches!(self.kind(), TermKind::App(f, args) if args.is_empty() && *f.result() == Sort::Bool)
    }

    #[track_caller]
    fn expect_bool(&self) {
        assert!(*self.sort() == Sort::Bool, "expected a Bool term, got {self} of sort {}", self.sort());
    }

    // ----- leaves and applications -----

    pub fn tru() -> Term {
        thread_local!(static TRUE: Term = Term::new(TermKind::True, Sort::Bool));
        TRUE.with(Term::clone)
    }
    pub fn fals() -> Term {
        thread_local!(static FALSE: Term = Term::new(TermKind::False, Sort::Bool));
        FALSE.with(Term::clone)
    }
    pub fn bool(b: bool) -> Term {
        if b {
            Term::tru()
        } else {
            Term::fals()
        }
    }
    pub fn var(v: &Var) -> Term {
        Term::new(TermKind::Var(v.clone()), v.sort.clone())
    }
    /// The constant `name`; declare it with [`FuncDecl::constant`] of the same name and sort.
    pub fn constant(name: impl Into<String>, sort: Sort) -> Term {
        Term::app(&FuncDecl::constant(name, sort), [])
    }
    pub fn bool_const(name: impl Into<String>) -> Term {
        Term::constant(name, Sort::Bool)
    }
    /// # Panics
    /// If the arguments do not match the declaration.
    #[track_caller]
    pub fn app(f: &FuncDecl, args: impl IntoIterator<Item = Term>) -> Term {
        let args: Vec<Term> = args.into_iter().collect();
        assert!(
            args.len() == f.params().len() && args.iter().zip(f.params()).all(|(a, p)| a.sort() == p),
            "{} takes ({}), applied to ({})",
            f.name(),
            f.params().iter().map(Sort::name).collect::<Vec<_>>().join(" "),
            args.iter().map(|a| a.sort().name()).collect::<Vec<_>>().join(" "),
        );
        Term::new(TermKind::App(f.clone(), args), f.result().clone())
    }
    /// # Panics
    /// If `constructor` does not belong to `sort`.
    #[track_caller]
    pub fn enum_value(sort: &EnumSort, constructor: &str) -> Term {
        let index = sort.constructors().iter().position(|c| c == constructor);
        let index = index.unwrap_or_else(|| panic!("{} has no constructor {constructor}", sort.name()));
        Term::new(TermKind::Constructor(sort.clone(), index), sort.sort())
    }

    // ----- connectives -----

    #[allow(clippy::should_implement_trait)]
    #[track_caller]
    pub fn not(t: Term) -> Term {
        t.expect_bool();
        match t.kind() {
            TermKind::True => Term::fals(),
            TermKind::False => Term::tru(),
            TermKind::Not(inner) => inner.clone(),
            _ => Term::new(TermKind::Not(t), Sort::Bool),
        }
    }

    /// Conjunction. Nested conjunctions are flattened, `true` and repeats dropped; `false`
    /// or a complementary pair gives `false`; no conjuncts give `true`.
    #[track_caller]
    pub fn and(terms: impl IntoIterator<Item = Term>) -> Term {
        Term::junction(terms, true)
    }
    /// Disjunction, dual to [`Term::and`].
    #[track_caller]
    pub fn or(terms: impl IntoIterator<Item = Term>) -> Term {
        Term::junction(terms, false)
    }

    #[track_caller]
    fn junction(terms: impl IntoIterator<Item = Term>, conj: bool) -> Term {
        let mut out: Vec<Term> = Vec::new();
        let mut seen: HashSet<Term> = HashSet::new();
        // Returns true when the whole junction collapses to its absorbing element.
        let mut add = |t: &Term| -> bool {
            if t.is_true() || t.is_false() {
                return t.is_true() != conj;
            }
            if seen.contains(&Term::not(t.clone())) {
                return true;
            }
            if seen.insert(t.clone()) {
                out.push(t.clone());
            }
            false
        };
        for t in terms {
            t.expect_bool();
            let collapsed = match t.kind() {
                TermKind::And(inner) if conj => inner.iter().any(&mut add),
                TermKind::Or(inner) if !conj => inner.iter().any(&mut add),
                _ => add(&t),
            };
            if collapsed {
                return Term::bool(!conj);
            }
        }
        match out.len() {
            0 => Term::bool(conj),
            1 => out.swap_remove(0),
            _ => Term::new(if conj { TermKind::And(out) } else { TermKind::Or(out) }, Sort::Bool),
        }
    }

    #[track_caller]
    pub fn implies(a: Term, b: Term) -> Term {
        a.expect_bool();
        b.expect_bool();
        if a.is_false() || b.is_true() || a == b {
            Term::tru()
        } else if a.is_true() {
            b
        } else if b.is_false() {
            Term::not(a)
        } else {
            Term::new(TermKind::Implies(a, b), Sort::Bool)
        }
    }

    #[track_caller]
    pub fn iff(a: Term, b: Term) -> Term {
        a.expect_bool();
        Term::eq(a, b)
    }

    #[track_caller]
    pub fn xor(a: Term, b: Term) -> Term {
        a.expect_bool();
        b.expect_bool();
        if a == b {
            Term::fals()
        } else if a.is_false() {
            b
        } else if b.is_false() {
            a
        } else if a.is_true() {
            Term::not(b)
        } else if b.is_true() {
            Term::not(a)
        } else {
            Term::new(TermKind::Xor(a, b), Sort::Bool)
        }
    }

    /// Equality at any sort.
    #[allow(clippy::should_implement_trait)]
    #[track_caller]
    pub fn eq(a: Term, b: Term) -> Term {
        assert!(a.sort() == b.sort(), "{a} : {} compared with {b} : {}", a.sort(), b.sort());
        if a == b {
            return Term::tru();
        }
        match (a.kind(), b.kind()) {
            (TermKind::Constructor(..), TermKind::Constructor(..)) => Term::fals(),
            (TermKind::True, _) => b,
            (_, TermKind::True) => a,
            (TermKind::False, _) => Term::not(b),
            (_, TermKind::False) => Term::not(a),
            _ => Term::new(TermKind::Eq(a, b), Sort::Bool),
        }
    }
    #[track_caller]
    pub fn neq(a: Term, b: Term) -> Term {
        Term::not(Term::eq(a, b))
    }

    /// Pairwise distinct; `true` for fewer than two terms.
    #[track_caller]
    pub fn distinct(terms: impl IntoIterator<Item = Term>) -> Term {
        let mut terms: Vec<Term> = terms.into_iter().collect();
        if let Some(t) = terms.iter().find(|t| t.sort() != terms[0].sort()) {
            panic!("distinct over sorts {} and {}", terms[0].sort(), t.sort());
        }
        if terms.len() < 2 {
            return Term::tru();
        }
        if terms.iter().collect::<HashSet<_>>().len() < terms.len() {
            return Term::fals();
        }
        if terms.len() == 2 {
            let b = terms.swap_remove(1);
            return Term::neq(terms.swap_remove(0), b);
        }
        if terms.iter().all(|t| matches!(t.kind(), TermKind::Constructor(..))) {
            return Term::tru();
        }
        Term::new(TermKind::Distinct(terms), Sort::Bool)
    }

    #[track_caller]
    pub fn ite(cond: Term, then: Term, other: Term) -> Term {
        cond.expect_bool();
        assert!(then.sort() == other.sort(), "ite branches have sorts {} and {}", then.sort(), other.sort());
        if cond.is_true() || then == other {
            return then;
        }
        if cond.is_false() {
            return other;
        }
        match (then.kind(), other.kind()) {
            (TermKind::True, TermKind::False) => return cond,
            (TermKind::False, TermKind::True) => return Term::not(cond),
            _ => {}
        }
        let sort = then.sort().clone();
        Term::new(TermKind::Ite(cond, then, other), sort)
    }

    // ----- quantifiers -----

    #[track_caller]
    pub fn forall(vars: impl IntoIterator<Item = Var>, body: Term) -> Term {
        Term::quantified(Quantifier::Forall, vars, body, Vec::new())
    }
    #[track_caller]
    pub fn exists(vars: impl IntoIterator<Item = Var>, body: Term) -> Term {
        Term::quantified(Quantifier::Exists, vars, body, Vec::new())
    }

    /// General form with instantiation patterns; each inner list is one multi-pattern.
    ///
    /// Variables that occur in neither body nor patterns are dropped (sorts are never
    /// empty). A bound name that would capture a declared symbol, or a free variable of
    /// the same name and another sort, is renamed.
    ///
    /// # Panics
    /// If two variables share a name or the body is not Boolean.
    #[track_caller]
    pub fn quantified(
        quantifier: Quantifier,
        vars: impl IntoIterator<Item = Var>,
        body: Term,
        patterns: Vec<Vec<Term>>,
    ) -> Term {
        body.expect_bool();
        let mut vars: Vec<Var> = vars.into_iter().collect();
        let names: HashSet<Arc<str>> = vars.iter().map(|v| v.name.clone()).collect();
        assert_eq!(names.len(), vars.len(), "a quantifier binds the same name twice");
        if body.is_true() || body.is_false() {
            return body;
        }
        let parts = || std::iter::once(&body).chain(patterns.iter().flatten());
        let free: HashSet<&Var> = parts().flat_map(|t| t.free_vars()).collect();
        vars.retain(|v| free.contains(v));
        if vars.is_empty() {
            return body;
        }
        let mut taken: HashSet<String> = HashSet::new();
        let mut visited = HashSet::new();
        for t in parts() {
            t.collect_symbols(&mut visited, &mut taken);
        }
        taken.extend(free.iter().filter(|v| !vars.contains(v)).map(|v| v.name.to_string()));
        let clashing: HashSet<Arc<str>> = names.into_iter().filter(|n| taken.contains(&**n)).collect();
        if vars.iter().any(|v| clashing.contains(&v.name)) {
            taken.extend(vars.iter().map(|v| v.name.to_string()));
            let map = rename_clashing(&mut vars, &clashing, &mut taken);
            let body = body.substitute(&map);
            let patterns = patterns.iter().map(|p| p.iter().map(|t| t.substitute(&map)).collect()).collect();
            // The new names are unused, so this ends after one step.
            return Term::quantified(quantifier, vars, body, patterns);
        }
        Term::new(TermKind::Quant { quantifier, vars, body, patterns }, Sort::Bool)
    }

    /// Names of the functions, constants and constructors that occur in the term.
    fn collect_symbols(&self, visited: &mut HashSet<*const Node>, out: &mut HashSet<String>) {
        if !visited.insert(Arc::as_ptr(&self.0)) {
            return;
        }
        match self.kind() {
            TermKind::App(f, _) => {
                out.insert(f.name().to_string());
            }
            TermKind::Constructor(s, i) => {
                out.insert(s.constructors()[*i].clone());
            }
            _ => {}
        }
        for c in self.kind().children() {
            c.collect_symbols(visited, out);
        }
    }

    // ----- substitution -----

    /// Replace free variables simultaneously, renaming bound variables to avoid capture.
    ///
    /// # Panics
    /// If a replacement has a different sort from its variable.
    #[track_caller]
    pub fn substitute(&self, map: &Substitution) -> Term {
        for (v, t) in map {
            assert!(v.sort == *t.sort(), "{} : {} replaced by a term of sort {}", v.name, v.sort, t.sort());
        }
        self.subst(map, &mut HashMap::new())
    }

    fn subst(&self, map: &Substitution, memo: &mut HashMap<*const Node, Term>) -> Term {
        if !self.free_vars().iter().any(|v| map.contains_key(v)) {
            return self.clone();
        }
        if let Some(done) = memo.get(&Arc::as_ptr(&self.0)) {
            return done.clone();
        }
        let mut go = |t: &Term| t.subst(map, memo);
        let out = match self.kind() {
            TermKind::True | TermKind::False | TermKind::Constructor(..) => self.clone(),
            TermKind::Var(v) => map[v].clone(),
            TermKind::App(f, args) => Term::app(f, args.iter().map(go)),
            TermKind::Not(t) => Term::not(go(t)),
            TermKind::And(ts) => Term::and(ts.iter().map(go)),
            TermKind::Or(ts) => Term::or(ts.iter().map(go)),
            TermKind::Implies(a, b) => Term::implies(go(a), go(b)),
            TermKind::Xor(a, b) => Term::xor(go(a), go(b)),
            TermKind::Eq(a, b) => Term::eq(go(a), go(b)),
            TermKind::Distinct(ts) => Term::distinct(ts.iter().map(go)),
            TermKind::Ite(c, a, b) => Term::ite(go(c), go(a), go(b)),
            TermKind::Quant { quantifier, vars, body, patterns } => {
                // Only the replacements that apply here matter; `self.free` excludes `vars`.
                let mut inner: Substitution =
                    self.free_vars().iter().filter_map(|v| Some((v.clone(), map.get(v)?.clone()))).collect();
                let mut taken: HashSet<String> =
                    inner.values().flat_map(|t| t.free_vars()).map(|v| v.name.to_string()).collect();
                let mut vars = vars.clone();
                if vars.iter().any(|v| taken.contains(&*v.name)) {
                    let clashing = taken.iter().map(|n| Arc::from(n.as_str())).collect();
                    taken.extend(self.free_vars().iter().chain(&vars).map(|v| v.name.to_string()));
                    inner.extend(rename_clashing(&mut vars, &clashing, &mut taken));
                }
                // A new map needs a new memo.
                let mut memo = HashMap::new();
                let body = body.subst(&inner, &mut memo);
                let patterns =
                    patterns.iter().map(|p| p.iter().map(|t| t.subst(&inner, &mut memo)).collect()).collect();
                Term::quantified(*quantifier, vars, body, patterns)
            }
        };
        memo.insert(Arc::as_ptr(&self.0), out.clone());
        out
    }

    // ----- printing -----

    /// The name bound to it, if there is one, or else its text.
    fn print_in(&self, out: &mut String, names: &HashMap<&Term, usize>) {
        // Looking a term up may compare it with another.
        match if names.is_empty() { None } else { names.get(self) } {
            Some(n) => drop(write!(out, "{}", shared_name(*n))),
            _ => self.print(out, names),
        }
    }

    fn print(&self, out: &mut String, names: &HashMap<&Term, usize>) {
        fn list<'a>(
            out: &mut String,
            names: &HashMap<&Term, usize>,
            head: &str,
            items: impl IntoIterator<Item = &'a Term>,
        ) {
            out.push('(');
            out.push_str(head);
            for t in items {
                out.push(' ');
                t.print_in(out, names);
            }
            out.push(')');
        }
        match self.kind() {
            TermKind::True => out.push_str("true"),
            TermKind::False => out.push_str("false"),
            TermKind::Var(v) => out.push_str(&encode(&v.name)),
            TermKind::App(f, args) if args.is_empty() => out.push_str(&encode(f.name())),
            TermKind::App(f, args) => list(out, names, &encode(f.name()), args),
            TermKind::Constructor(s, i) => out.push_str(&encode(&s.constructors()[*i])),
            TermKind::Not(t) => list(out, names, "not", [t]),
            TermKind::And(ts) => list(out, names, "and", ts),
            TermKind::Or(ts) => list(out, names, "or", ts),
            TermKind::Implies(a, b) => list(out, names, "=>", [a, b]),
            TermKind::Xor(a, b) => list(out, names, "xor", [a, b]),
            TermKind::Eq(a, b) => list(out, names, "=", [a, b]),
            TermKind::Distinct(ts) => list(out, names, "distinct", ts),
            TermKind::Ite(c, a, b) => list(out, names, "ite", [c, a, b]),
            TermKind::Quant { quantifier, vars, body, patterns } => {
                out.push_str(match quantifier {
                    Quantifier::Forall => "(forall (",
                    Quantifier::Exists => "(exists (",
                });
                for (i, v) in vars.iter().enumerate() {
                    let space = if i > 0 { " " } else { "" };
                    let _ = write!(out, "{space}({} {})", encode(&v.name), v.sort);
                }
                out.push_str(") ");
                if patterns.is_empty() {
                    body.print_in(out, names);
                } else {
                    out.push_str("(! ");
                    body.print_in(out, names);
                    for p in patterns {
                        out.push_str(" :pattern ");
                        let texts: Vec<String> = p.iter().map(Term::to_string).collect();
                        let _ = write!(out, "({})", texts.join(" "));
                    }
                    out.push(')');
                }
                out.push(')');
            }
        }
    }

    /// SMT-LIB text in which a large subterm that occurs more than once is written once and bound by
    /// `let`. The solver reads it as the same term.
    pub fn to_shared_text(&self) -> String {
        let mut out = String::new();
        if self.size() < 2 * WORTH_A_NAME {
            self.print(&mut out, &HashMap::new());
            return out;
        }
        // Children come before parents in `order`.
        let (mut seen, mut order) = (HashMap::<&Term, usize>::new(), vec![]);
        let mut open = vec![(self, false)];
        while let Some((t, done)) = open.pop() {
            if done {
                order.push(t);
                continue;
            }
            if t.size() < WORTH_A_NAME {
                continue;
            }
            let count = seen.entry(t).or_insert(0);
            *count += 1;
            if *count == 1 {
                open.push((t, true));
                open.extend(t.kind().children().into_iter().map(|t| (t, false)));
            }
        }
        let mut names: HashMap<&Term, usize> = HashMap::new();
        for t in order {
            if seen[t] > 1 && t.0.free.is_empty() {
                let _ = write!(out, "(let (({} ", shared_name(names.len()));
                t.print(&mut out, &names);
                out.push_str(")) ");
                names.insert(t, names.len());
            }
        }
        self.print(&mut out, &names);
        out.extend(std::iter::repeat_n(')', names.len()));
        out
    }
}

/// The name of a shared subterm. [`encode`] never writes a `%` that no code follows.
fn shared_name(n: usize) -> String {
    format!("|esc%%{n}|")
}

/// Subterms of at least this size get a name.
const WORTH_A_NAME: u64 = 8;

/// SMT-LIB text.
impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut out = String::new();
        self.print(&mut out, &HashMap::new());
        f.write_str(&out)
    }
}
impl fmt::Debug for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl TermKind {
    /// Direct subterms, patterns included.
    pub fn children(&self) -> Vec<&Term> {
        match self {
            TermKind::True | TermKind::False | TermKind::Var(_) | TermKind::Constructor(..) => Vec::new(),
            TermKind::App(_, ts) | TermKind::And(ts) | TermKind::Or(ts) | TermKind::Distinct(ts) => ts.iter().collect(),
            TermKind::Not(t) => vec![t],
            TermKind::Implies(a, b) | TermKind::Xor(a, b) | TermKind::Eq(a, b) => vec![a, b],
            TermKind::Ite(a, b, c) => vec![a, b, c],
            TermKind::Quant { body, patterns, .. } => std::iter::once(body).chain(patterns.iter().flatten()).collect(),
        }
    }
}

fn free_vars_of(kind: &TermKind) -> Arc<[Var]> {
    let bound: &[Var] = match kind {
        TermKind::Var(v) => return Arc::from([v.clone()]),
        TermKind::Quant { vars, .. } => vars,
        _ => &[],
    };
    let children = kind.children();
    let mut open = children.iter().filter(|t| !t.free_vars().is_empty());
    let Some(first) = open.next() else { return Arc::from([]) };
    if bound.is_empty() && open.next().is_none() {
        return first.0.free.clone();
    }
    let mut seen: HashSet<&Var> = bound.iter().collect();
    children.iter().flat_map(|t| t.free_vars()).filter(|v| seen.insert(v)).cloned().collect()
}

/// Give each variable named in `clashing` a name not in `taken` (`x` becomes `x!1`, `x!2`,
/// …) and record it there. Returns the renaming.
fn rename_clashing(vars: &mut [Var], clashing: &HashSet<Arc<str>>, taken: &mut HashSet<String>) -> Substitution {
    let mut map = Substitution::new();
    for v in vars {
        if clashing.contains(&v.name) {
            let name = (1u64..).map(|i| format!("{}!{i}", v.name)).find(|n| !taken.contains(n));
            let new = Var::new(&name.expect("names are unbounded"), v.sort.clone());
            taken.insert(new.name.to_string());
            map.insert(std::mem::replace(v, new.clone()), new.term());
        }
    }
    map
}
