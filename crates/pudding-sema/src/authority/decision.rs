//! Symbolic answers. A policy may hold only in some states or for some objects, so whether an
//! action is possible is in general a condition on the action and on the world just before it.

use crate::core::*;
use pudding_util::Json;

/// Whether an action can happen, for every action that fits the question.
#[derive(Clone, Debug)]
pub enum Decision {
    Always,
    Never,
    /// Exactly when the condition holds. It is never trivially true or false by form.
    When(Cond),
}

/// A Boolean combination of closed conditions.
#[derive(Clone, Debug)]
pub enum Cond {
    All(Vec<Cond>),
    Any(Vec<Cond>),
    Not(Box<Cond>),
    Match(Match),
}

/// "Some live values of `free` make all `tests` true", where each variable in `bindings` stands
/// for a part of the action. Closed: no other variables occur, except those bound inside.
#[derive(Clone, Debug)]
pub struct Match {
    /// The policy, inventory or method clause that it comes from.
    pub source: String,
    pub bindings: Vec<(VarId, Part)>,
    pub free: Vec<VarId>,
    pub tests: Vec<Test>,
    /// Arguments of a method's own restrictions are fixed when that method enters. Everything
    /// else, [`Test::Holds`] always included, is read immediately before the action.
    pub at_entry: bool,
    /// The rule is about the object that this action introduces. [`Test::Holds`] is then read in the
    /// proposed world, in which it has its first facts and nothing else has happened (D96).
    pub newborn: bool,
}

/// A part of the concrete action.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Part {
    /// The object on which the acting method runs. A test on it is false for an action without
    /// one, such as one by an unknown static method.
    Actor,
    /// An argument of the acting method, from 0, without the receiver.
    ActorArg(usize),
    /// An argument of the target, from 0. For instance relations and instance methods the first
    /// is the receiver. For `creates` the only one is the newcomer. For effects: the payload.
    Arg(usize),
}

#[derive(Clone, Debug)]
pub enum Test {
    Is(Part, Expr),
    HasType(Part, TypeId),
    /// Membership in the state that carries the policy.
    Holds(Expr),
    /// Not all of these hold: an `except` pattern.
    Not(Vec<Test>),
    /// The action happens during an invocation of this method, whose parameters occur free.
    During(SlotId),
}

/// The values of a known action, as expressions of the acting method.
#[derive(Clone, Debug, Default)]
pub struct Site {
    pub actor: Option<Expr>,
    pub actor_args: Vec<Expr>,
    pub args: Vec<Expr>,
}

impl Site {
    fn value(&self, slot: Part) -> Option<&Expr> {
        match slot {
            Part::Actor => self.actor.as_ref(),
            Part::ActorArg(i) => self.actor_args.get(i),
            Part::Arg(i) => self.args.get(i),
        }
    }
}

impl Decision {
    pub fn is_always(&self) -> bool {
        matches!(self, Decision::Always)
    }
    pub fn is_never(&self) -> bool {
        matches!(self, Decision::Never)
    }

    pub fn all(parts: impl IntoIterator<Item = Decision>) -> Decision {
        let mut out = vec![];
        for p in parts {
            match p {
                Decision::Always => {}
                Decision::Never => return Decision::Never,
                Decision::When(Cond::All(items)) => items.into_iter().for_each(|c| add(&mut out, c)),
                Decision::When(c) => add(&mut out, c),
            }
        }
        match out.len() {
            0 => Decision::Always,
            1 => Decision::When(out.remove(0)),
            _ => Decision::When(Cond::All(out)),
        }
    }

    pub fn any(parts: impl IntoIterator<Item = Decision>) -> Decision {
        let mut out = vec![];
        for p in parts {
            match p {
                Decision::Never => {}
                Decision::Always => return Decision::Always,
                Decision::When(Cond::Any(items)) => items.into_iter().for_each(|c| add(&mut out, c)),
                Decision::When(c) => add(&mut out, c),
            }
        }
        match out.len() {
            0 => Decision::Never,
            1 => Decision::When(out.remove(0)),
            _ => Decision::When(Cond::Any(out)),
        }
    }

    #[allow(clippy::should_implement_trait)]
    pub fn not(self) -> Decision {
        match self {
            Decision::Always => Decision::Never,
            Decision::Never => Decision::Always,
            Decision::When(Cond::Not(c)) => Decision::When(*c),
            Decision::When(c) => Decision::When(Cond::Not(Box::new(c))),
        }
    }

    /// Surely holds only where the other holds as well. By form, so `false` says nothing.
    pub(super) fn implies(&self, other: &Decision) -> bool {
        let (Decision::When(Cond::Match(a)), Decision::When(Cond::Match(b))) = (self, other) else { return false };
        let closed = |m: &Match| m.free.is_empty() && m.bindings.is_empty();
        closed(a) && closed(b) && all_in(&b.tests, &a.tests)
    }

    pub fn and(self, other: Decision) -> Decision {
        Decision::all([self, other])
    }

    /// Disjunction of conjunctions of matches, each with its sign. `Always` is one empty
    /// conjunction, `Never` is no conjunction.
    pub fn dnf(&self) -> Vec<Vec<(bool, &Match)>> {
        match self {
            Decision::Always => vec![vec![]],
            Decision::Never => vec![],
            Decision::When(c) => c.dnf(true),
        }
    }

    /// Simplify for an action whose values are known. Only identical variables and distinct
    /// constants are decided; everything else stays.
    pub fn at(&self, m: &Model, site: &Site) -> Decision {
        match self {
            Decision::When(c) => c.at(m, site),
            other => other.clone(),
        }
    }

    /// Ids of all rules that the condition depends on, sorted.
    pub fn sources(&self) -> Vec<String> {
        fn walk(c: &Cond, out: &mut Vec<String>) {
            match c {
                Cond::All(items) | Cond::Any(items) => items.iter().for_each(|c| walk(c, out)),
                Cond::Not(c) => walk(c, out),
                Cond::Match(m) => out.extend((!m.source.is_empty()).then(|| m.source.clone())),
            }
        }
        let mut out = vec![];
        if let Decision::When(c) = self {
            walk(c, &mut out);
        }
        out.sort();
        out.dedup();
        out
    }

    pub fn text(&self, m: &Model) -> String {
        match self {
            Decision::Always => "always".into(),
            Decision::Never => "never".into(),
            Decision::When(c) => c.text(m),
        }
    }

    /// `"always"`, `"never"` or `{"when": text, "rules": [ids]}`.
    pub fn json(&self, m: &Model) -> Json {
        match self {
            Decision::When(c) => Json::obj([("when", Json::from(c.text(m))), ("rules", Json::arr(self.sources()))]),
            _ => self.text(m).into(),
        }
    }
}

/// Add a condition unless it is there. One grant can both open a gate and delegate.
fn add(out: &mut Vec<Cond>, c: Cond) {
    let same = |x: &Cond| match (x, &c) {
        (Cond::Match(a), Cond::Match(b)) => a.source == b.source && format!("{a:?}") == format!("{b:?}"),
        _ => false,
    };
    if !out.iter().any(same) {
        out.push(c);
    }
}

impl Cond {
    fn dnf(&self, sign: bool) -> Vec<Vec<(bool, &Match)>> {
        match (self, sign) {
            (Cond::Match(m), _) => vec![vec![(sign, m)]],
            (Cond::Not(c), _) => c.dnf(!sign),
            (Cond::Any(items), true) | (Cond::All(items), false) => items.iter().flat_map(|c| c.dnf(sign)).collect(),
            (Cond::All(items), true) | (Cond::Any(items), false) => items.iter().fold(vec![vec![]], |acc, c| {
                let next = c.dnf(sign);
                acc.iter().flat_map(|a| next.iter().map(move |b| a.iter().chain(b).copied().collect())).collect()
            }),
        }
    }

    fn at(&self, m: &Model, site: &Site) -> Decision {
        match self {
            Cond::All(items) => Decision::all(items.iter().map(|c| c.at(m, site))),
            Cond::Any(items) => Decision::any(items.iter().map(|c| c.at(m, site))),
            Cond::Not(c) => c.at(m, site).not(),
            Cond::Match(x) => match x.settle(m, &x.tests, site) {
                None => Decision::Never,
                Some(tests) if tests.is_empty() => Decision::Always,
                Some(tests) => Decision::When(Cond::Match(x.with(tests))),
            },
        }
    }

    pub fn text(&self, m: &Model) -> String {
        let join = |items: &[Cond], op: &str| {
            let part = |c: &Cond| match c {
                Cond::All(_) | Cond::Any(_) => format!("({})", c.text(m)),
                _ => c.text(m),
            };
            items.iter().map(part).collect::<Vec<_>>().join(op)
        };
        match self {
            Cond::All(items) => join(items, " and "),
            Cond::Any(items) => join(items, " or "),
            Cond::Not(c) => format!("not {{{}}}", c.text(m)),
            Cond::Match(x) => x.text(m),
        }
    }
}

/// Every test of `some` is one of `all`, by form.
pub(super) fn all_in(some: &[Test], all: &[Test]) -> bool {
    fn same(a: &Test, b: &Test) -> bool {
        match (a, b) {
            (Test::Is(p, a), Test::Is(q, b)) => p == q && compare(a, b) == Some(true),
            (Test::HasType(p, t), Test::HasType(q, u)) => (p, t) == (q, u),
            (Test::Not(a), Test::Not(b)) => a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b)),
            _ => false,
        }
    }
    some.iter().all(|a| all.iter().any(|b| same(a, b)))
}

/// Two expressions that surely do, or surely do not, denote the same value.
fn compare(a: &Expr, b: &Expr) -> Option<bool> {
    match (&a.kind, &b.kind) {
        (ExprKind::Var(a), ExprKind::Var(b)) if a == b => Some(true),
        (ExprKind::Participant(a), ExprKind::Participant(b)) => Some(a == b),
        (ExprKind::Variant(t, a), ExprKind::Variant(u, b)) => Some((t, a) == (u, b)),
        _ => None,
    }
}

pub(super) fn mentions(e: &Expr, out: &mut Vec<VarId>) {
    e.walk(&mut |e| match &e.kind {
        ExprKind::Var(v) if !out.contains(v) => out.push(*v),
        _ => {}
    })
}

pub(super) fn test_vars(tests: &[Test], out: &mut Vec<VarId>) {
    for t in tests {
        match t {
            Test::Is(_, e) | Test::Holds(e) => mentions(e, out),
            Test::Not(inner) => test_vars(inner, out),
            Test::HasType(..) | Test::During(_) => {}
        }
    }
}

impl Match {
    pub fn part_of(&self, v: VarId) -> Option<Part> {
        self.bindings.iter().find(|b| b.0 == v).map(|b| b.1)
    }

    /// The same match with fewer tests, without variables that no longer occur.
    fn with(&self, tests: Vec<Test>) -> Match {
        let mut used = vec![];
        test_vars(&tests, &mut used);
        let during = tests.iter().any(|t| matches!(t, Test::During(_)));
        Match {
            source: self.source.clone(),
            bindings: self.bindings.iter().filter(|b| used.contains(&b.0)).copied().collect(),
            free: self.free.iter().filter(|v| during || used.contains(v)).copied().collect(),
            tests,
            at_entry: self.at_entry,
            newborn: self.newborn,
        }
    }

    /// The tests left open at a site. `None` if one is false.
    fn settle(&self, m: &Model, tests: &[Test], site: &Site) -> Option<Vec<Test>> {
        let mut open = vec![];
        for t in tests {
            let result = match t {
                Test::Is(slot, e) => {
                    let right = match &e.kind {
                        ExprKind::Var(v) => self.part_of(*v).map_or(Some(e), |s| site.value(s)),
                        _ => Some(e),
                    };
                    site.value(*slot).zip(right).and_then(|(a, b)| compare(a, b))
                }
                Test::HasType(slot, t) => site.value(*slot).and_then(|e| match e.ty {
                    Ty::Named(u) if m.is_subtype(u, *t) => Some(true),
                    Ty::Named(u) if !m.is_subtype(*t, u) => Some(false),
                    _ => None,
                }),
                Test::Not(inner) => match self.settle(m, inner, site) {
                    None => Some(true),
                    Some(rest) if rest.is_empty() => Some(false),
                    Some(rest) => {
                        open.push(Test::Not(rest));
                        continue;
                    }
                },
                Test::Holds(_) | Test::During(_) => None,
            };
            match result {
                Some(true) => {}
                Some(false) => return None,
                None => open.push(t.clone()),
            }
        }
        Some(open)
    }

    fn text(&self, m: &Model) -> String {
        fn slot(s: &Part) -> String {
            match s {
                Part::Actor => "actor".into(),
                Part::ActorArg(i) => format!("actor.arg[{i}]"),
                Part::Arg(i) => format!("arg[{i}]"),
            }
        }
        fn tests(m: &Model, items: &[Test]) -> String {
            let one = |t: &Test| match t {
                Test::Is(s, e) => format!("{} = {}", slot(s), m.expr_text(e)),
                Test::HasType(s, t) => format!("{} is a {}", slot(s), m.ty(*t).path),
                Test::Holds(e) => m.expr_text(e),
                Test::Not(inner) => format!("!({})", tests(m, inner)),
                Test::During(s) => format!("during {}", m.slot(*s).path),
            };
            items.iter().map(one).collect::<Vec<_>>().join(" and ")
        }
        let name = |v: &VarId| m.var(*v).name.clone();
        let mut out = String::new();
        for v in &self.free {
            out += &format!("for some {}({}): ", m.ty_text(&m.var(*v).ty), name(v));
        }
        out += &tests(m, &self.tests);
        if !self.bindings.is_empty() {
            let list: Vec<_> = self.bindings.iter().map(|(v, s)| format!("{} = {}", name(v), slot(s))).collect();
            out += &format!(" where {}", list.join(", "));
        }
        out
    }
}
