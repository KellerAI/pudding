//! One solver session: symbols are declared on first use, premises stand behind selectors.

use crate::patience;
use pudding_smt::{
    shrink_core, FuncDecl, SatResult, SmtError, Solver, Sort, Term, TermKind, Value, Z3Config, Z3Solver,
};
use pudding_util::profile;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;
use std::time::{Duration, Instant};

/// Meanings of Boolean constants. Each is asserted when its name is first used in a scope.
pub type Definitions = Rc<RefCell<HashMap<String, Term>>>;

/// The solver failed, as opposed to being undecided.
pub type Trouble = SmtError;

#[derive(Clone, Debug, PartialEq)]
pub enum Answer {
    /// A model is available until the next command.
    Sat,
    Unsat,
    /// The reason, for people.
    Unknown(String),
}

/// How long a core may be minimized, and the limit for each check while doing so.
const MINIMIZE: Duration = Duration::from_secs(6);
const MINIMIZE_STEP: Duration = Duration::from_millis(1500);

/// What a session decides. Each kind has its own way through Z3; both get the same answers from the
/// default one, but slower.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Quantified formulas over uninterpreted sorts, almost all without functions. For those,
    /// instantiation from models decides and finds what is needed. Matching patterns adds nothing
    /// but instances, which is where the time went.
    Proofs,
    /// Boolean constants only.
    Finite,
    /// Uninterpreted sorts without quantifiers.
    Small,
}

pub struct Session {
    solver: Z3Solver,
    timeout: Duration,
    /// The limit that the solver has at the moment.
    limit: Duration,
    /// Sorts, functions and enumerations declared in each open scope.
    declared: Vec<HashSet<String>>,
    /// Premises added in each open scope, by id.
    premises: Vec<BTreeMap<String, Term>>,
    /// What was asserted in each open scope, if it may be asked again elsewhere.
    asserted: Option<Vec<Vec<Term>>>,
    seed: Option<u32>,
    definitions: Definitions,
    /// Boolean constants declared in each open scope.
    constants: Vec<Vec<Term>>,
    model: Model,
    pub checks: usize,
}

/// What was read from the current model.
#[derive(Default)]
struct Model {
    /// Questions asked about it so far.
    questions: usize,
    /// The values of all Boolean constants, once there were many questions.
    constants: Option<HashMap<String, bool>>,
    /// Values of terms over them; `None` for one with a symbol that is not declared.
    known: HashMap<Term, Option<bool>>,
}

/// From this many questions about one model on, everything is read at once and evaluated here.
const QUESTIONS: usize = 1;

impl Model {
    /// The value of a term over Boolean constants; `Err` if it is about anything else.
    fn value(&mut self, t: &Term) -> Result<Option<bool>, ()> {
        if let Some(v) = self.known.get(t) {
            return Ok(*v);
        }
        // Everything is looked at, so that a symbol without a value is always noticed.
        let v = match t.kind() {
            TermKind::True => Some(true),
            TermKind::False => Some(false),
            TermKind::App(f, args) if args.is_empty() && *f.result() == Sort::Bool => {
                self.constants.as_ref().and_then(|c| c.get(f.name()).copied())
            }
            TermKind::Not(a) => self.value(a)?.map(|a| !a),
            TermKind::And(items) => self.values(items)?.map(|v| v.into_iter().all(|v| v)),
            TermKind::Or(items) => self.values(items)?.map(|v| v.into_iter().any(|v| v)),
            TermKind::Implies(a, b) => self.value(a)?.zip(self.value(b)?).map(|(a, b)| !a || b),
            TermKind::Xor(a, b) => self.value(a)?.zip(self.value(b)?).map(|(a, b)| a != b),
            TermKind::Eq(a, b) if *a.sort() == Sort::Bool => self.value(a)?.zip(self.value(b)?).map(|(a, b)| a == b),
            TermKind::Ite(a, b, c) if *b.sort() == Sort::Bool => {
                self.value(a)?.zip(self.value(b)?.zip(self.value(c)?)).map(|(a, (b, c))| if a { b } else { c })
            }
            _ => return Err(()),
        };
        self.known.insert(t.clone(), v);
        Ok(v)
    }

    fn values(&mut self, items: &[Term]) -> Result<Option<Vec<bool>>, ()> {
        items.iter().map(|t| self.value(t)).collect::<Result<Vec<_>, _>>().map(|v| v.into_iter().collect())
    }
}

impl Session {
    pub fn new(kind: Kind, timeout: Duration, seed: Option<u32>) -> Result<Session, Trouble> {
        let (options, logic) = match kind {
            Kind::Proofs => (vec![(":smt.ematching".into(), "false".into())], None),
            Kind::Finite => (vec![], Some("QF_FD")),
            Kind::Small => (vec![], None),
        };
        let config =
            Z3Config { options, logic, timeout: Some(timeout), seed, batch: true, keep: false, ..Z3Config::default() };
        let solver = Z3Solver::new(config)?;
        Ok(Session {
            solver,
            timeout,
            limit: timeout,
            declared: vec![HashSet::new()],
            premises: vec![BTreeMap::new()],
            asserted: (kind == Kind::Proofs).then(|| vec![vec![]]),
            seed,
            definitions: Definitions::default(),
            constants: vec![vec![]],
            model: Model::default(),
            checks: 0,
        })
    }

    /// For terms that use names from `definitions`.
    pub fn with(self, definitions: Definitions) -> Session {
        Session { definitions, ..self }
    }

    pub fn version(&self) -> &str {
        self.solver.version()
    }

    fn is_declared(&self, name: &str) -> bool {
        self.declared.iter().any(|d| d.contains(name))
    }

    fn mark(&mut self, name: &str) {
        self.declared.last_mut().expect("the outermost scope").insert(name.into());
    }

    fn declare_sort(&mut self, s: &Sort) -> Result<(), Trouble> {
        let key = format!("sort {}", s.name());
        if *s == Sort::Bool || self.is_declared(&key) {
            return Ok(());
        }
        match s {
            Sort::Enum(e) => self.solver.declare_enum(e)?,
            _ => drop(self.solver.declare_sort(s.name())?),
        }
        self.mark(&key);
        Ok(())
    }

    fn declare(&mut self, t: &Term) -> Result<(), Trouble> {
        let (mut functions, mut sorts) = (vec![], vec![]);
        symbols(t, &mut functions, &mut sorts);
        for s in &sorts {
            self.declare_sort(s)?;
        }
        for f in functions {
            let key = format!("fun {}", f.name());
            if !self.is_declared(&key) {
                for s in f.params().iter().chain([f.result()]) {
                    self.declare_sort(s)?;
                }
                self.solver.declare_fun(&f)?;
                self.mark(&key);
                if f.params().is_empty() && *f.result() == Sort::Bool {
                    self.constants.last_mut().expect("the outermost scope").push(Term::bool_const(f.name()));
                }
                let meaning = self.definitions.borrow().get(f.name()).cloned();
                if let Some(t) = meaning {
                    self.assert(&Term::iff(Term::bool_const(f.name()), t))?;
                }
            }
        }
        Ok(())
    }

    pub fn assert(&mut self, t: &Term) -> Result<(), Trouble> {
        if t.is_true() {
            return Ok(());
        }
        self.model = Model::default();
        self.declare(t)?;
        if let Some(all) = &mut self.asserted {
            all.last_mut().expect("the outermost scope").push(t.clone());
        }
        self.solver.assert(t)
    }

    /// Everything that a check without `off` is about.
    pub(crate) fn formulas(&self, off: &dyn Fn(&str) -> bool) -> Vec<Term> {
        let on = |(id, t): (String, Term)| if off(&id) { Term::not(t) } else { t };
        self.asserted.iter().flatten().flatten().cloned().chain(self.selectors().into_iter().map(on)).collect()
    }

    /// The same premises and assertions in a new process.
    pub(crate) fn again(&self) -> Result<Session, Trouble> {
        let mut out = Session::new(Kind::Proofs, self.timeout, self.seed)?.with(self.definitions.clone());
        for t in self.asserted.iter().flatten().flatten() {
            out.assert(t)?;
        }
        out.premises = vec![self.selectors()];
        for t in self.selectors().values() {
            out.declare(t)?;
        }
        Ok(out)
    }

    /// Add a premise that can be left out, and that shows up in cores under `id`.
    pub fn assert_for(&mut self, id: &str, t: &Term) -> Result<(), Trouble> {
        self.assert_for_all(std::slice::from_ref(&id), t)
    }

    /// Add a premise that needs all of these ids. Like everything else it goes with its scope.
    pub fn assert_for_all(&mut self, ids: &[&str], t: &Term) -> Result<(), Trouble> {
        let mut selectors = vec![];
        for id in ids {
            let selector = Term::bool_const(format!("use:{id}"));
            self.declare(&selector)?;
            self.premises.last_mut().expect("the outermost scope").insert((*id).into(), selector.clone());
            selectors.push(selector);
        }
        self.assert(&Term::implies(Term::and(selectors), t.clone()))
    }

    /// Everything in scope, in a fixed order.
    fn selectors(&self) -> BTreeMap<String, Term> {
        self.premises.iter().flatten().map(|(id, t)| (id.clone(), t.clone())).collect()
    }

    pub fn push(&mut self) -> Result<(), Trouble> {
        self.model = Model::default();
        self.constants.push(vec![]);
        self.declared.push(HashSet::new());
        self.premises.push(BTreeMap::new());
        self.asserted.iter_mut().for_each(|a| a.push(vec![]));
        self.solver.push()
    }

    pub fn pop(&mut self) -> Result<(), Trouble> {
        self.model = Model::default();
        self.constants.pop();
        self.declared.pop();
        self.premises.pop();
        self.asserted.iter_mut().for_each(|a| drop(a.pop()));
        self.solver.pop(1)
    }

    fn enabled(&self, off: &dyn Fn(&str) -> bool) -> Vec<Term> {
        self.selectors().into_iter().filter(|(id, _)| !off(id)).map(|(_, t)| t).collect()
    }

    /// Check what is asserted with every premise except those that `off` names, under `extra`
    /// literals.
    pub fn check(&mut self, off: &dyn Fn(&str) -> bool, extra: &[Term]) -> Result<Answer, Trouble> {
        let begin = Instant::now();
        let answer = self.check_for(patience::limit(self.timeout), off, extra)?;
        if matches!(answer, Answer::Unknown(_)) {
            patience::spend(begin.elapsed());
        }
        Ok(answer)
    }

    /// The same with this limit, and without losing patience.
    pub(crate) fn check_for(
        &mut self,
        limit: Duration,
        off: &dyn Fn(&str) -> bool,
        extra: &[Term],
    ) -> Result<Answer, Trouble> {
        self.model = Model::default();
        for t in extra {
            self.declare(t)?;
        }
        let literals: Vec<Term> = self.enabled(off).into_iter().chain(extra.iter().cloned()).collect();
        self.checks += 1;
        self.limit(limit)?;
        Ok(match self.solver.check_sat_assuming(&literals)? {
            SatResult::Sat => Answer::Sat,
            SatResult::Unsat => Answer::Unsat,
            SatResult::Unknown(why) => Answer::Unknown(why.to_string()),
        })
    }

    /// Right after an `Unsat` for the same `off` and nothing extra: ids of premises that suffice,
    /// as few as could be found quickly.
    pub fn core(&mut self, off: &dyn Fn(&str) -> bool) -> Result<Vec<String>, Trouble> {
        let _phase = profile::span("unsat core");
        // All premises are a core as well, and stay it when the solver is lost on the way to fewer.
        let mut core = self.enabled(off);
        match self.solver.get_unsat_literals(&core) {
            Err(e) if e.is_lost() => {}
            found => core = found?,
        }
        if profile::without("core") {
            return Ok(self.selectors().into_iter().filter(|(_, t)| core.contains(t)).map(|(id, _)| id).collect());
        }
        profile::add("premises in a core before shrinking", core.len());
        let _phase = profile::span("shrink");
        self.limit(MINIMIZE_STEP.min(self.timeout))?;
        match shrink_core(&mut self.solver, &core, Some(MINIMIZE)) {
            Err(e) if e.is_lost() => {}
            smaller => core = smaller?.selectors,
        }
        self.limit(self.timeout)?;
        Ok(self.selectors().into_iter().filter(|(_, t)| core.contains(t)).map(|(id, _)| id).collect())
    }

    /// After `Sat`: the values of Boolean terms; `None` where a term uses a symbol that nothing
    /// asserted mentions, so that any value will do.
    pub fn truth(&mut self, terms: &[Term]) -> Result<Vec<Option<bool>>, Trouble> {
        self.model.questions += 1;
        if self.model.questions > QUESTIONS {
            if self.model.constants.is_none() {
                let all: Vec<Term> = self.constants.concat();
                let values = self.solver.get_value(&all)?;
                let named = all.iter().zip(values).filter_map(|(t, v)| {
                    if let TermKind::App(f, _) = t.kind() {
                        Some((f.name().to_string(), v == Value::Bool(true)))
                    } else {
                        None
                    }
                });
                self.model.constants = Some(named.collect());
            }
            if let Ok(all) = terms.iter().map(|t| self.model.value(t)).collect::<Result<Vec<_>, ()>>() {
                return Ok(all);
            }
        }
        let known = |t: &Term| {
            let (mut functions, mut sorts) = (vec![], vec![]);
            symbols(t, &mut functions, &mut sorts);
            functions.iter().all(|f| self.is_declared(&format!("fun {}", f.name())))
        };
        let asked: Vec<bool> = terms.iter().map(known).collect();
        let some: Vec<Term> = terms.iter().zip(&asked).filter(|(_, k)| **k).map(|(t, _)| t.clone()).collect();
        let mut values = self.solver.get_value(&some)?.into_iter();
        Ok(asked.into_iter().map(|k| if k { values.next().map(|v| v == Value::Bool(true)) } else { None }).collect())
    }

    /// After `Sat`: whether a term is true; false when nothing constrains it.
    pub fn holds(&mut self, t: &Term) -> Result<bool, Trouble> {
        Ok(self.truth(std::slice::from_ref(t))?[0] == Some(true))
    }

    pub fn timeout(&self) -> Duration {
        self.timeout
    }

    /// Limit later checks.
    pub fn set_timeout(&mut self, t: Duration) -> Result<(), Trouble> {
        self.timeout = t;
        self.limit(t)
    }

    fn limit(&mut self, t: Duration) -> Result<(), Trouble> {
        if self.limit != t {
            self.solver.set_timeout(Some(t))?;
            self.limit = t;
        }
        Ok(())
    }

    pub fn value(&mut self, t: &Term) -> Result<Value, Trouble> {
        Ok(self.solver.get_value(std::slice::from_ref(t))?.remove(0))
    }
}

/// The result of a query, where losing the solver in the middle of it leaves it undecided. Whatever
/// was read from a model until then must not be used, so this goes around the whole query.
pub(crate) fn undecided<T>(result: Result<T, Trouble>, unknown: impl FnOnce(String) -> T) -> Result<T, Trouble> {
    match result {
        Err(e) if e.is_lost() => Ok(unknown(e.to_string())),
        other => other,
    }
}

/// Functions and sorts that a term uses, each once.
fn symbols(t: &Term, functions: &mut Vec<FuncDecl>, sorts: &mut Vec<Sort>) {
    let mut seen: HashSet<Term> = HashSet::new();
    let mut names: HashSet<String> = HashSet::new();
    let mut open = vec![t.clone()];
    while let Some(t) = open.pop() {
        if !seen.insert(t.clone()) {
            continue;
        }
        match t.kind() {
            TermKind::App(f, _) if names.insert(f.name().into()) => functions.push(f.clone()),
            TermKind::Quant { vars, .. } => sorts.extend(vars.iter().map(|v| v.sort.clone())),
            TermKind::Constructor(e, _) => sorts.push(e.sort()),
            _ => {}
        }
        open.extend(t.kind().children().into_iter().cloned());
    }
}
