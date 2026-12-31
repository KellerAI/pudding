//! The backend-independent solver interface.

use std::collections::HashSet;
use std::fmt;
use std::time::Duration;

use crate::script::{Command, Script};
use crate::term::{EnumSort, FuncDecl, Sort, Term};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SatResult {
    Sat,
    Unsat,
    Unknown(UnknownReason),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnknownReason {
    /// The per-query limit or the wall-clock backstop ran out.
    Timeout,
    /// The solver gave up because its procedure is incomplete here; its own words.
    Incomplete(String),
    /// Any other `:reason-unknown`.
    Other(String),
    /// The solver process died or ran out of memory during the check.
    ProcessFailure(String),
}

impl SatResult {
    pub fn is_sat(&self) -> bool {
        *self == SatResult::Sat
    }
    pub fn is_unsat(&self) -> bool {
        *self == SatResult::Unsat
    }
}

impl fmt::Display for UnknownReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UnknownReason::Timeout => f.write_str("timeout"),
            UnknownReason::Incomplete(m) => write!(f, "incomplete: {m}"),
            UnknownReason::Other(m) => f.write_str(m),
            UnknownReason::ProcessFailure(m) => write!(f, "solver process failed: {m}"),
        }
    }
}

impl fmt::Display for SatResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SatResult::Sat => f.write_str("sat"),
            SatResult::Unsat => f.write_str("unsat"),
            SatResult::Unknown(r) => write!(f, "unknown ({r})"),
        }
    }
}

/// `command` is the full SMT-LIB text of the offending command; `Display` shortens it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SmtError {
    /// The solver program is missing or does not run: an environment failure.
    Unavailable { program: String, reason: String },
    /// The solver answered `(error "...")`.
    Solver { command: String, message: String },
    /// The process died or stopped responding outside a check.
    Process { command: String, message: String },
    /// The solver's answer could not be interpreted.
    Protocol { command: String, message: String },
    /// The caller broke a rule of this API.
    Usage(String),
}

impl SmtError {
    /// The query at hand has no answer, but the solver is not at fault in general: its process was
    /// cancelled, died, stopped responding or ran out of memory. The next command starts a new one.
    pub fn is_lost(&self) -> bool {
        match self {
            SmtError::Process { .. } => true,
            SmtError::Solver { message, .. } => message.contains("canceled") || message.contains("out of memory"),
            _ => false,
        }
    }
}

impl fmt::Display for SmtError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (what, command, message) = match self {
            SmtError::Unavailable { program, reason } => {
                return write!(f, "cannot run the SMT solver `{program}`: {reason}");
            }
            SmtError::Usage(m) => return write!(f, "invalid solver request: {m}"),
            SmtError::Solver { command, message } => ("solver error", command, message),
            SmtError::Process { command, message } => ("solver process failed", command, message),
            SmtError::Protocol { command, message } => ("unexpected solver output", command, message),
        };
        let mut shown: String = command.chars().take(300).collect();
        if shown.len() < command.len() {
            shown.push_str(" ...");
        }
        write!(f, "{what}: {message}\n  in: {shown}")
    }
}

impl std::error::Error for SmtError {}

/// A value read from a model. Within one model, equal values are the same element.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Value {
    Bool(bool),
    /// Constructor name of an enumeration.
    Enum(String),
    /// Element of an uninterpreted sort, such as `Job!val!0`.
    Element(String),
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Bool(b) => write!(f, "{b}"),
            Value::Enum(s) | Value::Element(s) => f.write_str(s),
        }
    }
}

/// Terms that denote the same value in the current model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EqClass {
    pub value: Value,
    pub members: Vec<Term>,
}

/// What a command produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Response {
    /// Declarations, assertions, options, scopes and comments.
    Done,
    Check(SatResult),
    /// Names of assertions, and assumption literals as SMT-LIB text except that a plain
    /// constant is given by its name.
    UnsatCore(Vec<String>),
    /// One value per requested term, in order.
    Values(Vec<Value>),
    Model(String),
}

/// An incremental solver session. A backend implements the methods without a default; the rest
/// are typed wrappers around [`Solver::run`].
pub trait Solver {
    /// Version text, such as `Z3 version 4.13.3 - 64 bit`.
    fn version(&self) -> &str;

    /// Execute one command and read its answer.
    fn run(&mut self, command: &Command) -> Result<Response, SmtError>;

    /// Every command accepted so far, options included.
    fn transcript(&self) -> &Script;

    /// Limit each later check; `None` removes the limit.
    fn set_timeout(&mut self, limit: Option<Duration>) -> Result<(), SmtError>;

    fn set_option(&mut self, name: &str, value: &str) -> Result<(), SmtError> {
        self.run(&Command::SetOption(name.to_string(), value.to_string())).map(drop)
    }
    /// Seed the solver's random choices. Verdicts must not depend on it.
    fn set_seed(&mut self, seed: u32) -> Result<(), SmtError> {
        self.set_option(":smt.random_seed", &seed.to_string())?;
        self.set_option(":sat.random_seed", &seed.to_string())
    }
    fn declare_sort(&mut self, name: &str) -> Result<Sort, SmtError> {
        self.run(&Command::DeclareSort(name.to_string()))?;
        Ok(Sort::uninterpreted(name))
    }
    fn declare_enum(&mut self, sort: &EnumSort) -> Result<(), SmtError> {
        self.run(&Command::DeclareEnum(sort.clone())).map(drop)
    }
    fn declare_fun(&mut self, f: &FuncDecl) -> Result<(), SmtError> {
        self.run(&Command::DeclareFun(f.clone())).map(drop)
    }
    /// Declare a constant and return it as a term.
    fn declare_const(&mut self, name: &str, sort: Sort) -> Result<Term, SmtError> {
        let f = FuncDecl::constant(name, sort);
        self.declare_fun(&f)?;
        Ok(f.apply([]))
    }
    fn assert(&mut self, t: &Term) -> Result<(), SmtError> {
        self.run(&Command::Assert(t.clone())).map(drop)
    }
    fn assert_named(&mut self, name: &str, t: &Term) -> Result<(), SmtError> {
        self.run(&Command::AssertNamed(name.to_string(), t.clone())).map(drop)
    }
    fn push(&mut self) -> Result<(), SmtError> {
        self.run(&Command::Push).map(drop)
    }
    fn pop(&mut self, scopes: usize) -> Result<(), SmtError> {
        self.run(&Command::Pop(scopes)).map(drop)
    }
    fn check_sat(&mut self) -> Result<SatResult, SmtError> {
        let c = Command::CheckSat;
        match self.run(&c)? {
            Response::Check(r) => Ok(r),
            other => Err(mismatch(&c, &other)),
        }
    }
    fn check_sat_assuming(&mut self, literals: &[Term]) -> Result<SatResult, SmtError> {
        let c = Command::CheckSatAssuming(literals.to_vec());
        match self.run(&c)? {
            Response::Check(r) => Ok(r),
            other => Err(mismatch(&c, &other)),
        }
    }
    /// After `Unsat`: names of assertions and assumed constants in the core. The core is
    /// not necessarily minimal.
    fn get_unsat_core(&mut self) -> Result<Vec<String>, SmtError> {
        match self.run(&Command::GetUnsatCore)? {
            Response::UnsatCore(names) => Ok(names),
            other => Err(mismatch(&Command::GetUnsatCore, &other)),
        }
    }
    /// After an `Unsat` from `check_sat_assuming(literals)`: those of `literals` that are in
    /// the core, in the given order.
    fn get_unsat_literals(&mut self, literals: &[Term]) -> Result<Vec<Term>, SmtError> {
        let core: HashSet<String> = self.get_unsat_core()?.into_iter().collect();
        Ok(literals.iter().filter(|l| core.contains(&literal_key(l))).cloned().collect())
    }
    /// After `Sat`: values of terms in the current model. Fails when a value is not
    /// concrete, as can happen for quantified terms.
    fn get_value(&mut self, terms: &[Term]) -> Result<Vec<Value>, SmtError> {
        if terms.is_empty() {
            return Ok(Vec::new());
        }
        let c = Command::GetValue(terms.to_vec());
        match self.run(&c)? {
            Response::Values(vs) if vs.len() == terms.len() => Ok(vs),
            other => Err(mismatch(&c, &other)),
        }
    }
    /// After `Sat`: truth value of a Boolean term.
    fn eval_bool(&mut self, t: &Term) -> Result<bool, SmtError> {
        match self.get_value(std::slice::from_ref(t))?.as_slice() {
            [Value::Bool(b)] => Ok(*b),
            _ => Err(SmtError::Usage(format!("eval_bool on a term of sort {}", t.sort()))),
        }
    }
    /// After `Sat`: group terms of one sort by value, in order of first occurrence.
    fn classes_by_value(&mut self, terms: &[Term]) -> Result<Vec<EqClass>, SmtError> {
        if terms.iter().any(|t| t.sort() != terms[0].sort()) {
            return Err(SmtError::Usage("classes_by_value over more than one sort".to_string()));
        }
        let mut classes: Vec<EqClass> = Vec::new();
        for (value, term) in self.get_value(terms)?.into_iter().zip(terms) {
            match classes.iter_mut().find(|c| c.value == value) {
                Some(c) => c.members.push(term.clone()),
                None => classes.push(EqClass { value, members: vec![term.clone()] }),
            }
        }
        Ok(classes)
    }
    /// After `Sat`: the model as the solver prints it.
    fn get_model(&mut self) -> Result<String, SmtError> {
        match self.run(&Command::GetModel)? {
            Response::Model(m) => Ok(m),
            other => Err(mismatch(&Command::GetModel, &other)),
        }
    }
    /// Run a whole script and collect the answers other than [`Response::Done`].
    fn run_script(&mut self, script: &Script) -> Result<Vec<Response>, SmtError> {
        let mut out = Vec::new();
        for c in script.commands() {
            match self.run(c)? {
                Response::Done => {}
                r => out.push(r),
            }
        }
        Ok(out)
    }
}

/// How [`Response::UnsatCore`] spells an assumption literal.
fn literal_key(literal: &Term) -> String {
    match literal.kind() {
        crate::TermKind::App(f, _) => f.name().to_string(),
        _ => literal.to_string(),
    }
}

fn mismatch(command: &Command, got: &Response) -> SmtError {
    SmtError::Protocol { command: command.to_string(), message: format!("mismatched response {got:?}") }
}
