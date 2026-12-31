//! SMT-LIB commands and scripts.

use std::fmt;

use crate::symbol::encode;
use crate::term::{EnumSort, FuncDecl, Sort, Term};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    /// Option name with its leading colon, and its value, both as SMT-LIB text.
    SetOption(String, String),
    /// Must come before the first declaration.
    SetLogic(String),
    DeclareSort(String),
    DeclareEnum(EnumSort),
    /// A function, predicate or constant.
    DeclareFun(FuncDecl),
    Assert(Term),
    /// An assertion that unsat cores can report by name. The name shares a namespace with
    /// declared functions and constants.
    AssertNamed(String, Term),
    Push,
    /// Leave this many scopes.
    Pop(usize),
    CheckSat,
    /// The terms must be literals ([`Term::is_literal`]).
    CheckSatAssuming(Vec<Term>),
    GetUnsatCore,
    GetValue(Vec<Term>),
    GetModel,
    Comment(String),
}

impl Command {
    pub fn is_check(&self) -> bool {
        matches!(self, Command::CheckSat | Command::CheckSatAssuming(_))
    }
}

fn join<T: fmt::Display>(items: &[T]) -> String {
    items.iter().map(T::to_string).collect::<Vec<_>>().join(" ")
}

/// SMT-LIB text without a trailing newline.
impl fmt::Display for Command {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Command::SetOption(k, v) => write!(f, "(set-option {k} {v})"),
            Command::SetLogic(l) => write!(f, "(set-logic {l})"),
            Command::DeclareSort(n) => write!(f, "(declare-sort {} 0)", Sort::uninterpreted(n)),
            Command::DeclareEnum(e) => {
                let ctors: Vec<String> = e.constructors().iter().map(|c| format!("({})", encode(c))).collect();
                write!(f, "(declare-datatypes (({} 0)) (({})))", encode(e.name()), ctors.join(" "))
            }
            Command::DeclareFun(d) => {
                write!(f, "(declare-fun {} ({}) {})", encode(d.name()), join(d.params()), d.result())
            }
            Command::Assert(t) => write!(f, "(assert {})", t.to_shared_text()),
            Command::AssertNamed(n, t) => write!(f, "(assert (! {} :named {}))", t.to_shared_text(), encode(n)),
            Command::Push => f.write_str("(push 1)"),
            Command::Pop(n) => write!(f, "(pop {n})"),
            Command::CheckSat => f.write_str("(check-sat)"),
            Command::CheckSatAssuming(ts) => write!(f, "(check-sat-assuming ({}))", join(ts)),
            Command::GetUnsatCore => f.write_str("(get-unsat-core)"),
            Command::GetValue(ts) => write!(f, "(get-value ({}))", join(ts)),
            Command::GetModel => f.write_str("(get-model)"),
            Command::Comment(c) => write!(f, "; {}", c.replace(['\n', '\r'], "\n; ")),
        }
    }
}

/// A sequence of commands. Starts with the options that make models and unsat cores
/// available, so [`Script::to_smtlib`] is always a complete `z3 file.smt2` input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Script {
    commands: Vec<Command>,
}

impl Default for Script {
    fn default() -> Script {
        Script::new()
    }
}

impl Script {
    pub fn new() -> Script {
        let on = |k: &str| Command::SetOption(k.to_string(), "true".to_string());
        Script { commands: vec![on(":produce-models"), on(":produce-unsat-cores")] }
    }
    pub fn commands(&self) -> &[Command] {
        &self.commands
    }
    pub fn push_command(&mut self, c: Command) -> &mut Script {
        self.commands.push(c);
        self
    }
    pub fn declare_sort(&mut self, name: &str) -> &mut Script {
        self.push_command(Command::DeclareSort(name.to_string()))
    }
    pub fn declare_enum(&mut self, sort: &EnumSort) -> &mut Script {
        self.push_command(Command::DeclareEnum(sort.clone()))
    }
    pub fn declare_fun(&mut self, f: &FuncDecl) -> &mut Script {
        self.push_command(Command::DeclareFun(f.clone()))
    }
    pub fn declare_const(&mut self, name: &str, sort: Sort) -> &mut Script {
        self.push_command(Command::DeclareFun(FuncDecl::constant(name, sort)))
    }
    pub fn assert(&mut self, t: Term) -> &mut Script {
        self.push_command(Command::Assert(t))
    }
    pub fn assert_named(&mut self, name: &str, t: Term) -> &mut Script {
        self.push_command(Command::AssertNamed(name.to_string(), t))
    }
    pub fn push(&mut self) -> &mut Script {
        self.push_command(Command::Push)
    }
    pub fn pop(&mut self, n: usize) -> &mut Script {
        self.push_command(Command::Pop(n))
    }
    pub fn check_sat(&mut self) -> &mut Script {
        self.push_command(Command::CheckSat)
    }
    pub fn check_sat_assuming(&mut self, literals: &[Term]) -> &mut Script {
        self.push_command(Command::CheckSatAssuming(literals.to_vec()))
    }
    pub fn comment(&mut self, text: &str) -> &mut Script {
        self.push_command(Command::Comment(text.to_string()))
    }

    /// Set an option among those at the start, replacing an earlier value.
    pub(crate) fn set_leading_option(&mut self, name: &str, value: &str) {
        let is_option = |c: &Command| matches!(c, Command::SetOption(..));
        let end = self.commands.iter().position(|c| !is_option(c)).unwrap_or(self.commands.len());
        let new = Command::SetOption(name.to_string(), value.to_string());
        let same = |c: &Command| matches!(c, Command::SetOption(k, _) if k == name);
        match self.commands[..end].iter().position(same) {
            Some(i) => self.commands[i] = new,
            None => self.commands.insert(end, new),
        }
    }

    /// One command per line.
    pub fn to_smtlib(&self) -> String {
        self.commands.iter().map(|c| format!("{c}\n")).collect()
    }

    /// The last check on its own: current options, the declarations and assertions in
    /// scope at that point, then the check. Scopes and earlier checks are gone.
    pub fn last_query(&self) -> Option<Script> {
        let end = self.commands.iter().rposition(Command::is_check)?;
        let mut options: Vec<(&String, &String)> = Vec::new();
        let mut live: Vec<&Command> = Vec::new();
        let mut scopes: Vec<usize> = Vec::new();
        for c in &self.commands[..end] {
            match c {
                Command::SetOption(k, v) => {
                    options.retain(|(old, _)| *old != k);
                    options.push((k, v));
                }
                Command::Push => scopes.push(live.len()),
                Command::Pop(n) => {
                    for _ in 0..*n {
                        live.truncate(scopes.pop().unwrap_or(0));
                    }
                }
                Command::SetLogic(_)
                | Command::DeclareSort(_)
                | Command::DeclareEnum(_)
                | Command::DeclareFun(_)
                | Command::Assert(_)
                | Command::AssertNamed(..)
                | Command::Comment(_) => live.push(c),
                Command::CheckSat
                | Command::CheckSatAssuming(_)
                | Command::GetUnsatCore
                | Command::GetValue(_)
                | Command::GetModel => {}
            }
        }
        let options = options.into_iter().map(|(k, v)| Command::SetOption(k.clone(), v.clone()));
        let commands = options.chain(live.into_iter().cloned()).chain([self.commands[end].clone()]).collect();
        Some(Script { commands })
    }
}
