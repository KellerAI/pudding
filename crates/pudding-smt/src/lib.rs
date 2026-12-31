//! A typed term IR, an SMT-LIB 2 printer and a driver for a `z3 -in` subprocess.
//!
//! See `README.md` for an overview and an example. Start from [`Term`] to build formulas
//! and [`Z3Solver`] (through the [`Solver`] trait) to decide them.
pub mod cores;
pub mod script;
pub mod sexpr;
pub mod solver;
pub mod symbol;
pub mod term;
pub mod watch;
mod z3;

pub use cores::{minimal_cores, minimize_core, shrink_core, Core, CoreEnumeration, CoreLimits, Stop};
pub use script::{Command, Script};
pub use solver::{EqClass, Response, SatResult, SmtError, Solver, UnknownReason, Value};
pub use term::{EnumSort, FreshNames, FuncDecl, Quantifier, Sort, Substitution, Term, TermKind, Var};
pub use z3::{configure, installed_version, number, Setup, Z3Config, Z3Solver, TESTED};

/// Compiles and runs the example in the README.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct Readme;
