//! The `pudding` command line: arguments, targets, exit codes, reports and the golden-test harness.
//!
//! [`run`] is the whole program apart from process setup. Analyses live in other crates and are
//! reached only through [`engine`].

pub mod args;
mod cli;
pub mod color;
pub mod engine;
pub mod evidence;
pub mod exit;
pub mod fmt;
mod focus;
pub mod golden;
mod inspect;
mod lookup;
pub mod render;
pub mod report;
pub mod source;
pub mod target;
pub mod verdicts;

pub use cli::{run, run_in};
pub use exit::Exit;
