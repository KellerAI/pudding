//! Decides the claims of a resolved [Core model](pudding_sema::core::Model) with Z3.
//!
//! `docs/semantics.md` states what claims mean (part A) and how they are decided (part B). This
//! crate implements consistency, goals about worlds and about steps, goals of methods, feasibility,
//! snapshot audits, dependency checks and witnesses. Everything that needs steps goes through a
//! [`StepAnalysis`]. What is left undecided says so with a [`Limit`]; see `docs/limitations.md`.
//!
//! | Module | Contents |
//! | --- | --- |
//! | [`layout`] | Classes of identities, families, whom a clause covers |
//! | [`encode`] | [`Encoding`](encode::Encoding): what both encodings can express; world copies |
//! | [`unbounded`], [`bounded`] | The two encodings |
//! | [`translate`] | Core expressions and claims to terms, relative to an [`Env`](translate::Env) |
//! | [`session`] | Solver session with premises behind selectors |
//! | [`prover`], [`search`] | The only sources of proofs and refutations |
//! | [`world`] | Concrete worlds and an evaluator that needs no solver |
//! | [`acts`] | Policy, frames and contracts as terms |
//! | [`behavior`] | Formulas about histories, read on one history |
//! | [`induct`] | Proofs that every step keeps a goal |
//! | [`occur`] | Proofs about histories and occurrences |
//! | [`trace`] | Search for concrete histories |
//! | [`replay`] | Runs a history without a solver and checks every action |
//! | [`feasible`] | Whether every input has a legal outcome |
//! | [`observe`] | Observation files |
//! | [`engine`], [`judge`] | Premises in force; the pipeline from goals to verdicts |
//! | [`explain`] | Supports, routes and the decisive action, by asking again |
//! | [`result`] | Options and results |
//! | [`shield`] | Turns a defect that panics, or a search that is too large, into a limitation |
//! | `patience` | Bounds the time for queries without an answer |

pub mod acts;
mod assumptions;
pub mod behavior;
pub mod bounded;
pub mod encode;
pub mod engine;
pub mod explain;
pub mod feasible;
mod finish;
pub mod induct;
pub mod judge;
pub mod layout;
pub mod observe;
pub mod occur;
mod parallel;
mod parts;
mod patience;
pub mod prover;
pub mod replay;
pub mod result;
mod room;
pub mod search;
pub mod session;
pub mod shield;
mod small;
pub mod steps;
pub mod trace;
pub mod translate;
pub mod unbounded;
mod usable;
pub mod world;

pub use judge::{
    verify, verify_with, witness_reach, witness_snapshot, Base, Candidate, NoSteps, Settled, StepAnalysis, Witness,
};
pub use observe::Observations;
pub use parallel::default_jobs;
pub use result::*;
pub use shield::is_shielded;
