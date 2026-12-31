//! Keeps a defect in the verifier, or a search too large for this machine, from ending the process.

use crate::result::{Limit, Limitation};
use std::cell::Cell;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};

thread_local! {
    static DEPTH: Cell<usize> = const { Cell::new(0) };
}

/// A panic on this thread is caught and reported as a limitation. A panic hook that ends the
/// process has to ask this first.
pub fn is_shielded() -> bool {
    DEPTH.with(|d| d.get() > 0)
}

/// How deep in shields this thread is, for [`at`] on another one that works for it.
pub(crate) fn depth() -> usize {
    DEPTH.with(Cell::get)
}

/// Run `f` as if in this many shields. The caller passes panics on to a thread that has them.
pub(crate) fn at<T>(depth: usize, f: impl FnOnce() -> T) -> T {
    let before = DEPTH.with(|d| d.replace(depth));
    let out = f();
    DEPTH.with(|d| d.set(before));
    out
}

/// Run `f`, turning a panic into the limitation to report. The caller must drop everything `f`
/// worked on.
pub(crate) fn shielded<T>(f: impl FnOnce() -> T) -> Result<T, Limitation> {
    DEPTH.with(|d| d.set(d.get() + 1));
    let out = catch_unwind(AssertUnwindSafe(f));
    DEPTH.with(|d| d.set(d.get() - 1));
    out.map_err(|e| {
        let e = match e.downcast::<Limitation>() {
            Ok(l) => return *l,
            Err(e) => e,
        };
        let why = match e.downcast::<String>() {
            Ok(s) => *s,
            Err(e) => e.downcast_ref::<&str>().map_or("unknown error", |s| s).to_string(),
        };
        Limitation::new(Limit::Internal, format!("internal error: {why}"))
    })
}

/// Run `f`, and return only the limitation of [`too_large`]. Anything else that ends `f` is a defect
/// and goes on to the shield around this one.
pub(crate) fn sized<T>(f: impl FnOnce() -> T) -> Result<T, Limitation> {
    match shielded(f) {
        Err(l) if l.code != Limit::Scope => resume_unwind(Box::new(l)),
        out => out,
    }
}

/// Give up a search that would not fit into memory. Everything up to the next [`shielded`] is
/// dropped.
pub(crate) fn too_large(what: &str) -> ! {
    give_up(limitation(what))
}

/// What [`too_large`] reports.
pub(crate) fn limitation(what: &str) -> Limitation {
    Limitation::new(Limit::Scope, format!("a bounded search would be too large: {what}"))
}

/// Pass a limitation on to the next [`shielded`].
pub(crate) fn give_up(why: Limitation) -> ! {
    // Not a panic with a message: outside a shield it would have to be a defect.
    resume_unwind(Box::new(why))
}
