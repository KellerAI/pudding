//! Time that a run may spend on queries that the solver does not answer.
//!
//! One query has its own limit. A model with many hopeless queries would still take that limit times
//! their number. Once the unanswered queries of a run have used up its patience, each later one gets
//! only a moment. An unanswered query never decides anything, so this can lose results, not make any.

use std::cell::Cell;
use std::time::Duration;

thread_local! {
    /// What is left for the run on this thread, if there is one.
    static LEFT: Cell<Option<Duration>> = const { Cell::new(None) };
}

/// A query gets this part of the patience of a run when nothing is left of it.
const MOMENT: u32 = 40;

/// Run `f` with this much patience. A run inside another has its own.
pub(crate) fn with<T>(patience: Duration, f: impl FnOnce() -> T) -> T {
    /// Restores what was there before, also after a panic.
    struct Back(Option<Duration>);
    impl Drop for Back {
        fn drop(&mut self) {
            LEFT.with(|l| l.set(self.0));
        }
    }
    let _back = Back(LEFT.with(|l| l.replace(Some(patience))));
    f()
}

/// The limit of the next query, which would have `limit` on its own.
pub(crate) fn limit(limit: Duration) -> Duration {
    match LEFT.with(Cell::get) {
        Some(left) => limit.min(left.max(limit / MOMENT)).max(Duration::from_millis(1)),
        None => limit,
    }
}

/// What is left for the run on this thread.
pub(crate) fn left() -> Option<Duration> {
    LEFT.with(Cell::get)
}

/// A query took this long and had no answer.
pub(crate) fn spend(time: Duration) {
    LEFT.with(|l| l.set(l.get().map(|left| left.saturating_sub(time))));
}

#[cfg(test)]
mod tests {
    use super::*;

    const S: Duration = Duration::from_secs(1);

    #[test]
    fn a_run_loses_patience() {
        assert_eq!(limit(4 * S), 4 * S);
        with(6 * S, || {
            assert_eq!(limit(4 * S), 4 * S);
            spend(4 * S);
            assert_eq!(limit(4 * S), 2 * S);
            with(6 * S, || assert_eq!(limit(4 * S), 4 * S));
            spend(4 * S);
            assert_eq!(limit(4 * S), 4 * S / MOMENT);
        });
        assert_eq!(limit(4 * S), 4 * S);
    }
}
