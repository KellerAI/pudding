//! Independent work on several threads, with results that do not depend on how many.
//!
//! What is done together is fixed before anything starts, and no item sees what another found. Each
//! has the patience that was left at the beginning (see [`patience`]); what they used is added up at
//! the end.

use crate::{patience, shield};
use pudding_util::profile;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::thread;

/// Every worker has a solver process of its own, and memory is what a machine runs out of first.
const MOST: usize = 4;

/// Address space, of which only what is used counts. Terms and models are walked recursively.
const STACK: usize = 64 << 20;

/// Threads to use without a wish for a certain number.
pub fn default_jobs() -> usize {
    thread::available_parallelism().map_or(1, |n| n.get().div_ceil(2)).min(MOST)
}

/// `f` of every item, in order. A panic in one of them continues here, the first one's if there are
/// several.
pub(crate) fn map<T: Sync, U: Send>(jobs: usize, items: &[T], f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    let (left, depth, phase) = (patience::left(), shield::depth(), profile::context());
    let one = |item: &T| {
        shield::at(depth, || {
            let run = || catch_unwind(AssertUnwindSafe(|| f(item)));
            match left {
                Some(left) => {
                    patience::with(left, || (run(), left.saturating_sub(patience::left().unwrap_or_default())))
                }
                None => (run(), Default::default()),
            }
        })
    };
    let next = AtomicUsize::new(0);
    let done = Mutex::new(Vec::with_capacity(items.len()));
    let work = || {
        while let Some((i, item)) = Some(next.fetch_add(1, Ordering::Relaxed)).and_then(|i| Some((i, items.get(i)?))) {
            let out = profile::within(phase, || one(item));
            done.lock().unwrap_or_else(|e| e.into_inner()).push((i, out));
        }
    };
    thread::scope(|s| {
        for _ in 1..jobs.min(items.len()) {
            // Without another thread this one does it all.
            if thread::Builder::new().stack_size(STACK).spawn_scoped(s, work).is_err() {
                break;
            }
        }
        work();
    });
    let mut done = done.into_inner().unwrap_or_else(|e| e.into_inner());
    done.sort_by_key(|(i, _)| *i);
    done.into_iter()
        .map(|(_, (out, spent))| {
            patience::spend(spent);
            out.unwrap_or_else(|e| resume_unwind(e))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::result::{Limit, Limitation};
    use std::time::Duration;

    #[test]
    fn results_are_in_order_and_patience_adds_up() {
        let items: Vec<u64> = (0..20).collect();
        for jobs in [1, 4] {
            patience::with(Duration::from_secs(1000), || {
                let out = map(jobs, &items, |n| {
                    assert_eq!(patience::left(), Some(Duration::from_secs(1000)));
                    patience::spend(Duration::from_secs(*n));
                    n * n
                });
                assert_eq!(out, items.iter().map(|n| n * n).collect::<Vec<_>>());
                assert_eq!(patience::left(), Some(Duration::from_secs(810)));
            });
        }
    }

    #[test]
    fn the_first_failure_arrives() {
        for jobs in [1, 3] {
            let out = shield::shielded(|| {
                map(jobs, &[0, 1, 2, 3], |n| {
                    assert!(shield::is_shielded());
                    if *n > 0 {
                        shield::too_large(&n.to_string());
                    }
                })
            });
            let expected = Limitation::new(Limit::Scope, "a bounded search would be too large: 1".to_string());
            assert_eq!(out, Err(expected));
        }
    }
}
