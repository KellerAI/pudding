//! What the searches of all threads keep in memory at one time.
//!
//! A search is as fast as it is because it keeps what it has built, and each worker does. Before one
//! makes something large, it waits until the others have less. That changes when something is found
//! and never what: time spent here does not count for any limit.

use std::cell::Cell;
use std::sync::{Condvar, Mutex, MutexGuard};
use std::time::{Duration, Instant};

/// Terms of all histories together, beyond which only one worker goes on. A million takes about
/// 0.8 GB, here and in the solver.
const MOST: usize = 2_500_000;

/// Going on takes memory, and not going on would take forever.
const PATIENCE: Duration = Duration::from_secs(60);

#[derive(Default)]
struct State {
    used: usize,
    /// Threads that have something and are not waiting.
    busy: usize,
}

static STATE: Mutex<State> = Mutex::new(State { used: 0, busy: 0 });
static LESS: Condvar = Condvar::new();

thread_local! {
    static MINE: Cell<usize> = const { Cell::new(0) };
    static WAITED: Cell<Duration> = const { Cell::new(Duration::ZERO) };
}

fn state() -> MutexGuard<'static, State> {
    STATE.lock().unwrap_or_else(|e| e.into_inner())
}

/// What one history takes. It stays on the thread that made it.
#[derive(Default)]
pub(crate) struct Share(usize);

impl Share {
    pub fn set(&mut self, size: usize) {
        if size == self.0 {
            return;
        }
        let before = MINE.with(Cell::get);
        let mine = before + size - self.0;
        let mut s = state();
        s.used = s.used + size - self.0;
        match (before > 0, mine > 0) {
            (false, true) => s.busy += 1,
            (true, false) => s.busy -= 1,
            _ => {}
        }
        drop(s);
        MINE.with(|m| m.set(mine));
        self.0 = size;
        LESS.notify_all();
    }
}

impl Drop for Share {
    fn drop(&mut self) {
        self.set(0);
    }
}

/// The time without what this thread has spent for lack of room, for limits on what it does.
pub(crate) fn now() -> Instant {
    let now = Instant::now();
    now.checked_sub(WAITED.with(Cell::get)).unwrap_or(now)
}

/// This much time went into something that was there before.
pub(crate) fn lost(time: Duration) {
    WAITED.with(|w| w.set(w.get() + time));
}

/// Wait until there is room for this much more, or nobody else is at work who could make some.
pub(crate) fn wait_for(more: usize) {
    let begin = Instant::now();
    let mine = MINE.with(Cell::get);
    let mut s = state();
    if mine > 0 {
        s.busy -= 1;
        LESS.notify_all();
    }
    while s.used + more > MOST && s.busy > 0 {
        let Some(left) = PATIENCE.checked_sub(begin.elapsed()) else { break };
        s = LESS.wait_timeout(s, left).unwrap_or_else(|e| e.into_inner()).0;
    }
    if mine > 0 {
        s.busy += 1;
    }
    drop(s);
    lost(begin.elapsed());
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc::channel;
    use std::thread;

    /// One waits for the other, and two that wait for each other do not.
    #[test]
    fn only_those_at_work_are_waited_for() {
        let (has, wait_has) = channel();
        let (go, wait_go) = channel::<()>();
        let other = thread::spawn(move || {
            let mut share = Share::default();
            share.set(MOST);
            has.send(()).unwrap();
            wait_go.recv().unwrap();
            // The first one waits. This one has to go on, although there is no room.
            wait_for(MOST);
            drop(share);
            WAITED.with(Cell::get)
        });
        wait_has.recv().unwrap();
        let mut mine = Share::default();
        mine.set(10);
        go.send(()).unwrap();
        wait_for(MOST);
        assert!(WAITED.with(Cell::get) < PATIENCE);
        assert!(other.join().unwrap() < PATIENCE);
        drop(mine);
    }
}
