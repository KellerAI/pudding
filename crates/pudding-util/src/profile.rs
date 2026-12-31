//! Where a run spends its time: phases, counters, solver queries and memory.
//!
//! Off unless `PD_PROFILE` names a file, and then every call here is one relaxed load. Nothing that is
//! measured is read by an analysis, so results do not depend on it.
//!
//! A *phase* is a path of spans that were open on a thread. Work that is handed to another thread
//! continues the path of the one that handed it out, see [`context`]. Times of phases are summed
//! over threads, so with several jobs they can exceed the wall clock.

use crate::Json;
use std::cell::RefCell;
use std::collections::hash_map::DefaultHasher;
use std::collections::{BTreeMap, HashMap};
use std::hash::{Hash, Hasher};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
use std::sync::{Mutex, MutexGuard, OnceLock};
use std::thread::{self, ThreadId};
use std::time::{Duration, Instant};

static ON: AtomicBool = AtomicBool::new(false);
static STATE: Mutex<Option<State>> = Mutex::new(None);

/// How often, the sum, the largest.
type Sum = (u64, u64, u64);

thread_local! {
    /// Sums of this thread. There are too many additions to lock anything for each.
    static HERE: RefCell<Vec<(&'static str, Sum)>> = const { RefCell::new(vec![]) };
}

/// Whether anything is recorded.
#[inline]
pub fn on() -> bool {
    ON.load(Relaxed)
}

/// One satisfiability check as the solver saw it.
#[derive(Clone, Debug, Default)]
pub struct Query {
    pub session: u64,
    pub logic: String,
    pub declarations: u64,
    pub assertions: u64,
    pub quantifiers: u64,
    pub nesting: u64,
    pub assumptions: u64,
    /// Text that this check caused to be sent, and text in scope.
    pub sent: u64,
    pub scope: u64,
    /// Time to take in the text, and to answer.
    pub load: Duration,
    pub solve: Duration,
    pub result: String,
    /// Hashes of everything in scope: as it is; up to the numbers that make names fresh; up to all
    /// names, so that equal ones ask the same of different declarations.
    pub exact: u64,
    pub renamed: u64,
    pub shape: u64,
}

struct Node {
    parent: Option<usize>,
    name: &'static str,
    count: u64,
    total: Duration,
    own: Duration,
    /// Of `pudding`, and of all solvers together, while the main thread was here.
    memory: (u64, u64),
}

struct Open {
    node: usize,
    since: Instant,
    below: Duration,
}

struct State {
    file: PathBuf,
    begin: Instant,
    main: ThreadId,
    nodes: Vec<Node>,
    index: HashMap<(Option<usize>, &'static str), usize>,
    open: HashMap<ThreadId, Vec<Open>>,
    sums: BTreeMap<&'static str, Sum>,
    keys: BTreeMap<&'static str, HashMap<u64, (u64, u64)>>,
    items: Vec<(String, String, Duration)>,
    queries: Vec<(Option<usize>, Query)>,
    slowest: Vec<(Duration, Option<usize>, String)>,
    keep: usize,
    solvers: Vec<u32>,
    peaks: Peaks,
}

#[derive(Default)]
struct Peaks {
    own: u64,
    solvers: u64,
    together: u64,
    one: u64,
    processes: u64,
}

fn state() -> MutexGuard<'static, Option<State>> {
    STATE.lock().unwrap_or_else(|e| e.into_inner())
}

/// Start recording if the environment asks for it.
pub fn init() {
    let Some(file) = std::env::var_os("PD_PROFILE").filter(|f| !f.is_empty()).map(PathBuf::from) else { return };
    let number = |name: &str| std::env::var(name).ok().and_then(|v| v.parse::<f64>().ok());
    let me = thread::current().id();
    *state() = Some(State {
        file,
        begin: Instant::now(),
        main: me,
        nodes: vec![],
        index: HashMap::new(),
        open: HashMap::new(),
        sums: BTreeMap::new(),
        keys: BTreeMap::new(),
        items: vec![],
        queries: vec![],
        slowest: vec![],
        keep: number("PD_PROFILE_SLOWEST").unwrap_or(0.0) as usize,
        solvers: vec![],
        peaks: Peaks::default(),
    });
    ON.store(true, Relaxed);
    let limit = number("PD_PROFILE_LIMIT").map(Duration::from_secs_f64);
    let watch = move || {
        while on() {
            thread::sleep(Duration::from_millis(20));
            sample();
            if limit.is_some_and(|l| state().as_ref().is_some_and(|s| s.begin.elapsed() > l)) {
                give_up();
            }
        }
    };
    let _ = thread::Builder::new().name("profile".into()).spawn(watch);
}

/// The time for a measurement is over: write what there is and end the process.
fn give_up() -> ! {
    let solvers = state().as_ref().map_or(vec![], |s| s.solvers.clone());
    write(false);
    for pid in solvers {
        let _ = std::process::Command::new("kill")
            .args(["-9", &pid.to_string()])
            .stderr(std::process::Stdio::null())
            .status();
    }
    std::process::exit(124)
}

// ---- Phases ----

/// Ends its phase when dropped.
#[must_use]
pub struct Span(bool);

/// Enter a phase within the current one.
pub fn span(name: &'static str) -> Span {
    if !on() {
        return Span(false);
    }
    if let Some(s) = state().as_mut() {
        let me = thread::current().id();
        let parent = s.current(me);
        let node = s.node(parent, name);
        s.open.entry(me).or_default().push(Open { node, since: Instant::now(), below: Duration::ZERO });
    }
    Span(true)
}

impl Drop for Span {
    fn drop(&mut self) {
        if !self.0 {
            return;
        }
        if let Some(s) = state().as_mut() {
            let stack = s.open.entry(thread::current().id()).or_default();
            let Some(o) = stack.pop() else { return };
            let time = o.since.elapsed();
            if let Some(above) = stack.last_mut() {
                above.below += time;
            }
            s.nodes[o.node].close(time, o.below);
            flush(s);
        }
    }
}

impl Node {
    fn close(&mut self, time: Duration, below: Duration) {
        self.count += 1;
        self.total += time;
        self.own += time.saturating_sub(below);
    }
}

impl State {
    fn current(&self, thread: ThreadId) -> Option<usize> {
        self.open.get(&thread).and_then(|o| o.last()).map(|o| o.node)
    }

    fn node(&mut self, parent: Option<usize>, name: &'static str) -> usize {
        let nodes = &mut self.nodes;
        *self.index.entry((parent, name)).or_insert_with(|| {
            let zero = Duration::ZERO;
            nodes.push(Node { parent, name, count: 0, total: zero, own: zero, memory: (0, 0) });
            nodes.len() - 1
        })
    }

    fn path(&self, node: Option<usize>) -> String {
        let (mut names, mut at) = (vec![], node);
        while let Some(i) = at {
            names.push(self.nodes[i].name);
            at = self.nodes[i].parent;
        }
        names.reverse();
        names.join("/")
    }
}

/// The current phase, for [`within`] on another thread.
pub fn context() -> Option<usize> {
    if !on() {
        return None;
    }
    state().as_ref().and_then(|s| s.current(thread::current().id()))
}

/// Run `f` on this thread as a part of a phase of another one.
pub fn within<T>(phase: Option<usize>, f: impl FnOnce() -> T) -> T {
    let me = thread::current().id();
    let node = phase.filter(|_| on());
    let entered = node.is_some_and(|node| {
        let mut state = state();
        let Some(s) = state.as_mut().filter(|s| s.current(me).is_none()) else { return false };
        s.open.insert(me, vec![Open { node, since: Instant::now(), below: Duration::ZERO }]);
        true
    });
    let out = f();
    if entered {
        if let Some(s) = state().as_mut() {
            s.open.remove(&me);
            flush(s);
        }
    }
    out
}

/// A labelled part of a phase, such as one group of goals, with its time.
pub struct Item(Option<(String, Instant)>);

pub fn item(label: impl FnOnce() -> String) -> Item {
    Item(on().then(|| (label(), Instant::now())))
}

impl Drop for Item {
    fn drop(&mut self) {
        let Some((label, since)) = self.0.take() else { return };
        if let Some(s) = state().as_mut() {
            let path = s.path(s.current(thread::current().id()));
            s.items.push((path, label, since.elapsed()));
            flush(s);
        }
    }
}

/// The same with nothing to time.
pub fn note(label: impl FnOnce() -> String) {
    drop(item(label));
}

/// Whether a profile is recorded without this part of the work, for comparison. `PD_PROFILE_WITHOUT`
/// lists them. Reports can then differ; what is left out only makes them less precise.
pub fn without(what: &str) -> bool {
    static LIST: OnceLock<String> = OnceLock::new();
    on() && LIST.get_or_init(|| std::env::var("PD_PROFILE_WITHOUT").unwrap_or_default()).split(',').any(|w| w == what)
}

// ---- Counters ----

/// Add to a sum. Its number of additions and its largest one are kept as well.
pub fn add(name: &'static str, n: usize) {
    if !on() {
        return;
    }
    let n = n as u64;
    HERE.with_borrow_mut(|here| match here.iter_mut().find(|(known, _)| std::ptr::eq(*known, name)) {
        Some((_, e)) => *e = (e.0 + 1, e.1 + n, e.2.max(n)),
        None => here.push((name, (1, n, n))),
    });
}

/// Hand in the sums of this thread.
fn flush(s: &mut State) {
    for (name, n) in HERE.take() {
        let e = s.sums.entry(name).or_default();
        *e = (e.0 + n.0, e.1 + n.1, e.2.max(n.2));
    }
}

/// Count something that may have been made before with the same `key`, which weighs `weight`.
pub fn made(name: &'static str, key: impl Hash, weight: usize) {
    if !on() {
        return;
    }
    let mut h = DefaultHasher::new();
    key.hash(&mut h);
    if let Some(s) = state().as_mut() {
        let e = s.keys.entry(name).or_default().entry(h.finish()).or_default();
        *e = (e.0 + 1, e.1 + weight as u64);
    }
}

/// Record a check. `script` writes it out as a file that the solver can run.
pub fn query(q: Query, script: impl FnOnce() -> String) {
    if let Some(s) = state().as_mut() {
        let node = s.current(thread::current().id());
        let room = s.slowest.len() < s.keep;
        if s.keep > 0 && (room || s.slowest.last().is_some_and(|l| l.0 < q.solve)) {
            let head = format!("; {}\n; {}, {:.1} ms\n", s.path(node), q.result, ms(q.solve));
            s.slowest.push((q.solve, node, head + &script()));
            s.slowest.sort_by_key(|x| std::cmp::Reverse(x.0));
            s.slowest.truncate(s.keep);
        }
        s.queries.push((node, q));
    }
}

/// A number for a solver session.
pub fn session() -> u64 {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    NEXT.fetch_add(1, Relaxed)
}

// ---- Memory ----

/// A solver process has started.
pub fn started(pid: u32) {
    if on() {
        if let Some(s) = state().as_mut() {
            s.solvers.push(pid);
            s.peaks.processes += 1;
        }
    }
}

/// A solver process is about to end.
pub fn ending(pid: u32) {
    if on() {
        let peak = status(&pid.to_string(), "VmHWM:");
        if let Some(s) = state().as_mut() {
            s.solvers.retain(|p| *p != pid);
            s.peaks.one = s.peaks.one.max(peak);
        }
    }
}

/// A line of `/proc/<pid>/status`, in kilobytes; 0 where there is none.
fn status(pid: &str, field: &str) -> u64 {
    let text = std::fs::read_to_string(format!("/proc/{pid}/status")).unwrap_or_default();
    let line = text.lines().find_map(|l| l.strip_prefix(field));
    line.and_then(|l| l.split_whitespace().next()?.parse().ok()).unwrap_or(0)
}

fn sample() {
    let solvers = state().as_ref().map_or(vec![], |s| s.solvers.clone());
    let own = status("self", "VmRSS:");
    let all: Vec<u64> = solvers.iter().map(|p| status(&p.to_string(), "VmRSS:")).collect();
    let sum = all.iter().sum::<u64>();
    if let Some(s) = state().as_mut() {
        let p = &mut s.peaks;
        p.own = p.own.max(own);
        p.solvers = p.solvers.max(sum);
        p.together = p.together.max(own + sum);
        p.one = p.one.max(all.into_iter().max().unwrap_or(0));
        let mut at = s.current(s.main);
        while let Some(i) = at {
            let n = &mut s.nodes[i];
            n.memory = (n.memory.0.max(own), n.memory.1.max(sum));
            at = n.parent;
        }
    }
}

// ---- Output ----

fn ms(d: Duration) -> f64 {
    (d.as_secs_f64() * 1e6).round() / 1e3
}

fn int(n: u64) -> Json {
    Json::Int(n as i64)
}

/// Write the file and stop recording.
pub fn finish() {
    if on() {
        sample();
        write(true);
    }
}

fn write(finished: bool) {
    ON.store(false, Relaxed);
    let Some(mut s) = state().take() else { return };
    flush(&mut s);
    // Phases that are still open count up to now.
    for o in std::mem::take(&mut s.open).into_values().flat_map(|stack| {
        let mut below = Duration::ZERO;
        let mut out = vec![];
        for o in stack.into_iter().rev() {
            let time = o.since.elapsed();
            out.push((o.node, time, o.below + below));
            below = time;
        }
        out
    }) {
        s.nodes[o.0].close(o.1, o.2);
    }
    s.peaks.own = s.peaks.own.max(status("self", "VmHWM:"));
    let mut phases: Vec<(String, Json)> = s
        .nodes
        .iter()
        .enumerate()
        .map(|(i, n)| {
            let j = Json::obj([
                ("count", int(n.count)),
                ("ms", Json::Number(ms(n.total))),
                ("own_ms", Json::Number(ms(n.own))),
                ("pd_kb", int(n.memory.0)),
                ("solvers_kb", int(n.memory.1)),
            ]);
            (s.path(Some(i)), j)
        })
        .collect();
    phases.sort_by(|a, b| a.0.cmp(&b.0));
    let sums =
        s.sums.iter().map(|(k, v)| (k.to_string(), Json::obj([("n", int(v.0)), ("sum", int(v.1)), ("max", int(v.2))])));
    let made = s.keys.iter().map(|(k, v)| {
        let all = v.values().fold((0, 0), |a, b| (a.0 + b.0, a.1 + b.1));
        let once: u64 = v.values().map(|(n, w)| w / n).sum();
        let j = Json::obj([
            ("made", int(all.0)),
            ("distinct", int(v.len() as u64)),
            ("weight", int(all.1)),
            ("distinct_weight", int(once)),
            ("most", int(v.values().map(|x| x.0).max().unwrap_or(0))),
        ]);
        (k.to_string(), j)
    });
    let items =
        s.items.iter().map(|(p, l, d)| Json::Array(vec![p.as_str().into(), l.as_str().into(), Json::Number(ms(*d))]));
    // One row per query, with names for the columns: there can be very many.
    let columns = [
        "phase",
        "session",
        "logic",
        "declarations",
        "assertions",
        "quantifiers",
        "nesting",
        "assumptions",
        "sent",
        "scope",
        "load_ms",
        "solve_ms",
        "result",
        "exact",
        "renamed",
        "shape",
    ];
    let hex = |h: u64| Json::from(format!("{h:016x}"));
    let queries = s.queries.iter().map(|(node, q)| {
        Json::Array(vec![
            s.path(*node).into(),
            int(q.session),
            q.logic.as_str().into(),
            int(q.declarations),
            int(q.assertions),
            int(q.quantifiers),
            int(q.nesting),
            int(q.assumptions),
            int(q.sent),
            int(q.scope),
            Json::Number(ms(q.load)),
            Json::Number(ms(q.solve)),
            q.result.as_str().into(),
            hex(q.exact),
            hex(q.renamed),
            hex(q.shape),
        ])
    });
    let out = Json::obj([
        ("finished", Json::Bool(finished)),
        ("wall_ms", Json::Number(ms(s.begin.elapsed()))),
        (
            "memory_kb",
            Json::obj([
                ("pd", int(s.peaks.own)),
                ("solvers", int(s.peaks.solvers)),
                ("one_solver", int(s.peaks.one)),
                ("together", int(s.peaks.together)),
            ]),
        ),
        ("solver_processes", int(s.peaks.processes)),
        ("phases", Json::Object(phases)),
        ("counters", Json::obj(sums)),
        ("made", Json::obj(made)),
        ("items", Json::Array(items.collect())),
        ("query_columns", Json::arr(columns)),
        ("queries", Json::Array(queries.collect())),
    ]);
    let failed = |e: std::io::Error| eprintln!("pudding: profile {}: {e}", s.file.display());
    let _ = std::fs::write(&s.file, out.to_compact() + "\n").map_err(failed);
    if s.keep > 0 {
        let dir = s.file.with_extension("slowest");
        let _ = std::fs::create_dir_all(&dir).map_err(failed);
        for (i, (_, _, text)) in s.slowest.iter().enumerate() {
            let _ = std::fs::write(dir.join(format!("{:03}.smt2", i + 1)), text).map_err(failed);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nothing_is_recorded_unless_asked_for() {
        assert!(!on());
        let _a = span("a");
        add("n", 1);
        made("m", 1, 1);
        assert!(context().is_none());
        assert!(state().is_none());
        assert_eq!(within(None, || 3), 3);
        finish();
    }
}
