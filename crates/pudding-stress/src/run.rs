//! Running `pudding` and `pudding-ref` with a limit on time.

use pudding_util::Json;
use std::fs::{self, File};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub struct Tools {
    pub pd: PathBuf,
    pub oracle: PathBuf,
    pub timeout: Duration,
}

#[derive(Clone, Debug)]
pub struct Output {
    /// `None` after a signal or a timeout.
    pub code: Option<i32>,
    pub signal: Option<i32>,
    pub timed_out: bool,
    pub stdout: String,
    pub stderr: String,
    pub ms: u64,
}

impl Output {
    pub fn json(&self) -> Option<Json> {
        Json::parse(&self.stdout).ok()
    }
    /// Why the run is no regular answer.
    pub fn failure(&self) -> Option<String> {
        match self.code {
            _ if self.timed_out => Some("timeout".into()),
            None => Some(format!("signal {}", self.signal.unwrap_or(0))),
            Some(4) => Some("exit 4".into()),
            Some(c) if c > 4 => Some(format!("exit {c}")),
            _ if self.stderr.contains("panicked at") => Some("panic".into()),
            _ => None,
        }
    }
}

/// Run a program in its own process group, so that a timeout also ends the solver below it.
/// Output goes through files in `work`, which only this call may use.
pub fn run(program: &Path, args: &[&str], cwd: &Path, work: &Path, timeout: Duration, env: &[(&str, &str)]) -> Output {
    let (out, err) = (work.join("stdout"), work.join("stderr"));
    // New files, so that nothing left over from an interrupted campaign writes into them.
    let file = |p: &Path| {
        let _ = fs::remove_file(p);
        Stdio::from(File::create(p).unwrap_or_else(|e| panic!("{}: {e}", p.display())))
    };
    let started = Instant::now();
    let mut command = Command::new(program);
    command
        .args(args)
        .current_dir(cwd)
        .envs(env.iter().copied())
        .stdin(Stdio::null())
        .stdout(file(&out))
        .stderr(file(&err))
        .process_group(0);
    let mut child = command.spawn().unwrap_or_else(|e| panic!("{}: {e}", program.display()));
    let mut pause = Duration::from_micros(500);
    let (status, timed_out) = loop {
        if let Some(s) = child.try_wait().expect("a child can be waited for") {
            break (s, false);
        }
        if started.elapsed() > timeout {
            let group = format!("-{}", child.id());
            let _ = Command::new("kill").args(["-9", "--", &group]).stderr(Stdio::null()).status();
            let _ = child.kill();
            break (child.wait().expect("a child can be waited for"), true);
        }
        std::thread::sleep(pause);
        pause = (pause * 2).min(Duration::from_millis(10));
    };
    let ms = started.elapsed().as_millis() as u64;
    let text = |p: &Path| String::from_utf8_lossy(&fs::read(p).unwrap_or_default()).into_owned();
    let signal = if timed_out { None } else { status.signal() };
    Output { code: status.code().filter(|_| !timed_out), signal, timed_out, stdout: text(&out), stderr: text(&err), ms }
}

impl Tools {
    pub fn pd(&self, args: &[&str], work: &Path) -> Output {
        self.pd_in(args, work, work, &[])
    }
    /// With another directory to run in, and changes to the environment.
    pub fn pd_in(&self, args: &[&str], cwd: &Path, work: &Path, env: &[(&str, &str)]) -> Output {
        self.limited(&self.pd, 3_000_000, args, cwd, work, env)
    }
    pub fn oracle(&self, args: &[&str], work: &Path) -> Output {
        self.limited(&self.oracle, 1_500_000, args, work, work, &[])
    }
    /// Several runs share the machine, so each gets a limit on its address space, in KiB.
    fn limited(
        &self,
        program: &Path,
        memory: usize,
        args: &[&str],
        cwd: &Path,
        work: &Path,
        env: &[(&str, &str)],
    ) -> Output {
        // glibc sets 64 MB of addresses aside for each thread, which would count as memory here.
        let script = format!("ulimit -v {memory}; MALLOC_ARENA_MAX=2 exec \"$0\" \"$@\"");
        let program = program.display().to_string();
        let mut all = vec!["-c", &script, &program];
        all.extend(args);
        run(Path::new("/bin/sh"), &all, cwd, work, self.timeout, env)
    }
}

/// Apply `f` to all items on `jobs` threads, each with a directory of its own. Results keep the
/// order of the items.
pub fn parallel<T: Sync, R: Send>(items: &[T], jobs: usize, work: &Path, f: impl Fn(&T, &Path) -> R + Sync) -> Vec<R> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let next = AtomicUsize::new(0);
    let mut out: Vec<(usize, R)> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..jobs.max(1))
            .map(|j| {
                let (next, f) = (&next, &f);
                let dir = work.join(format!("w{j}"));
                s.spawn(move || {
                    fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
                    let mut mine = vec![];
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(item) = items.get(i) else { break mine };
                        mine.push((i, f(item, &dir)));
                    }
                })
            })
            .collect();
        workers.into_iter().flat_map(|w| w.join().expect("a worker does not panic")).collect()
    });
    out.sort_by_key(|x| x.0);
    out.into_iter().map(|x| x.1).collect()
}
