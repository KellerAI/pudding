//! Runs one checker program: literal arguments, no shell, bounded time and output.

use crate::protocol::{CONTEXT_VARIABLE, RESULT_VARIABLE};
use std::ffi::OsString;
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::mpsc::{channel, Receiver, Sender};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};
use std::{env, fs, thread};

/// Runs checkers. Tests substitute their own.
pub trait Runner {
    fn run(&self, invocation: &Invocation) -> Outcome;
    /// Path of the program file. Without it no receipt stands in for a run.
    fn locate(&self, _program: &str, _dir: &Path) -> Option<PathBuf> {
        None
    }
    /// Digest of the program file, to notice a changed checker. `None` if it cannot be found.
    fn identify(&self, _program: &str, _dir: &Path) -> Option<String> {
        None
    }
}

#[derive(Clone, Debug)]
pub struct Invocation {
    /// The program and its arguments, exactly as declared.
    pub argv: Vec<String>,
    /// Absolute.
    pub working_dir: PathBuf,
    /// Content of the context file.
    pub context: String,
    pub timeout: Duration,
}

#[derive(Clone, Debug, PartialEq)]
pub enum End {
    Exited(i32),
    /// By a signal that did not come from pudding.
    Killed,
    TimedOut(Duration),
    /// The program was not started.
    Unavailable(String),
}

#[derive(Clone, Debug)]
pub struct Outcome {
    pub end: End,
    /// Content of the result file, if the program wrote one, or why it cannot be read.
    pub result: Option<Result<Vec<u8>, String>>,
    /// The end of each stream.
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

impl Outcome {
    fn unavailable(why: impl Into<String>) -> Outcome {
        Outcome { end: End::Unavailable(why.into()), result: None, stdout: vec![], stderr: vec![] }
    }
}

const KEPT_OUTPUT: usize = 64 * 1024;
const LARGEST_RESULT: u64 = 16 * 1024 * 1024;
/// For output still in the pipes after the program ended.
const GRACE: Duration = Duration::from_millis(500);

#[derive(Clone, Debug, Default)]
pub struct ProcessRunner {
    /// Replaces `PATH` when looking for programs.
    pub search_path: Option<OsString>,
}

impl ProcessRunner {
    /// A name with a slash is relative to the working directory. Any other is looked up in the
    /// absolute entries of `PATH`; relative ones would let a project supply programs unnoticed.
    fn find(&self, program: &str, dir: &Path) -> Result<PathBuf, String> {
        if program.contains('/') {
            let path = dir.join(program);
            return match executable(&path) {
                Some(true) => Ok(path),
                Some(false) => Err(format!("`{program}` is not executable")),
                None => Err(format!("`{program}` not found")),
            };
        }
        let search = self.search_path.clone().or_else(|| env::var_os("PATH")).unwrap_or_default();
        let mut denied = false;
        for entry in env::split_paths(&search).filter(|p| p.is_absolute()) {
            match executable(&entry.join(program)) {
                Some(true) => return Ok(entry.join(program)),
                Some(false) => denied = true,
                None => {}
            }
        }
        Err(if denied { format!("`{program}` is not executable") } else { format!("`{program}` not found on PATH") })
    }
}

/// `None` if there is no such file.
fn executable(path: &Path) -> Option<bool> {
    let meta = fs::metadata(path).ok().filter(|m| m.is_file())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        Some(meta.permissions().mode() & 0o111 != 0)
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        Some(true)
    }
}

impl Runner for ProcessRunner {
    fn locate(&self, program: &str, dir: &Path) -> Option<PathBuf> {
        self.find(program, dir).ok()
    }

    fn identify(&self, program: &str, dir: &Path) -> Option<String> {
        fs::read(self.find(program, dir).ok()?).ok().map(crate::digest)
    }

    fn run(&self, invocation: &Invocation) -> Outcome {
        let Some((program, args)) = invocation.argv.split_first() else {
            return Outcome::unavailable("no program");
        };
        let path = match self.find(program, &invocation.working_dir) {
            Ok(path) => path,
            Err(why) => return Outcome::unavailable(why),
        };
        let exchange = match Exchange::new(&invocation.context) {
            Ok(x) => x,
            Err(e) => return Outcome::unavailable(format!("cannot create the context file: {e}")),
        };
        let mut command = Command::new(&path);
        command
            .args(args)
            .current_dir(&invocation.working_dir)
            .env(CONTEXT_VARIABLE, exchange.context())
            .env(RESULT_VARIABLE, exchange.result())
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            // Its own process group, so that a timeout also ends its children.
            command.arg0(program).process_group(0);
        }
        let mut child = match spawn(&mut command) {
            Ok(child) => child,
            Err(e) => return Outcome::unavailable(format!("`{program}` cannot be started: {e}")),
        };
        let (done, finished) = channel();
        let stdout = child.stdout.take().map(|s| drain(s, done.clone())).unwrap_or_default();
        let stderr = child.stderr.take().map(|s| drain(s, done)).unwrap_or_default();
        let end = match wait(&mut child, invocation.timeout) {
            Some(status) => {
                if !drained(&finished, GRACE) {
                    // A process it left behind still holds the pipes.
                    kill_group(&mut child);
                    drained(&finished, GRACE);
                }
                status.code().map_or(End::Killed, End::Exited)
            }
            None => {
                kill_group(&mut child);
                let _ = child.wait();
                drained(&finished, GRACE);
                End::TimedOut(invocation.timeout)
            }
        };
        let take = |b: Arc<Mutex<Vec<u8>>>| b.lock().map(|b| b.clone()).unwrap_or_default();
        Outcome { end, result: exchange.read_result(), stdout: take(stdout), stderr: take(stderr) }
    }
}

fn spawn(command: &mut Command) -> io::Result<Child> {
    let mut attempts = 0;
    loop {
        match command.spawn() {
            // Someone is just finishing writing the program.
            Err(e) if e.kind() == io::ErrorKind::ExecutableFileBusy && attempts < 20 => {
                attempts += 1;
                thread::sleep(Duration::from_millis(10));
            }
            other => return other,
        }
    }
}

/// `None` when time runs out.
fn wait(child: &mut Child, timeout: Duration) -> Option<ExitStatus> {
    let start = Instant::now();
    let mut pause = Duration::from_millis(1);
    loop {
        if let Ok(Some(status)) = child.try_wait() {
            return Some(status);
        }
        let left = timeout.checked_sub(start.elapsed()).filter(|d| !d.is_zero())?;
        thread::sleep(pause.min(left));
        pause = (pause * 2).min(Duration::from_millis(20));
    }
}

fn kill_group(child: &mut Child) {
    #[cfg(unix)]
    {
        extern "C" {
            fn kill(pid: i32, signal: i32) -> i32;
        }
        const SIGKILL: i32 = 9;
        if let Ok(id) = i32::try_from(child.id()) {
            // SAFETY: `kill` takes two integers and touches no memory of this process. The group
            // was created for this child, and its id is not reused while a member exists.
            unsafe { kill(-id, SIGKILL) };
        }
    }
    let _ = child.kill();
}

/// Read a stream to its end, so the program never blocks on a full pipe, and keep the tail.
fn drain(mut stream: impl Read + Send + 'static, done: Sender<()>) -> Arc<Mutex<Vec<u8>>> {
    let kept = Arc::new(Mutex::new(Vec::new()));
    let shared = kept.clone();
    thread::spawn(move || {
        let mut buffer = [0; 16 * 1024];
        loop {
            match stream.read(&mut buffer) {
                Ok(0) => break,
                Ok(n) => {
                    let Ok(mut kept) = shared.lock() else { break };
                    kept.extend_from_slice(&buffer[..n]);
                    let extra = kept.len().saturating_sub(KEPT_OUTPUT);
                    kept.drain(..extra);
                }
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(_) => break,
            }
        }
        let _ = done.send(());
    });
    kept
}

/// Wait until all readers have ended.
fn drained(finished: &Receiver<()>, limit: Duration) -> bool {
    let start = Instant::now();
    loop {
        match finished.recv_timeout(limit.saturating_sub(start.elapsed())) {
            Ok(()) => {}
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => return true,
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => return false,
        }
    }
}

/// A private directory with the context and room for the result. Removed when dropped.
struct Exchange(PathBuf);

impl Exchange {
    fn new(context: &str) -> io::Result<Exchange> {
        static COUNT: AtomicU32 = AtomicU32::new(0);
        let base = std::path::absolute(env::temp_dir())?;
        loop {
            let n = COUNT.fetch_add(1, Ordering::Relaxed);
            let dir = base.join(format!("pd-evidence-{}-{n}", std::process::id()));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&dir) {
                Ok(()) => {
                    let exchange = Exchange(dir);
                    fs::write(exchange.context(), context)?;
                    return Ok(exchange);
                }
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(e),
            }
        }
    }
    fn context(&self) -> PathBuf {
        self.0.join("context.json")
    }
    fn result(&self) -> PathBuf {
        self.0.join("result.json")
    }
    fn read_result(&self) -> Option<Result<Vec<u8>, String>> {
        let meta = fs::metadata(self.result()).ok()?;
        Some(if !meta.is_file() {
            Err("not a regular file".into())
        } else if meta.len() > LARGEST_RESULT {
            Err(format!("larger than {LARGEST_RESULT} bytes"))
        } else {
            fs::read(self.result()).map_err(|e| e.to_string())
        })
    }
}

impl Drop for Exchange {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
