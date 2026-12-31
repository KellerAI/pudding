//! The `z3 -in` subprocess backend.
//!
//! Each command is followed by `(echo "<sentinel>")`; its answer is everything printed
//! before the sentinel. Separate threads write stdin and drain stdout and stderr, so no
//! amount of output can block either side. The session remembers what is in scope: after
//! a kill or crash the next command starts a new process and restores it.
//!
//! A command that Z3 does not carry out must not go unnoticed, and must not end the session
//! either. Z3 may cancel the command after a check that ran out of time, for example. Such a
//! command is tried again in a new process. If that fails too, the scope it belongs to is *lost*:
//! until it is popped, every check in it is undecided, and nothing is sent.

use std::collections::HashMap;
use std::fmt::Write as _;
use std::fs::File;
use std::io::{BufRead, BufReader, ErrorKind, Read, Write};
use std::path::PathBuf;
use std::process::{Child, Command as Process, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{channel, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Mutex, RwLock};
use std::thread;
use std::time::{Duration, Instant};

use crate::script::{Command, Script};
use crate::sexpr::SExpr;
use crate::solver::{Response, SatResult, SmtError, Solver, UnknownReason, Value};
use crate::symbol::{decode, encode};
use crate::term::{Sort, Term};
use crate::watch::Watch;
use pudding_util::profile;

/// The version whose answers were compared over the whole corpus. Others run with a warning.
pub const TESTED: &str = "4.13.3";

/// What sessions use unless their configuration says otherwise. One per process: which Z3 runs is
/// a property of the installation, not of a query.
#[derive(Clone, Debug, Default)]
pub struct Setup {
    /// `None` stands for `$PUDDING_Z3`, or else `z3` from `PATH`.
    pub program: Option<PathBuf>,
    /// Write what each session sends to a file of its own in this directory, as SMT-LIB text that
    /// Z3 can run again. Answers and times are comments.
    pub dump: Option<PathBuf>,
}

static SETUP: RwLock<Setup> = RwLock::new(Setup { program: None, dump: None });

/// Set what later sessions use.
pub fn configure(setup: Setup) {
    *SETUP.write().unwrap_or_else(|e| e.into_inner()) = setup;
}

fn setup() -> Setup {
    SETUP.read().unwrap_or_else(|e| e.into_inner()).clone()
}

fn program() -> PathBuf {
    let named = std::env::var_os("PUDDING_Z3").filter(|p| !p.is_empty()).map(PathBuf::from);
    setup().program.or(named).unwrap_or_else(|| "z3".into())
}

/// A file for the next session, if sessions are to be written down.
fn dump_file() -> Option<PathBuf> {
    static SESSIONS: AtomicUsize = AtomicUsize::new(1);
    setup().dump.map(|d| d.join(format!("session-{:04}.smt2", SESSIONS.fetch_add(1, Ordering::Relaxed))))
}

/// The version of the Z3 that sessions use by default, such as `4.13.3`.
pub fn installed_version() -> Result<String, SmtError> {
    version_of(&Z3Config::default()).map(|v| number(&v).to_string())
}

/// `4.13.3` from `Z3 version 4.13.3 - 64 bit`.
pub fn number(version: &str) -> &str {
    version.trim_start_matches("Z3 version ").split(' ').next().unwrap_or(version)
}

#[derive(Clone, Debug)]
pub struct Z3Config {
    pub program: PathBuf,
    pub args: Vec<String>,
    /// Memory that one process may use, in megabytes. A check that needs more has no answer.
    pub memory: Option<u32>,
    /// Limit for each check, enforced by Z3 itself.
    pub timeout: Option<Duration>,
    /// How long past `timeout` a check may run before the process is killed.
    pub grace: Duration,
    /// Wall-clock limit for every command that is not a check.
    pub command_timeout: Duration,
    pub seed: Option<u32>,
    /// Further options, such as `(":smt.mbqi", "false")`.
    pub options: Vec<(String, String)>,
    /// The logic that all sessions of this configuration stay in, which selects the solver inside
    /// Z3. A term outside it is an error.
    pub logic: Option<&'static str>,
    /// Send what changes the scope, and the options, along with the next question, instead of
    /// waiting for Z3 after each command. An error in it then comes to light with that question; it
    /// still names its own command.
    pub batch: bool,
    /// Keep every command for [`Solver::transcript`] and [`Z3Solver::last_query`]. Without it
    /// both show only the options, and what a popped scope held is freed.
    pub keep: bool,
    /// Append the SMT-LIB text of every command here before it is sent.
    pub log_file: Option<PathBuf>,
}

impl Default for Z3Config {
    fn default() -> Z3Config {
        Z3Config {
            program: program(),
            args: vec!["-in".to_string(), "-smt2".to_string()],
            memory: Some(2048),
            timeout: None,
            grace: Duration::from_secs(2),
            command_timeout: Duration::from_secs(120),
            seed: None,
            options: Vec::new(),
            logic: None,
            batch: false,
            keep: true,
            log_file: None,
        }
    }
}

pub struct Z3Solver {
    config: Z3Config,
    version: String,
    process: Option<Z3Process>,
    /// Options in force; replayed first in a new process.
    options: Vec<(String, String)>,
    /// Declarations and assertions in scope; one entry per open scope plus the outermost.
    frames: Vec<Vec<Command>>,
    /// The frame in which something could not be told to the solver, and why.
    lost: Option<(usize, String)>,
    /// Commands that `frames` knows and the process does not yet.
    queue: String,
    transcript: Script,
    log: Option<File>,
    /// Only while a profile is recorded.
    watch: Option<Box<Watch>>,
}

const TIMEOUT: &str = ":timeout";

impl Z3Solver {
    /// Start a session. Fails with [`SmtError::Unavailable`] when Z3 cannot be run.
    pub fn new(config: Z3Config) -> Result<Z3Solver, SmtError> {
        let version = version_of(&config)?;
        let log = match config.log_file.clone().or_else(dump_file) {
            None => None,
            Some(path) => {
                let file = File::options().create(true).append(true).open(&path);
                Some(file.map_err(|e| SmtError::Usage(format!("cannot open log {}: {e}", path.display())))?)
            }
        };
        let mut transcript = Script::new();
        if let Some(seed) = config.seed {
            for key in [":smt.random_seed", ":sat.random_seed"] {
                transcript.push_command(Command::SetOption(key.to_string(), seed.to_string()));
            }
        }
        for (k, v) in &config.options {
            transcript.push_command(Command::SetOption(k.clone(), v.clone()));
        }
        if let Some(logic) = config.logic {
            transcript.push_command(Command::SetLogic(logic.to_string()));
        }
        if let Some(limit) = config.timeout {
            transcript.push_command(timeout_option(Some(limit)));
        }
        let mut options = Vec::new();
        for c in transcript.commands() {
            if let Command::SetOption(k, v) = c {
                set(&mut options, k, v);
            }
        }
        let watch = profile::on().then(|| Box::new(Watch::new(transcript.to_smtlib(), config.logic)));
        let mut solver = Z3Solver {
            config,
            version,
            process: None,
            options,
            frames: vec![vec![]],
            lost: None,
            queue: String::new(),
            transcript,
            log,
            watch,
        };
        solver.write_log(&solver.transcript.to_smtlib())?;
        if !solver.config.batch {
            solver.ready()?;
        }
        Ok(solver)
    }

    /// `z3` from `PATH` with a per-check limit.
    pub fn with_timeout(limit: Duration) -> Result<Z3Solver, SmtError> {
        Z3Solver::new(Z3Config { timeout: Some(limit), ..Z3Config::default() })
    }

    /// The last check as a self-contained script; see [`Script::last_query`].
    pub fn last_query(&self) -> Option<Script> {
        self.transcript.last_query()
    }

    fn write_log(&mut self, text: &dyn std::fmt::Display) -> Result<(), SmtError> {
        match &mut self.log {
            None => Ok(()),
            Some(f) => write!(f, "{text}").map_err(|e| SmtError::Usage(format!("cannot write the solver log: {e}"))),
        }
    }

    /// Everything a new process has to be told, one item per command, with the frame it is in.
    ///
    /// Z3 applies its time limit to every command, and a `push` can take long after much has been
    /// asserted. So the limit comes last: what is in scope should not be lost to it.
    fn state(&self) -> impl Iterator<Item = (Option<usize>, Command)> + '_ {
        let logic = self.config.logic.map(|l| (None, Command::SetLogic(l.to_string())));
        let option = |(k, v): &(String, String)| (None, Command::SetOption(k.clone(), v.clone()));
        let scope = self.frames.iter().enumerate().flat_map(|(i, frame)| {
            let open = (i > 0).then_some(Command::Push);
            open.into_iter().chain(frame.iter().cloned()).map(move |c| (Some(i), c))
        });
        let (last, first): (Vec<_>, Vec<_>) =
            self.options.iter().map(option).partition(|(_, c)| matches!(c, Command::SetOption(k, _) if k == TIMEOUT));
        first.into_iter().chain(logic).chain(scope).chain(last)
    }

    /// What the process has yet to be told, after starting one if there is none.
    fn news(&mut self) -> Result<String, SmtError> {
        if self.process.is_some() {
            return Ok(std::mem::take(&mut self.queue));
        }
        self.queue.clear();
        let mut process = Z3Process::spawn(&self.config)?;
        greet(&mut process, &self.config)?;
        self.process = Some(process);
        let mut text = String::new();
        for (_, c) in self.state() {
            let _ = writeln!(text, "{c}");
        }
        Ok(text)
    }

    /// Start a process and tell it what is in scope one by one, to find out what it does not take.
    /// The frame of that command is lost, or the command is wrong and the error names it.
    fn start_slowly(&mut self) -> Result<(), SmtError> {
        self.queue.clear();
        self.process = None;
        let mut process = Z3Process::spawn(&self.config)?;
        let state: Vec<_> = self.state().collect();
        for (frame, c) in state {
            match process.expect_silence(&c, self.config.command_timeout) {
                Ok(()) => {}
                Err(e) if e.is_lost() && frame.is_some() => {
                    self.lost = Some((frame.expect("just checked"), e.to_string()));
                    return Ok(());
                }
                Err(e) => return Err(e),
            }
        }
        self.process = Some(process);
        Ok(())
    }

    /// Bring the process up to date and send `question` with a limit for its answer, all in one
    /// go. `None` if something in scope is lost.
    fn put(&mut self, question: &str, limit: Option<Duration>) -> Result<Option<Result<String, Failure>>, SmtError> {
        // A process that did not take the news is replaced once before the slow way.
        let tries = if self.process.is_some() { 2 } else { 1 };
        for _ in 0..tries {
            if self.lost.is_some() {
                return Ok(None);
            }
            let news = self.news()?;
            if let Some(w) = &mut self.watch {
                w.sent += (news.len() + question.len()) as u64;
            }
            let settling = self.config.command_timeout;
            let process = self.process.as_mut().expect("just started");
            if news.is_empty() {
                return Ok(Some(process.exchange(question, limit)));
            }
            let sent = process.send(&news).and_then(|first| Ok((first, process.send(question)?)));
            if let Ok((first, second)) = sent {
                let begin = self.watch.is_some().then(Instant::now);
                let taken = process.receive(&first, Some(settling));
                if let (Some(w), Some(begin)) = (&mut self.watch, begin) {
                    w.load += begin.elapsed();
                }
                if matches!(taken, Ok(answer) if answer.trim().is_empty()) {
                    return Ok(Some(process.receive(&second, limit)));
                }
            }
            self.process = None;
        }
        self.start_slowly()?;
        Ok(self.process.as_mut().map(|p| p.exchange(question, limit)))
    }

    /// Bring the process up to date.
    fn ready(&mut self) -> Result<(), SmtError> {
        match self.put("", Some(self.config.command_timeout))? {
            Some(Err(_)) => self.process = None,
            Some(Ok(_)) | None => {}
        }
        Ok(())
    }

    fn lost_error(&self, command: &Command) -> SmtError {
        let message = self.lost.as_ref().map_or_else(String::new, |(_, why)| why.clone());
        SmtError::Process { command: command.to_string(), message }
    }

    /// Send a command that is not a check and read its answer. A process that failed is
    /// discarded, so the next command starts afresh.
    fn ask(&mut self, command: &Command) -> Result<(String, Vec<SExpr>), SmtError> {
        let (text, limit) = (command.to_string(), self.config.command_timeout);
        let Some(result) = self.put(&text, Some(limit))? else { return Err(self.lost_error(command)) };
        let result = understood(&text, limit, result);
        if result.as_ref().is_err_and(SmtError::is_lost) {
            self.process = None;
        }
        result
    }

    /// Carry out a command that changes what is in scope, and `record` it. If the solver does not
    /// take it, the frame it belongs to is lost.
    fn change(&mut self, command: &Command, record: impl FnOnce(&mut Self)) -> Result<(), SmtError> {
        if self.config.batch || self.lost.is_some() {
            let _ = writeln!(self.queue, "{command}");
            record(self);
            return Ok(());
        }
        match self.silent(command) {
            Err(e) if e.is_lost() => {}
            other => other?,
        }
        // Without a process the next one gets everything recorded, this included.
        record(self);
        if self.process.is_none() {
            self.ready()?;
        }
        Ok(())
    }

    fn silent(&mut self, command: &Command) -> Result<(), SmtError> {
        let (text, answer) = self.ask(command)?;
        if answer.is_empty() {
            Ok(())
        } else {
            Err(protocol(command, &text))
        }
    }

    fn set_option_now(&mut self, key: &str, value: &str) -> Result<(), SmtError> {
        if self.options.iter().any(|(k, v)| k == key && v == value) {
            return Ok(());
        }
        let old = self.options.clone();
        set(&mut self.options, key, value);
        let result = if self.config.batch {
            if key == TIMEOUT {
                let _ = writeln!(self.queue, "{}", Command::SetOption(key.to_string(), value.to_string()));
            } else {
                self.process = None;
            }
            Ok(())
        } else if key == TIMEOUT {
            self.silent(&Command::SetOption(key.to_string(), value.to_string()))
        } else {
            // Most options only take full effect before the first assertion.
            self.process = None;
            self.ready()
        };
        if result.as_ref().is_err_and(SmtError::is_lost) {
            // The next process starts with the option in place.
            self.process = None;
            return Ok(());
        }
        if result.is_err() {
            self.options = old;
            self.process = None;
        }
        result
    }

    fn check(&mut self, command: &Command) -> Result<SatResult, SmtError> {
        let deadline = self.config.timeout.map(|t| t + self.config.grace);
        let text = command.to_string();
        let Some(answer) = self.put(&text, deadline)? else {
            let why = self.lost.as_ref().map_or_else(String::new, |(_, why)| why.clone());
            return Ok(SatResult::Unknown(UnknownReason::ProcessFailure(why)));
        };
        let failure = match answer {
            Ok(out) => match parse_answer(&text, &out) {
                Ok(answer) => match answer.as_slice() {
                    [SExpr::Atom(a)] if a == "sat" => return Ok(SatResult::Sat),
                    [SExpr::Atom(a)] if a == "unsat" => return Ok(SatResult::Unsat),
                    [SExpr::Atom(a)] if a == "unknown" => return self.reason_unknown(),
                    _ => return Err(protocol(command, &out)),
                },
                Err(SmtError::Solver { message, .. }) if message.contains("canceled") => UnknownReason::Timeout,
                Err(SmtError::Solver { message, .. }) if message.contains("out of memory") => {
                    UnknownReason::ProcessFailure(message)
                }
                Err(e) => return Err(e),
            },
            Err(Failure::Deadline) => UnknownReason::Timeout,
            Err(Failure::Died(message)) => UnknownReason::ProcessFailure(message),
        };
        self.process = None;
        Ok(SatResult::Unknown(failure))
    }

    fn reason_unknown(&mut self) -> Result<SatResult, SmtError> {
        const ASK: &str = "(get-info :reason-unknown)";
        let limit = self.config.command_timeout;
        let result = self.process.as_mut().expect("it just answered").ask(ASK, limit);
        let answer = match result {
            Ok((_, answer)) => answer,
            Err(e) if e.is_lost() => {
                self.process = None;
                return Ok(SatResult::Unknown(UnknownReason::ProcessFailure(e.to_string())));
            }
            Err(e) => return Err(e),
        };
        let reason = match answer.first().and_then(SExpr::as_list) {
            Some([_, SExpr::Str(s) | SExpr::Atom(s)]) => s.clone(),
            Some([_, other]) => other.to_string(),
            _ => String::new(),
        };
        Ok(SatResult::Unknown(if reason.contains("timeout") || reason.contains("canceled") {
            UnknownReason::Timeout
        } else if reason.contains("incomplete") {
            UnknownReason::Incomplete(reason)
        } else {
            UnknownReason::Other(reason)
        }))
    }

    fn execute(&mut self, command: &Command) -> Result<Response, SmtError> {
        match command {
            Command::SetOption(k, v) => {
                self.set_option_now(k, v)?;
                if k == TIMEOUT {
                    // Keep the backstop in step with the limit Z3 was given.
                    self.config.timeout = match v.parse::<u32>() {
                        Ok(ms) if ms != u32::MAX => Some(Duration::from_millis(ms.into())),
                        _ => None,
                    };
                }
            }
            Command::SetLogic(_) => return Err(SmtError::Usage("the logic is part of the configuration".into())),
            Command::Comment(_) => self.top().push(command.clone()),
            Command::DeclareSort(_)
            | Command::DeclareEnum(_)
            | Command::DeclareFun(_)
            | Command::Assert(_)
            | Command::AssertNamed(..) => {
                self.change(command, |s| s.top().push(command.clone()))?;
            }
            Command::Push => {
                self.change(command, |s| s.frames.push(Vec::new()))?;
            }
            Command::Pop(n) => {
                if *n >= self.frames.len() {
                    let open = self.frames.len() - 1;
                    return Err(SmtError::Usage(format!("pop {n} with {open} open scopes")));
                }
                let left = self.frames.len() - n;
                self.change(command, |s| {
                    s.frames.truncate(left);
                    if s.lost.as_ref().is_some_and(|(frame, _)| *frame >= left) {
                        s.lost = None;
                    }
                })?;
            }
            Command::CheckSat => return self.check(command).map(Response::Check),
            Command::CheckSatAssuming(literals) => {
                if let Some(t) = literals.iter().find(|t| !t.is_literal()) {
                    return Err(SmtError::Usage(format!("assumption {t} is not a literal")));
                }
                return self.check(command).map(Response::Check);
            }
            Command::GetUnsatCore => {
                let (text, answer) = self.ask(command)?;
                let [SExpr::List(items)] = answer.as_slice() else { return Err(protocol(command, &text)) };
                let name = |e: &SExpr| match e {
                    SExpr::Atom(a) => Some(decode(a)),
                    // Spelled as the printer spells it, so it compares equal to the literal.
                    SExpr::List(l) => match l.as_slice() {
                        [SExpr::Atom(not), SExpr::Atom(a)] if not == "not" => {
                            Some(format!("(not {})", encode(&decode(a))))
                        }
                        _ => None,
                    },
                    SExpr::Str(_) => None,
                };
                let names: Option<Vec<String>> = items.iter().map(name).collect();
                return names.map(Response::UnsatCore).ok_or_else(|| protocol(command, &text));
            }
            Command::GetValue(terms) => {
                let (text, answer) = self.ask(command)?;
                let values = match answer.as_slice() {
                    [SExpr::List(pairs)] if pairs.len() == terms.len() => {
                        terms.iter().zip(pairs).map(|(t, p)| read_value(t, p)).collect::<Option<Vec<Value>>>()
                    }
                    _ => None,
                };
                return values.map(Response::Values).ok_or_else(|| protocol(command, &text));
            }
            Command::GetModel => return self.ask(command).map(|(text, _)| Response::Model(text)),
        }
        Ok(Response::Done)
    }

    fn top(&mut self) -> &mut Vec<Command> {
        self.frames.last_mut().expect("the outermost frame is never popped")
    }
}

impl Solver for Z3Solver {
    fn version(&self) -> &str {
        &self.version
    }

    fn run(&mut self, command: &Command) -> Result<Response, SmtError> {
        self.write_log(&format_args!("{command}\n"))?;
        if let Some(w) = self.watch.as_mut().filter(|_| !command.is_check()) {
            w.tell(command);
        }
        let begin = Instant::now();
        let response = self.execute(command)?;
        if let Response::Check(r) = &response {
            if let Some(w) = &mut self.watch {
                w.solve = begin.elapsed().saturating_sub(w.load);
                w.checked(command, &r.to_string());
            }
            let text = r.to_string().replace('\n', " ");
            self.write_log(&format_args!("; {text}, {:.1} ms\n", begin.elapsed().as_secs_f64() * 1e3))?;
        }
        match command {
            // Applied by restarting with the option in place, so it belongs at the start.
            Command::SetOption(k, v) if k != TIMEOUT => self.transcript.set_leading_option(k, v),
            _ if self.config.keep => {
                self.transcript.push_command(command.clone());
            }
            _ => {}
        }
        Ok(response)
    }

    /// Commands that returned `Err` are left out: they had no effect. Options other than
    /// the timeout are gathered at the start.
    fn transcript(&self) -> &Script {
        &self.transcript
    }

    fn set_timeout(&mut self, limit: Option<Duration>) -> Result<(), SmtError> {
        self.run(&timeout_option(limit)).map(drop)
    }
}

/// `u32::MAX` is Z3's own default and means no limit.
fn timeout_option(limit: Option<Duration>) -> Command {
    let ms = limit.map_or(u32::MAX, |d| d.as_millis().clamp(1, u128::from(u32::MAX - 1)) as u32);
    Command::SetOption(TIMEOUT.to_string(), ms.to_string())
}

fn set(options: &mut Vec<(String, String)>, key: &str, value: &str) {
    match options.iter_mut().find(|(k, _)| k == key) {
        Some(slot) => slot.1 = value.to_string(),
        None => options.push((key.to_string(), value.to_string())),
    }
}

fn protocol(command: &Command, output: &str) -> SmtError {
    SmtError::Protocol { command: command.to_string(), message: format!("{:?}", output.trim()) }
}

/// Read `(term value)`; `None` when the value is not a concrete value of the term's sort.
fn read_value(term: &Term, pair: &SExpr) -> Option<Value> {
    let [_, value] = pair.as_list()? else { return None };
    let atom = match value {
        // `(as name Sort)`
        SExpr::List(l) => match l.as_slice() {
            [SExpr::Atom(head), SExpr::Atom(name), _] if head == "as" => name,
            _ => return None,
        },
        _ => value.as_atom()?,
    };
    match term.sort() {
        Sort::Bool => atom.parse().ok().map(Value::Bool),
        Sort::Enum(e) => {
            let name = decode(atom);
            e.constructors().contains(&name).then_some(Value::Enum(name))
        }
        Sort::Uninterpreted(_) => Some(Value::Element(decode(atom))),
    }
}

/// Parse an answer, turning any `(error ...)` in it into `Err`.
fn parse_answer(command: &str, output: &str) -> Result<Vec<SExpr>, SmtError> {
    let answer = SExpr::parse_all(output).map_err(|e| SmtError::Protocol {
        command: command.to_string(),
        message: format!("{e} in {:?}", output.trim()),
    })?;
    match answer.iter().find_map(SExpr::as_error) {
        Some(m) => Err(SmtError::Solver { command: command.to_string(), message: m.to_string() }),
        None => Ok(answer),
    }
}

/// `program --version`, remembered per program because sessions are created often.
fn version_of(config: &Z3Config) -> Result<String, SmtError> {
    static KNOWN: Mutex<Option<HashMap<PathBuf, String>>> = Mutex::new(None);
    let mut known = KNOWN.lock().unwrap_or_else(|e| e.into_inner());
    let known = known.get_or_insert_with(HashMap::new);
    if let Some(v) = known.get(&config.program) {
        return Ok(v.clone());
    }
    let out = Process::new(&config.program)
        .arg("--version")
        .stdin(Stdio::null())
        .output()
        .map_err(|e| unavailable(config, &e))?;
    let version = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if !out.status.success() || version.is_empty() {
        let reason = format!("`--version` failed ({}): {}", out.status, String::from_utf8_lossy(&out.stderr).trim());
        return Err(SmtError::Unavailable { program: config.program.display().to_string(), reason });
    }
    known.insert(config.program.clone(), version.clone());
    Ok(version)
}

fn unavailable(config: &Z3Config, e: &std::io::Error) -> SmtError {
    let reason = match e.kind() {
        ErrorKind::NotFound => "program not found; install Z3 and make sure it is on PATH".to_string(),
        _ => e.to_string(),
    };
    SmtError::Unavailable { program: config.program.display().to_string(), reason }
}

/// How long the first process may take to say anything at all.
const FIRST_WORD: Duration = Duration::from_secs(30);

/// Ask the first process of a program for a sign of life. One that never answers would otherwise use
/// up the time for every single command.
fn greet(process: &mut Z3Process, config: &Z3Config) -> Result<(), SmtError> {
    static ANSWERS: Mutex<Vec<(PathBuf, Vec<String>)>> = Mutex::new(vec![]);
    let known = || ANSWERS.lock().unwrap_or_else(|e| e.into_inner());
    let this = (config.program.clone(), config.args.clone());
    if known().contains(&this) {
        return Ok(());
    }
    let limit = FIRST_WORD.min(config.command_timeout);
    let reason = match process.exchange("", Some(limit)) {
        Ok(_) => {
            known().push(this);
            return Ok(());
        }
        Err(Failure::Deadline) => format!("it did not answer within {limit:?}"),
        Err(Failure::Died(why)) => format!("it ended at once: {why}"),
    };
    Err(SmtError::Unavailable { program: config.program.display().to_string(), reason })
}

enum Failure {
    Deadline,
    Died(String),
}

/// The answer to a command that is not a check.
fn understood(
    command: &str,
    limit: Duration,
    answer: Result<String, Failure>,
) -> Result<(String, Vec<SExpr>), SmtError> {
    let failed = |message| SmtError::Process { command: command.to_string(), message };
    match answer {
        Ok(out) => parse_answer(command, &out).map(|answer| (out, answer)),
        Err(Failure::Deadline) => Err(failed(format!("no answer within {limit:?}"))),
        Err(Failure::Died(m)) => Err(failed(m)),
    }
}

/// Carry text to or from a child. Without room for another thread the solver is not there, which
/// is no reason to give up everything else.
fn relay(f: impl FnOnce() + Send + 'static) -> Result<(), SmtError> {
    let started = thread::Builder::new().stack_size(256 * 1024).spawn(f);
    started.map(drop).map_err(|e| SmtError::Process {
        command: "start of the solver".into(),
        message: format!("no thread could be started: {e}"),
    })
}

/// One child process. Dropping it kills the child; its threads then end by themselves.
struct Z3Process {
    child: Child,
    input: Sender<String>,
    lines: Receiver<String>,
    stderr: Arc<Mutex<String>>,
    /// Disconnects once stderr is read to its end.
    stderr_end: Receiver<()>,
    exchanges: u64,
}

impl Z3Process {
    fn spawn(config: &Z3Config) -> Result<Z3Process, SmtError> {
        let _phase = profile::span("start of a solver process");
        let mut child = Process::new(&config.program)
            .args(&config.args)
            .args(config.memory.map(|mb| format!("-memory:{mb}")))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| unavailable(config, &e))?;
        profile::started(child.id());
        let mut stdin = child.stdin.take().expect("stdin is piped");
        let stdout = child.stdout.take().expect("stdout is piped");
        let mut errors = child.stderr.take().expect("stderr is piped");

        let (input, texts) = channel::<String>();
        relay(move || {
            for text in texts {
                // A dead child shows up as the end of its output.
                if stdin.write_all(text.as_bytes()).and_then(|()| stdin.flush()).is_err() {
                    return;
                }
            }
        })?;

        let (output, lines) = channel::<String>();
        relay(move || {
            let mut reader = BufReader::new(stdout);
            let mut line = Vec::new();
            while matches!(reader.read_until(b'\n', &mut line), Ok(n) if n > 0) {
                if output.send(String::from_utf8_lossy(&line).into_owned()).is_err() {
                    return;
                }
                line.clear();
            }
        })?;

        let stderr = Arc::new(Mutex::new(String::new()));
        let sink = Arc::clone(&stderr);
        let (reading, stderr_end) = channel::<()>();
        relay(move || {
            let _reading = reading;
            const KEEP: usize = 64 * 1024;
            let mut buffer = [0u8; 4096];
            while let Ok(n @ 1..) = errors.read(&mut buffer) {
                let mut sink = sink.lock().unwrap_or_else(|e| e.into_inner());
                if sink.len() < KEEP {
                    sink.push_str(&String::from_utf8_lossy(&buffer[..n]));
                }
            }
        })?;
        Ok(Z3Process { child, input, lines, stderr, stderr_end, exchanges: 0 })
    }

    /// Send text and return everything printed in response.
    fn exchange(&mut self, text: &str, limit: Option<Duration>) -> Result<String, Failure> {
        let sentinel = self.send(text)?;
        self.receive(&sentinel, limit)
    }

    /// Send text. The answer ends with what is returned.
    fn send(&mut self, text: &str) -> Result<String, Failure> {
        self.exchanges += 1;
        let sentinel = format!("--done-{}--", self.exchanges);
        if self.input.send(format!("{text}\n(echo \"{sentinel}\")\n")).is_err() {
            return Err(self.death());
        }
        Ok(sentinel)
    }

    /// Everything printed up to `sentinel`.
    fn receive(&mut self, sentinel: &str, limit: Option<Duration>) -> Result<String, Failure> {
        let deadline = limit.map(|l| Instant::now() + l);
        let mut out = String::new();
        loop {
            let line = match deadline {
                None => self.lines.recv().map_err(|_| RecvTimeoutError::Disconnected),
                Some(d) => self.lines.recv_timeout(d.saturating_duration_since(Instant::now())),
            };
            match line {
                Ok(line) => match line.trim_end().strip_suffix(sentinel) {
                    Some(before) => {
                        out.push_str(before);
                        return Ok(out);
                    }
                    None => out.push_str(&line),
                },
                Err(RecvTimeoutError::Timeout) => return Err(Failure::Deadline),
                Err(RecvTimeoutError::Disconnected) => {
                    return Err(match self.death() {
                        Failure::Died(m) if !out.trim().is_empty() => {
                            Failure::Died(format!("{m}; last output: {}", out.trim()))
                        }
                        other => other,
                    });
                }
            }
        }
    }

    /// Describe why the child stopped answering. The end of its output says neither that it has
    /// exited nor that the thread reading stderr has caught up, so wait for both, within a limit.
    fn death(&mut self) -> Failure {
        const PATIENCE: Duration = Duration::from_secs(2);
        let deadline = Instant::now() + PATIENCE;
        let status = loop {
            match self.child.try_wait() {
                Ok(Some(s)) => break s.to_string(),
                Ok(None) if Instant::now() < deadline => thread::sleep(Duration::from_millis(1)),
                // Alive without output, so useless. Killing it also ends its stderr.
                _ => {
                    let _ = self.child.kill();
                    break "closed its output".to_string();
                }
            }
        };
        // Nothing is ever sent: this returns when the reader is done, or gives up on a pipe that
        // a process started by the child still holds open.
        let _ = self.stderr_end.recv_timeout(PATIENCE);
        let stderr = self.stderr.lock().unwrap_or_else(|e| e.into_inner());
        let note = if stderr.trim().is_empty() { String::new() } else { format!("; stderr: {}", stderr.trim()) };
        Failure::Died(format!("{status}{note}"))
    }

    fn ask(&mut self, text: &str, limit: Duration) -> Result<(String, Vec<SExpr>), SmtError> {
        let answer = self.exchange(text, Some(limit));
        understood(text, limit, answer)
    }

    fn expect_silence(&mut self, command: &Command, limit: Duration) -> Result<(), SmtError> {
        let (text, answer) = self.ask(&command.to_string(), limit)?;
        if answer.is_empty() {
            Ok(())
        } else {
            Err(protocol(command, &text))
        }
    }
}

impl Drop for Z3Process {
    fn drop(&mut self) {
        profile::ending(self.child.id());
        // Errors mean it has already exited.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dropping_the_solver_ends_the_child() {
        let solver = Z3Solver::new(Z3Config::default()).expect("this test needs z3 on PATH");
        let pid = solver.process.as_ref().expect("started").child.id().to_string();
        let alive = || Process::new("kill").args(["-0", &pid]).stderr(Stdio::null()).status().unwrap().success();
        assert!(alive());
        drop(solver);
        assert!(!alive());
    }
}
