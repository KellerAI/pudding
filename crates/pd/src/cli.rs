//! Runs one parsed command. Results go to `out`; progress, diagnostics and failures go to `err`.

use crate::args::{self, Command, Format, Invocation, Parsed};
use crate::color::{self, Streams, Surroundings};
use crate::engine::{self, Request, Stop};
use crate::exit::Exit;
use crate::fmt::{self, Formatted};
use crate::render;
use crate::report::{Codec, Report, VERSION};
use crate::source::{self, reason, SourceSet};
use crate::target;
use pudding_util::Json;
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};

/// Run `pudding` with the arguments after the program name, without color unless they ask for it.
pub fn run(args: &[String], out: &mut dyn Write, err: &mut dyn Write) -> Exit {
    run_in(&Surroundings::default(), args, out, err)
}

/// Like [`run`], with color where `surroundings` and `--color` call for it.
pub fn run_in(surroundings: &Surroundings, args: &[String], out: &mut dyn Write, err: &mut dyn Write) -> Exit {
    let mut io = Io { out, err, color: Streams::default() };
    match args::parse(args) {
        Err(message) => io.fail(&message),
        Ok(Parsed::Version) => {
            let solver = match pudding_smt::installed_version() {
                Ok(v) if v == pudding_smt::TESTED => format!("Z3 {v}"),
                Ok(v) => format!("Z3 {v}, not tested; tested with {}", pudding_smt::TESTED),
                Err(_) => format!("Z3 not found; tested with {}", pudding_smt::TESTED),
            };
            io.print(&format!("pudding {} (Pudding language v0.1)\n{solver}\n", env!("CARGO_PKG_VERSION")), Exit::Pass)
        }
        Ok(Parsed::Help(command)) => io.print(&args::help(command), Exit::Pass),
        Ok(Parsed::Run(call)) => {
            io.color = surroundings.streams(call.options.color);
            match call.command {
                Command::Fmt => format(&call, &mut io),
                Command::Report => read_report(&call, &mut io),
                Command::Check if call.options.syntax_only => syntax_only(&call, &mut io),
                _ => analyze(&call, &mut io),
            }
        }
    }
}

struct Io<'a> {
    out: &'a mut dyn Write,
    err: &'a mut dyn Write,
    color: Streams,
}

impl Io<'_> {
    /// Write a result. A reader that stops early, as in `pudding ... | head`, is not a failure.
    fn print(&mut self, text: &str, exit: Exit) -> Exit {
        match self.out.write_all(text.as_bytes()).and_then(|()| self.out.flush()) {
            Err(e) if e.kind() != ErrorKind::BrokenPipe => {
                exit.and(self.fail(&format!("standard output: {}", reason(&e))))
            }
            _ => exit,
        }
    }

    /// Text for people on standard error. There is nowhere to report a failure to write it.
    fn say(&mut self, text: &str) {
        let _ = self.err.write_all(text.as_bytes());
    }

    fn diagnose(&mut self, set: &SourceSet) {
        let text = set.render();
        self.say(&if self.color.err { color::diagnostics(&text) } else { text });
    }

    fn note(&mut self, line: &str) {
        self.say(&format!("pudding: {line}\n"));
    }

    fn fail(&mut self, message: &str) -> Exit {
        self.note(message);
        Exit::Environment
    }

    /// Deliver a result in the requested form and save it with `--output`.
    fn deliver(&mut self, call: &Invocation, text: &str, json: &Json, exit: Exit) -> Exit {
        let document = json.to_pretty() + "\n";
        let mut exit = exit;
        if let Some(path) = &call.options.output {
            if let Err(e) = std::fs::write(path, &document) {
                exit = exit.and(self.fail(&format!("{path}: {}", reason(&e))));
            }
        }
        match call.options.format {
            Format::Json => self.print(&document, exit),
            Format::Text if self.color.out => self.print(&color::result(text), exit),
            Format::Text => self.print(text, exit),
        }
    }
}

fn envelope(command: Command, members: impl IntoIterator<Item = (&'static str, Json)>, exit: Exit) -> Json {
    let head = [("version", Json::from(VERSION)), ("command", command.name().into())];
    Json::obj(head.into_iter().chain(members).chain([("exit", exit.to_json())]))
}

/// The document for source that was only validated, or that failed validation.
fn source_result(call: &Invocation, set: &SourceSet, checks: &[&str]) -> Json {
    let mode = if call.options.syntax_only { "syntax-only" } else { "full" };
    let members = [
        ("mode", mode.into()),
        ("checks", Json::arr(checks.iter().copied())),
        ("files", Json::arr(set.files.iter().map(|f| f.path.as_str()))),
        ("diagnostics", set.entries().to_json()),
    ];
    envelope(call.command, members, set.exit())
}

const SYNTAX_CHECK: &str = "syntax";
const STATIC_CHECK: &str = "static";

fn syntax_only(call: &Invocation, io: &mut Io) -> Exit {
    let (set, checks) = match validate(&call.operands) {
        Ok(result) => result,
        Err(message) => return unavailable(call, io, "environment", &message),
    };
    let exit = set.exit();
    let mut text = String::new();
    if exit == Exit::Pass {
        let count = set.files.len();
        text = format!("{count} {}: valid\n", if count == 1 { "file" } else { "files" });
    }
    if call.options.format == Format::Text {
        io.diagnose(&set);
    }
    if !checks.contains(&STATIC_CHECK) {
        io.note("checked syntax only; this build does not check names, types or permissions");
    }
    io.deliver(call, &text, &source_result(call, &set, &checks), exit)
}

/// Syntax of every file, then static checks of each file that parses.
fn validate(operands: &[String]) -> Result<(SourceSet, Vec<&'static str>), String> {
    let paths = source::collect(operands)?;
    let mut set = source::parse_each(&paths)?;
    let mut checks = vec![SYNTAX_CHECK];
    if set.has_errors() {
        return Ok((set, checks));
    }
    for path in &paths {
        let Some(result) = engine::static_check(path) else { return Ok((set, checks)) };
        merge(&mut set, result?);
    }
    checks.push(STATIC_CHECK);
    Ok((set, checks))
}

/// Add the diagnostics of `more`, sharing files already present. A file imported by several
/// entries reports each problem once.
fn merge(set: &mut SourceSet, more: SourceSet) {
    let same = |a: &str, b: &str| {
        let real = |p: &str| std::fs::canonicalize(p).unwrap_or_else(|_| PathBuf::from(p));
        a == b || real(a) == real(b)
    };
    let ids: Vec<u32> = more
        .files
        .into_iter()
        .map(|file| {
            let known = set.files.iter().position(|f| same(&f.path, &file.path));
            known.unwrap_or_else(|| {
                set.files.push(file);
                set.files.len() - 1
            }) as u32
        })
        .collect();
    for mut d in more.diagnostics {
        d.span.file.0 = ids[d.span.file.0 as usize];
        for (span, _) in &mut d.related {
            span.file.0 = ids[span.file.0 as usize];
        }
        if !set.diagnostics.contains(&d) {
            set.diagnostics.push(d);
        }
    }
}

/// Exit 3 for a command that could not run, with a JSON document when one was asked for.
fn unavailable(call: &Invocation, io: &mut Io, kind: &str, message: &str) -> Exit {
    let exit = io.fail(message);
    let error = Json::obj([("kind", kind.into()), ("message", message.into())]);
    io.deliver(call, "", &envelope(call.command, [("error", error)], exit), exit)
}

fn analyze(call: &Invocation, io: &mut Io) -> Exit {
    let options = &call.options;
    let resolved = target::resolve(&call.operands, call.command.needs_id(), Path::new("."));
    let found = resolved.and_then(|target| {
        for path in [&options.world, &options.start, &options.diff].into_iter().flatten() {
            source::read(Path::new(path))?;
        }
        let set = source::parse_each(std::slice::from_ref(&target.entry))?;
        Ok((target, set))
    });
    let (target, set) = match found {
        Ok(found) => found,
        Err(message) => return unavailable(call, io, "environment", &message),
    };
    if set.has_errors() {
        return invalid(call, io, &set, &[SYNTAX_CHECK]);
    }

    if let Err(message) = engine::prepare(options) {
        return unavailable(call, io, "environment", &message);
    }
    if call.command.is_solving() {
        // A solver that is missing is reported by whatever needs it first.
        if let Some(remark) = pudding_smt::installed_version().ok().and_then(|v| engine::untested(&v)) {
            io.note(&remark);
        }
    }

    let request = Request { command: call.command, target: &target, options };
    let mut progress = |line: &str| io.note(line);
    let result = match call.command {
        Command::Check => engine::check(&request, &mut progress).map(|r| (render::report(&r), r.to_json(), r.exit)),
        Command::Evidence => {
            engine::evidence(&request, &mut progress).map(|r| (render::report(&r), r.to_json(), r.exit))
        }
        _ => engine::answer(&request, &mut progress)
            .map(|a| (a.text, envelope(call.command, [("result", a.result)], a.exit), a.exit)),
    };
    match result {
        Ok((text, json, exit)) => io.deliver(call, &text, &json, exit),
        Err(Stop::InvalidSource(set)) => invalid(call, io, &set, &[SYNTAX_CHECK, STATIC_CHECK]),
        Err(Stop::Environment(message)) => unavailable(call, io, "environment", &message),
    }
}

fn invalid(call: &Invocation, io: &mut Io, set: &SourceSet, checks: &[&str]) -> Exit {
    assert!(set.has_errors(), "source reported as invalid without an error");
    if call.options.format == Format::Text {
        io.diagnose(set);
    }
    io.deliver(call, "", &source_result(call, set, checks), Exit::InvalidSource)
}

/// Success means only that the saved result was shown.
fn read_report(call: &Invocation, io: &mut Io) -> Exit {
    let path = &call.operands[0];
    let loaded = source::read(Path::new(path)).and_then(|file| {
        let json = Json::parse(&file.text).map_err(|e| format!("{path}:{e}"))?;
        Report::from_json(&json).map_err(|e| format!("{path}: {e}"))
    });
    match loaded {
        Ok(mut report) => {
            report.check_freshness();
            io.deliver(call, &render::saved(&report), &report.to_json(), Exit::Pass)
        }
        Err(message) => io.fail(&message),
    }
}

/// Files are independent: a problem in one does not keep the others from being formatted.
fn format(call: &Invocation, io: &mut Io) -> Exit {
    let paths = match source::collect(&call.operands) {
        Ok(paths) => paths,
        Err(message) => return io.fail(&message),
    };
    let check = call.options.fmt_check;
    let (mut exit, mut changed) = (Exit::Pass, String::new());
    for path in &paths {
        let shown = path.display();
        let outcome = match fmt::format_file(path) {
            Err(message) => io.fail(&message),
            Ok(Formatted::Unchanged) => Exit::Pass,
            Ok(Formatted::Invalid(set)) => {
                io.diagnose(&set);
                Exit::InvalidSource
            }
            Ok(Formatted::Defect(what)) => {
                io.note(&format!("internal error: {shown}: {what}; file left as it was"));
                Exit::Internal
            }
            Ok(Formatted::Changed(text)) => match if check { Ok(()) } else { fmt::replace(path, &text) } {
                Err(message) => io.fail(&message),
                Ok(()) => {
                    changed.push_str(&format!("{shown}\n"));
                    if check {
                        Exit::Fail
                    } else {
                        Exit::Pass
                    }
                }
            },
        };
        exit = exit.and(outcome);
    }
    let count = changed.lines().count();
    io.note(&format!("{count} of {} files {}", paths.len(), if check { "would change" } else { "changed" }));
    io.print(&changed, exit)
}
