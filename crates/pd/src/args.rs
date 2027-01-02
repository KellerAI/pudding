//! Command-line grammar. One table lists every flag with the commands that accept it; parsing,
//! validation and help text all come from it.

use crate::color::{Choice, CHOICES};
use crate::report::ALL_WARNINGS;
use pudding_sema::codes;
use std::fmt::Write;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Command {
    Check,
    Scope,
    WitnessSnapshot,
    WitnessReach,
    Explain,
    Receipts,
    WhyNot,
    Ways,
    Evidence,
    Report,
    Fmt,
}

use Command::*;

struct CommandSpec {
    command: Command,
    name: &'static str,
    operands: &'static str,
    summary: &'static str,
}

const COMMANDS: &[CommandSpec] = &[
    CommandSpec {
        command: Check,
        name: "check",
        operands: "[ENTRY] [TARGET]",
        summary: "Check linking, consistency, feasibility, goals and evidence.",
    },
    CommandSpec {
        command: Scope,
        name: "scope",
        operands: "[ENTRY]",
        summary: "Show ownership, participants, role choices, policies and expanded selectors.",
    },
    CommandSpec {
        command: WitnessSnapshot,
        name: "witness snapshot",
        operands: "[ENTRY] ID",
        summary: "Show a consistent world that satisfies a snapshot predicate.",
    },
    CommandSpec {
        command: WitnessReach,
        name: "witness reach",
        operands: "[ENTRY] ID",
        summary: "Show an allowed start and history that reach a predicate.",
    },
    CommandSpec {
        command: Explain,
        name: "explain",
        operands: "[ENTRY] ID",
        summary: "Show what a claim rests on, down to support or missing evidence.",
    },
    CommandSpec {
        command: Receipts,
        name: "receipts",
        operands: "[ENTRY] [ID]",
        summary: "Show evidence receipts and whether they are current.",
    },
    CommandSpec {
        command: WhyNot,
        name: "why-not",
        operands: "[ENTRY] ID",
        summary: "Show the counterexample or unresolved obligation behind a claim.",
    },
    CommandSpec {
        command: Ways,
        name: "ways",
        operands: "[ENTRY] ID",
        summary: "List the supports of a claim or the routes to an operation.",
    },
    CommandSpec {
        command: Evidence,
        name: "evidence",
        operands: "[ENTRY] [ID]",
        summary: "Run the authorized evidence checks alone, without verifying the design.",
    },
    CommandSpec {
        command: Report,
        name: "report",
        operands: "FILE",
        summary: "Show a saved report and whether its files changed. Nothing is run again.",
    },
    CommandSpec { command: Fmt, name: "fmt", operands: "PATH...", summary: "Rewrite sources in canonical form." },
];

impl Command {
    fn spec(self) -> &'static CommandSpec {
        COMMANDS.iter().find(|s| s.command == self).expect("every command has a row")
    }
    /// As typed, for example `witness reach`.
    pub fn name(self) -> &'static str {
        self.spec().name
    }
    /// Whether it analyzes a model with the solver.
    pub fn is_solving(self) -> bool {
        SOLVING.contains(&self)
    }
    /// Whether an ID must be given.
    pub fn needs_id(self) -> bool {
        matches!(self, WitnessSnapshot | WitnessReach | Explain | WhyNot | Ways)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Format {
    #[default]
    Text,
    Json,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Depth {
    Levels(u32),
    All,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Review {
    Scoped,
    Graph,
    Source,
}

/// Every flag, with its default when absent. Paths are relative to the working directory.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Options {
    pub format: Format,
    /// Design to analyze instead of the whole entry file.
    pub model: Option<String>,
    pub output: Option<String>,
    pub syntax_only: bool,
    pub no_assumptions: bool,
    pub require_evidence: bool,
    pub offline: bool,
    pub trust_evidence: bool,
    pub reuse_receipts: bool,
    /// Codes of warnings, or `all`.
    pub fail_on_warning: Vec<String>,
    pub open_inventories: bool,
    pub without: Vec<String>,
    pub world: Option<String>,
    pub start: Option<String>,
    pub depth: Option<Depth>,
    pub review: Option<Review>,
    pub scope: Option<u32>,
    pub steps: Option<u32>,
    pub timeout_ms: Option<u64>,
    pub seed: Option<u32>,
    pub z3: Option<String>,
    pub dump_smt: Option<String>,
    pub jobs: Option<u32>,
    pub candidates: Vec<String>,
    pub supports: bool,
    pub routes: bool,
    pub all: bool,
    pub diff: Option<String>,
    pub fmt_check: bool,
    pub color: Option<Choice>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Invocation {
    pub command: Command,
    pub options: Options,
    pub operands: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Parsed {
    Run(Invocation),
    Help(Option<Command>),
    Version,
}

enum Action {
    Switch(fn(&mut Options)),
    /// Metavariable and setter. The setter's error completes "`--flag` ...".
    Value(&'static str, fn(&mut Options, &str) -> Result<(), String>),
    /// Like `Value`, and may be repeated.
    Many(&'static str, fn(&mut Options, &str) -> Result<(), String>),
}

struct Flag {
    name: &'static str,
    commands: &'static [Command],
    action: Action,
    help: &'static str,
}

/// Commands that analyze a model with the solver.
const SOLVING: &[Command] = &[Check, WitnessSnapshot, WitnessReach, Explain, WhyNot, Ways];
/// The solving commands, and those that deal in receipts, which are bound to the review depth.
const REVIEWING: &[Command] = &[Check, WitnessSnapshot, WitnessReach, Explain, WhyNot, Ways, Evidence, Receipts];
const REPORTING: &[Command] =
    &[Check, Scope, WitnessSnapshot, WitnessReach, Explain, Receipts, WhyNot, Ways, Evidence, Report];

/// Commands that print text for people.
const EVERY: &[Command] =
    &[Check, Scope, WitnessSnapshot, WitnessReach, Explain, Receipts, WhyNot, Ways, Evidence, Report, Fmt];

/// Commands that load a design.
const DESIGNING: &[Command] = &[Check, Scope, WitnessSnapshot, WitnessReach, Explain, Receipts, WhyNot, Ways, Evidence];

const FLAGS: &[Flag] = &[
    Flag {
        name: "--model",
        commands: DESIGNING,
        action: Action::Value("NAME", |o, v| set(&mut o.model, v)),
        help: "Analyze the design of this model instead of the whole entry file.",
    },
    Flag {
        name: "--json",
        commands: REPORTING,
        action: Action::Switch(|o| o.format = Format::Json),
        help: "Same as --format json.",
    },
    Flag {
        name: "--format",
        commands: REPORTING,
        action: Action::Value("json|text", |o, v| {
            o.format = choice(v, &[("json", Format::Json), ("text", Format::Text)])?;
            Ok(())
        }),
        help: "Form of the result on standard output (default: text).",
    },
    Flag {
        name: "--output",
        commands: REPORTING,
        action: Action::Value("FILE", |o, v| set(&mut o.output, v)),
        help: "Also save the result as JSON to FILE.",
    },
    Flag {
        name: "--syntax-only",
        commands: &[Check],
        action: Action::Switch(|o| o.syntax_only = true),
        help: "Validate source without solver or evidence. Accepts several files and directories.",
    },
    Flag {
        name: "--no-assumptions",
        commands: &[Check, Explain, WhyNot, Ways],
        action: Action::Switch(|o| o.no_assumptions = true),
        help: "Reject claims that rely on `:: assumption`.",
    },
    Flag {
        name: "--require-evidence",
        commands: &[Check, Evidence],
        action: Action::Switch(|o| o.require_evidence = true),
        help: "Reject claims in scope without evidence.",
    },
    Flag {
        name: "--offline",
        commands: &[Check, Explain, WhyNot, Ways, Evidence],
        action: Action::Switch(|o| o.offline = true),
        help: "Run no evidence. The result is a preview, not an acceptance.",
    },
    Flag {
        name: "--trust-evidence",
        commands: &[Check, Explain, Evidence],
        action: Action::Switch(|o| o.trust_evidence = true),
        help: "Allow evidence commands to run.",
    },
    Flag {
        name: "--reuse-receipts",
        commands: &[Check],
        action: Action::Switch(|o| o.reuse_receipts = true),
        help: "Use a current receipt of your own in place of a run if its checker declared its inputs complete.",
    },
    Flag {
        name: "--fail-on-warning",
        commands: &[Check],
        action: Action::Many("all|CODE|NAME", |o, v| {
            let one = warning(v)?;
            if !o.fail_on_warning.contains(&one) {
                o.fail_on_warning.push(one);
            }
            Ok(())
        }),
        help: "Reject a design with this warning, such as W3001 or partial-grant. May be repeated.",
    },
    Flag {
        name: "--open-inventories",
        commands: SOLVING,
        action: Action::Switch(|o| o.open_inventories = true),
        help: "Withdraw action seals, descendant seals and direct inventories.",
    },
    Flag {
        name: "--without",
        commands: SOLVING,
        action: Action::Many("ID", |o, v| {
            o.without.push(v.into());
            Ok(())
        }),
        help: "Remove a support and recompute. May be repeated.",
    },
    Flag {
        name: "--world",
        commands: &[Check, WitnessSnapshot, Explain, WhyNot],
        action: Action::Value("FILE", |o, v| set(&mut o.world, v)),
        help: "Audit the snapshot in a JSON observation file.",
    },
    Flag {
        name: "--start",
        commands: &[Check, WitnessReach, Explain, WhyNot],
        action: Action::Value("FILE", |o, v| set(&mut o.start, v)),
        help: "Check the start in a JSON observation file and what can follow.",
    },
    Flag {
        name: "--depth",
        commands: REVIEWING,
        action: Action::Value("N|all", |o, v| {
            o.depth = Some(if v == "all" { Depth::All } else { Depth::Levels(number(v, 0)?) });
            Ok(())
        }),
        help: "How deep the review follows the dependencies of a claim. Does not limit histories; see --steps.",
    },
    Flag {
        name: "--steps",
        commands: SOLVING,
        action: Action::Value("N", |o, v| {
            o.steps = Some(number(v, 0)?);
            Ok(())
        }),
        help: "Outer steps in the histories searched.",
    },
    Flag {
        name: "--scope",
        commands: SOLVING,
        action: Action::Value("N", |o, v| {
            o.scope = Some(number(v, 1)?);
            Ok(())
        }),
        help: "Objects per concrete type in bounded searches.",
    },
    Flag {
        name: "--timeout",
        commands: &[Check, WitnessSnapshot, WitnessReach, Explain, WhyNot, Ways, Evidence],
        action: Action::Value("MS", |o, v| {
            o.timeout_ms = Some(number(v, 1)?);
            Ok(())
        }),
        help: "Limit for each solver query or evidence command, in milliseconds.",
    },
    Flag {
        name: "--seed",
        commands: SOLVING,
        action: Action::Value("N", |o, v| {
            o.seed = Some(number(v, 0)?);
            Ok(())
        }),
        help: "Solver random seed.",
    },
    Flag {
        name: "--jobs",
        commands: SOLVING,
        action: Action::Value("N", |o, v| {
            o.jobs = Some(number(v, 1)?);
            Ok(())
        }),
        help: "Threads, each with its own solver process. Results do not depend on it.",
    },
    Flag {
        name: "--z3",
        commands: SOLVING,
        action: Action::Value("PROGRAM", |o, v| {
            o.z3 = Some(v.into());
            Ok(())
        }),
        help: "The Z3 to run; otherwise PUDDING_Z3, or else z3 from PATH.",
    },
    Flag {
        name: "--dump-smt",
        commands: SOLVING,
        action: Action::Value("DIR", |o, v| {
            o.dump_smt = Some(v.into());
            Ok(())
        }),
        help: "Write the queries of each solver session to a file in DIR.",
    },
    Flag {
        name: "--review",
        commands: &[Check, Explain, Evidence, Receipts],
        action: Action::Value("scoped|graph|source", |o, v| {
            let all = [("scoped", Review::Scoped), ("graph", Review::Graph), ("source", Review::Source)];
            o.review = Some(choice(v, &all)?);
            Ok(())
        }),
        help: "Which changes call for a new review. Recorded in receipts and passed to checkers.",
    },
    Flag {
        name: "--candidates",
        commands: &[WhyNot],
        action: Action::Many("ID,...", |o, v| {
            for id in v.split(',').map(str::trim) {
                if id.is_empty() {
                    return Err("has an empty entry in its list".into());
                }
                o.candidates.push(id.into());
            }
            Ok(())
        }),
        help: "Changes to try as repairs.",
    },
    Flag {
        name: "--supports",
        commands: &[Ways],
        action: Action::Switch(|o| o.supports = true),
        help: "List proof dependencies (the default).",
    },
    Flag {
        name: "--routes",
        commands: &[Ways],
        action: Action::Switch(|o| o.routes = true),
        help: "List direct and indirect paths to an operation.",
    },
    Flag {
        name: "--all",
        commands: &[Ways],
        action: Action::Switch(|o| o.all = true),
        help: "List every one instead of the first.",
    },
    Flag {
        name: "--diff",
        commands: &[Scope],
        action: Action::Value("FILE", |o, v| set(&mut o.diff, v)),
        help: "Compare with a saved `pudding scope --json` result.",
    },
    Flag {
        name: "--check",
        commands: &[Fmt],
        action: Action::Switch(|o| o.fmt_check = true),
        help: "List files that would change, edit nothing, and exit 1 if there are any.",
    },
    Flag {
        name: "--color",
        commands: EVERY,
        action: Action::Value("auto|always|never", |o, v| {
            o.color = Some(choice(v, CHOICES)?);
            Ok(())
        }),
        help: "Color text output. The default, auto, is on a terminal unless NO_COLOR is set (also: PUDDING_COLOR).",
    },
];

/// The code of a warning that is given by its code or its name.
fn warning(selector: &str) -> Result<String, String> {
    if selector == ALL_WARNINGS {
        return Ok(selector.into());
    }
    let found = codes::warnings().find(|(code, name)| *code == selector || *name == selector);
    found.map(|(code, _)| code.to_string()).ok_or_else(|| {
        let all: Vec<String> = codes::warnings().map(|(code, name)| format!("{code} {name}")).collect();
        format!("needs `all`, a code or a name, not `{selector}`; the warnings are {}", all.join(", "))
    })
}

fn set(slot: &mut Option<String>, value: &str) -> Result<(), String> {
    *slot = Some(value.into());
    Ok(())
}

fn choice<T: Copy>(value: &str, all: &[(&str, T)]) -> Result<T, String> {
    all.iter().find(|(n, _)| *n == value).map(|(_, v)| *v).ok_or_else(|| {
        let names: Vec<&str> = all.iter().map(|(n, _)| *n).collect();
        format!("must be one of {}, not `{value}`", names.join(", "))
    })
}

fn number<T: std::str::FromStr + PartialOrd + std::fmt::Display>(value: &str, min: T) -> Result<T, String> {
    // `FromStr` would take a leading `+`.
    let digits = value.bytes().all(|b| b.is_ascii_digit());
    match value.parse::<T>() {
        Ok(n) if digits && n >= min => Ok(n),
        _ => Err(format!("needs a whole number of at least {min} in range, not `{value}`")),
    }
}

/// Marks an explicit `--format text` among the flags seen.
const TEXT: &str = "--format text";

/// Parse the arguments after the program name. The error is a one-line message.
pub fn parse(args: &[String]) -> Result<Parsed, String> {
    let mut rest = args.iter().map(String::as_str);
    let first = rest.next().ok_or("no command given; see `pudding --help`")?;
    let command = match first {
        "--help" | "-h" => return Ok(Parsed::Help(None)),
        "--version" | "-V" => return Ok(Parsed::Version),
        "witness" => match rest.next() {
            Some("snapshot") => WitnessSnapshot,
            Some("reach") => WitnessReach,
            Some("--help" | "-h") => return Ok(Parsed::Help(Some(WitnessSnapshot))),
            _ => return Err("`witness` needs `snapshot` or `reach`".into()),
        },
        flag if flag.starts_with('-') => return Err(format!("expected a command before `{flag}`")),
        name => match COMMANDS.iter().find(|s| s.name == name) {
            Some(spec) => spec.command,
            None => return Err(format!("unknown command `{name}`; see `pudding --help`")),
        },
    };

    let mut options = Options::default();
    let mut operands = Vec::new();
    let mut seen: Vec<&str> = Vec::new();
    while let Some(arg) = rest.next() {
        if arg == "--" {
            operands.extend(rest.by_ref().map(String::from));
            break;
        }
        if !arg.starts_with('-') || arg == "-" {
            operands.push(arg.to_string());
            continue;
        }
        let (name, inline) = match arg.split_once('=') {
            Some((n, v)) => (n, Some(v)),
            None => (arg, None),
        };
        match name {
            "--help" | "-h" => return Ok(Parsed::Help(Some(command))),
            "--version" | "-V" => return Ok(Parsed::Version),
            _ => {}
        }
        let flag = FLAGS.iter().find(|f| f.name == name).ok_or_else(|| unknown_flag(name))?;
        if !flag.commands.contains(&command) {
            return Err(format!("`{name}` does not apply to `pudding {}`", command.name()));
        }
        if seen.contains(&flag.name) && matches!(flag.action, Action::Value(..)) {
            return Err(format!("`{name}` given twice"));
        }
        seen.push(flag.name);
        match &flag.action {
            Action::Switch(apply) => {
                if inline.is_some() {
                    return Err(format!("`{name}` takes no value"));
                }
                apply(&mut options);
            }
            Action::Value(meta, apply) | Action::Many(meta, apply) => {
                let value = match inline {
                    Some(v) => v,
                    // A following flag means the value was forgotten; `--flag=-x` still works.
                    None => rest.next().filter(|v| !v.starts_with("--")).unwrap_or(""),
                };
                if value.is_empty() {
                    return Err(format!("`{name}` needs a value: {name} {meta}"));
                }
                apply(&mut options, value).map_err(|e| format!("`{name}` {e}"))?;
                if flag.name == "--format" && options.format == Format::Text {
                    seen.push(TEXT);
                }
            }
        }
    }
    if seen.contains(&"--json") && seen.contains(&TEXT) {
        return Err("`--json` contradicts `--format text`".into());
    }
    conflicts(&seen)?;
    count_operands(command, &options, operands.len())?;
    Ok(Parsed::Run(Invocation { command, options, operands }))
}

fn unknown_flag(name: &str) -> String {
    match name {
        "--allow-assumptions" => "`--allow-assumptions` does not exist: assumptions are listed and do not \
                                  fail `pudding check`; use `--no-assumptions` to reject them"
            .into(),
        _ => format!("unknown flag `{name}`"),
    }
}

/// Pairs that cannot be combined, with the reason.
const CONFLICTS: &[(&str, &str, &str)] = &[
    ("--require-evidence", "--offline", "one demands evidence and the other runs none"),
    ("--trust-evidence", "--offline", "one allows evidence commands and the other runs none"),
    ("--reuse-receipts", "--offline", "one uses the results of evidence and the other uses none"),
    ("--world", "--start", "a snapshot audit has no history"),
    ("--supports", "--routes", "ask for one at a time"),
    ("--syntax-only", "--no-assumptions", SYNTAX),
    ("--syntax-only", "--require-evidence", SYNTAX),
    ("--syntax-only", "--trust-evidence", SYNTAX),
    ("--syntax-only", "--open-inventories", SYNTAX),
    ("--syntax-only", "--without", SYNTAX),
    ("--syntax-only", "--reuse-receipts", SYNTAX),
    ("--syntax-only", "--fail-on-warning", "source validation accepts no design"),
    ("--syntax-only", "--model", "source validation takes whole files"),
    ("--syntax-only", "--world", SYNTAX),
    ("--syntax-only", "--start", SYNTAX),
];
const SYNTAX: &str = "source validation proves nothing and runs no evidence";

fn conflicts(seen: &[&str]) -> Result<(), String> {
    match CONFLICTS.iter().find(|(a, b, _)| seen.contains(a) && seen.contains(b)) {
        Some((a, b, why)) => Err(format!("`{a}` cannot be combined with `{b}`: {why}")),
        None => Ok(()),
    }
}

fn count_operands(command: Command, options: &Options, count: usize) -> Result<(), String> {
    let (min, max) = match command {
        Fmt => (1, usize::MAX),
        Check if options.syntax_only => (1, usize::MAX),
        Report => (1, 1),
        c if c.needs_id() => (1, 2),
        _ => (0, 2),
    };
    if count < min || count > max {
        return Err(format!("usage: {}", usage(command)));
    }
    Ok(())
}

fn usage(command: Command) -> String {
    let spec = command.spec();
    format!("pudding {} [FLAGS] {}", spec.name, spec.operands)
}

/// Help for one command, or the overview.
pub fn help(command: Option<Command>) -> String {
    let mut out = String::new();
    let mut rows: Vec<(String, &str)> = Vec::new();
    match command {
        None => {
            out.push_str("pudding: check specifications written in Pudding\n\n");
            out.push_str("Usage: pudding COMMAND [FLAGS] [OPERANDS]\n\nCommands:\n");
            rows.extend(COMMANDS.iter().map(|s| (s.name.to_string(), s.summary)));
        }
        Some(c) => {
            let _ = write!(out, "{}\n\nUsage: {}\n", c.spec().summary, usage(c));
            if c == WitnessSnapshot {
                let _ = writeln!(out, "       {}", usage(WitnessReach));
            }
            out.push_str("\nFlags:\n");
            for f in FLAGS.iter().filter(|f| f.commands.contains(&c)) {
                let name = match f.action {
                    Action::Switch(_) => f.name.to_string(),
                    Action::Value(meta, _) | Action::Many(meta, _) => format!("{} {meta}", f.name),
                };
                rows.push((name, f.help));
            }
        }
    }
    if command.is_some() {
        rows.push(("--help".into(), "Show this text."));
    }
    let width = rows.iter().map(|(n, _)| n.len()).max().unwrap_or(0);
    for (name, text) in rows {
        let _ = writeln!(out, "  {name:width$}  {text}");
    }
    match command {
        None => out.push_str(
            "\n`pudding COMMAND --help` lists the flags of a command. `pudding --version` shows the version.\n\n\
             ENTRY is a .pudding file or a directory that holds main.pudding (default: the working directory).\n\
             The design is all of it, or the model that --model names.\n\
             ID and TARGET name a declaration in the design, such as Queue.consistent, or its unambiguous end.\n\n\
             Exit codes: 0 pass, 1 failed check or absent witness, 2 invalid source,\n\
             3 usage or environment failure, 4 internal error.\n\
             0 can rest on a bounded search in one place: that actions can finish. The report then\n\
             says `bounded` below ACCEPTED, with the bound (JSON: checks.feasibility_bound).\n",
        ),
        Some(Report | Fmt) => {}
        Some(Check) => out.push_str(
            "\nENTRY is a .pudding file or a directory that holds main.pudding (default: the working directory).\n\
             The design is all of it, or the model that --model names. TARGET is a model, entity, action or\n\
             claim in the design: only its obligations are judged, with everything else as it is.\n",
        ),
        Some(_) => out.push_str(
            "\nENTRY is a .pudding file or a directory that holds main.pudding (default: the working directory).\n\
             The design is all of it, or the model that --model names.\n",
        ),
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn split(line: &str) -> Vec<String> {
        line.split_whitespace().map(String::from).collect()
    }
    fn ok(line: &str) -> Invocation {
        match parse(&split(line)) {
            Ok(Parsed::Run(i)) => i,
            other => panic!("{line}: {other:?}"),
        }
    }
    fn err(line: &str) -> String {
        match parse(&split(line)) {
            Err(e) => e,
            other => panic!("{line}: {other:?}"),
        }
    }

    #[test]
    fn commands() {
        for spec in COMMANDS {
            let i = ok(&format!("{} x", spec.name));
            assert_eq!((i.command, i.operands), (spec.command, vec!["x".to_string()]));
        }
        assert!(err("").contains("no command"));
        assert!(err("frob").contains("unknown command"));
        assert!(err("--json check").contains("before"));
        assert!(err("witness x").contains("snapshot"));
    }

    #[test]
    fn values() {
        let i = ok("check a.pudding Q --depth all --scope 4 --steps=0 --timeout 500 --seed 7 --without A --without=B#x[1] --review graph --output r.json --json");
        assert_eq!(i.operands, ["a.pudding", "Q"]);
        let expected = Options {
            format: Format::Json,
            output: Some("r.json".into()),
            depth: Some(Depth::All),
            scope: Some(4),
            steps: Some(0),
            timeout_ms: Some(500),
            seed: Some(7),
            without: vec!["A".into(), "B#x[1]".into()],
            review: Some(Review::Graph),
            ..Options::default()
        };
        assert_eq!(i.options, expected);
        assert_eq!(ok("check --depth 0").options.depth, Some(Depth::Levels(0)));
        assert_eq!(ok("why-not R --candidates A,B --candidates C").options.candidates, ["A", "B", "C"]);
        assert_eq!(ok("fmt --check -- --odd").operands, ["--odd"]);
    }

    #[test]
    fn bad_values() {
        for line in [
            "check --depth -1",
            "check --depth some",
            "check --scope 0",
            "check --scope +3",
            "check --timeout 0",
            "check --seed 99999999999",
            "check --review deep",
            "check --format xml",
            "check --output",
            "check --output --json",
            "check --output=",
            "check --json=yes",
            "check --seed 1 --seed 2",
            "check --what",
            "why-not R --candidates A,,B",
            "check --json --format text",
            "check --format text --json",
            "check --format=text --json",
        ] {
            err(line);
        }
        assert!(err("check --allow-assumptions").contains("--no-assumptions"));
    }

    #[test]
    fn applicability_and_conflicts() {
        assert!(err("fmt x --json").contains("does not apply"));
        assert!(err("check --candidates A").contains("does not apply"));
        assert!(err("witness reach P --world w.json").contains("does not apply"));
        for (a, b, _) in CONFLICTS {
            let command = if *a == "--supports" { "ways R" } else { "check x" };
            let value = |f: &str| match FLAGS.iter().find(|x| x.name == f).unwrap().action {
                Action::Switch(_) => f.to_string(),
                _ if f == "--fail-on-warning" => format!("{f} all"),
                _ => format!("{f} v"),
            };
            for (x, y) in [(a, b), (b, a)] {
                assert!(err(&format!("{command} {} {}", value(x), value(y))).contains("cannot be combined"));
            }
        }
    }

    #[test]
    fn warnings_are_selected_by_code_or_name() {
        let of = |line: &str| ok(line).options.fail_on_warning;
        for (code, name) in codes::warnings() {
            assert_eq!(of(&format!("check --fail-on-warning {code}")), [code]);
            assert_eq!(of(&format!("check --fail-on-warning={name}")), [code]);
        }
        assert_eq!(
            of("check --fail-on-warning partial-grant --fail-on-warning W1001 --fail-on-warning W3001"),
            ["W3001", "W1001"]
        );
        assert_eq!(of("check --fail-on-warning all"), ["all"]);
        for bad in ["W0000", "E1001", "partial", "All"] {
            assert!(err(&format!("check --fail-on-warning {bad}")).contains("partial-grant"), "{bad}");
        }
    }

    #[test]
    fn operand_counts() {
        ok("check");
        ok("scope");
        ok("check --syntax-only a b c");
        for line in
            ["check a b c", "check --syntax-only", "fmt", "report", "report a b", "explain", "ways", "witness reach"]
        {
            assert!(err(line).contains("usage"), "{line}");
        }
    }

    #[test]
    fn help_lists_exactly_the_flags_that_apply() {
        for spec in COMMANDS {
            let text = help(Some(spec.command));
            for f in FLAGS {
                let listed = text.lines().any(|l| l.split_whitespace().next() == Some(f.name));
                assert_eq!(listed, f.commands.contains(&spec.command), "{} {}", spec.name, f.name);
            }
            assert_eq!(parse(&split(&format!("{} --help", spec.name))), Ok(Parsed::Help(Some(spec.command))));
        }
        assert_eq!(parse(&split("--version")), Ok(Parsed::Version));
        assert!(COMMANDS.iter().all(|s| help(None).contains(s.summary)));
    }
}
