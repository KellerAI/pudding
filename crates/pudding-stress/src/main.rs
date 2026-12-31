//! `pudding-stress MODE [flags]`. See README.md.

mod cases;
mod compare;
mod differential;
mod gen;
mod metamorphic;
mod mutation;
mod rng;
mod robust;
mod run;
mod tree;

use compare::{Limits, Severity};
use pudding_util::Json;
use run::Tools;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

/// What all modes share.
pub struct Settings {
    pub jobs: usize,
    pub work: PathBuf,
    /// Checks spent on shrinking one model.
    pub budget: usize,
    pub repo: PathBuf,
    /// Features that every generated model has.
    pub focus: Vec<String>,
}

const USAGE: &str = "usage: pudding-stress MODE [flags]
modes: gen, diff, meta, mutate, fuzz, robust
flags: --seed N --count N --jobs N --timeout SECONDS --scope N --steps N --pd-scope N --pd-steps N
       --bin DIR (with pudding and pudding-ref) --repo DIR --work DIR --out FILE.json --save DIR --each N
       --budget N --work-limit N --on generated|examples|tests --only TRANSFORM --focus FEATURE,... --table FILE.md";

struct Args(Vec<(String, String)>);

impl Args {
    fn text(&self, name: &str) -> Option<&str> {
        self.0.iter().find(|(n, _)| n == name).map(|(_, v)| v.as_str())
    }
    fn number(&self, name: &str) -> Result<Option<usize>, String> {
        self.text(name).map(|v| v.parse().map_err(|_| format!("`--{name}` needs a number, not `{v}`"))).transpose()
    }
}

fn focus(a: &Args) -> Result<Vec<String>, String> {
    let all: Vec<String> = a.text("focus").map_or(vec![], |f| f.split(',').map(String::from).collect());
    match all.iter().find(|f| !gen::is_feature(f)) {
        Some(f) => Err(format!("`{f}` is no feature; see `FEATURES` in src/gen.rs")),
        None => Ok(all),
    }
}

fn settings(a: &Args) -> Result<(Tools, Settings, Limits), String> {
    let repo = a.text("repo").map_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."), PathBuf::from);
    let repo = repo.canonicalize().map_err(|e| format!("{}: {e}", repo.display()))?;
    let bin = a.text("bin").map_or_else(|| repo.join("target/debug"), PathBuf::from);
    let bin = bin.canonicalize().map_err(|e| format!("{}: {e}", bin.display()))?;
    let timeout = Duration::from_secs(a.number("timeout")?.unwrap_or(30) as u64);
    let tools = Tools { pd: bin.join("pudding"), oracle: bin.join("pudding-ref"), timeout };
    for p in [&tools.pd, &tools.oracle] {
        if !p.is_file() {
            return Err(format!("{}: not found; run `cargo build` first", p.display()));
        }
    }
    let work = a
        .text("work")
        .map_or_else(|| std::env::temp_dir().join(format!("pudding-stress-{}", std::process::id())), PathBuf::from);
    fs::create_dir_all(&work).map_err(|e| format!("{}: {e}", work.display()))?;
    let work = work.canonicalize().map_err(|e| format!("{}: {e}", work.display()))?;
    let cores = std::thread::available_parallelism().map_or(4, |n| n.get());
    let s = Settings {
        jobs: a.number("jobs")?.unwrap_or(cores),
        work,
        budget: a.number("budget")?.unwrap_or(250),
        repo,
        focus: focus(a)?,
    };
    let d = Limits::default();
    let l = Limits {
        scope: a.number("scope")?.unwrap_or(d.scope),
        steps: a.number("steps")?.unwrap_or(d.steps),
        pd_scope: a.number("pd-scope")?,
        pd_steps: a.number("pd-steps")?,
        work: a.number("work-limit")?.unwrap_or(d.work),
        flags: vec![],
        root: None,
    };
    Ok((tools, s, l))
}

fn report(a: &Args, j: &Json) -> Result<(), String> {
    let text = j.to_pretty() + "\n";
    print!("{text}");
    match a.text("out") {
        Some(f) => fs::write(f, text).map_err(|e| format!("{f}: {e}")),
        None => Ok(()),
    }
}

/// Valid generated models as cases.
fn generated(t: &Tools, s: &Settings, seed: u64, count: usize) -> Vec<cases::Case> {
    let seeds: Vec<u64> = (seed..seed + count as u64).collect();
    let made = run::parallel(&seeds, s.jobs, &s.work, |seed, dir| {
        let source = gen::model(*seed, &s.focus);
        fs::write(dir.join("m.pudding"), &source).expect("the work directory is writable");
        let valid = t.pd(&["check", "--syntax-only", "m.pudding"], dir).code == Some(0);
        valid.then(|| cases::Case {
            name: format!("seed {seed}"),
            dir: None,
            entry: "case.pudding".into(),
            source,
            root: None,
            flags: vec![],
        })
    });
    made.into_iter().flatten().collect()
}

fn run() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let mode = args.next().ok_or(USAGE)?;
    let mut flags = vec![];
    while let Some(f) = args.next() {
        let name = f.strip_prefix("--").ok_or_else(|| format!("unexpected `{f}`\n{USAGE}"))?;
        flags.push((name.to_string(), args.next().ok_or_else(|| format!("`{f}` needs a value"))?));
    }
    let a = Args(flags);
    let seed = a.number("seed")?.unwrap_or(1) as u64;
    let count = a.number("count")?.unwrap_or(100);
    if mode == "gen" {
        let focus = focus(&a)?;
        for s in seed..seed + count as u64 {
            match a.text("save") {
                Some(d) => fs::write(Path::new(d).join(format!("{s}.pudding")), gen::model(s, &focus))
                    .map_err(|e| format!("{d}: {e}"))?,
                None => println!("# seed {s}\n{}", gen::model(s, &focus)),
            }
        }
        return Ok(());
    }
    let (t, s, l) = settings(&a)?;
    let started = Instant::now();
    match mode.as_str() {
        "diff" => {
            let found = differential::campaign(&t, &s, seed, count, &l);
            report(&a, &differential::summary(&found, started.elapsed().as_secs_f64()))?;
            if let Some(dir) = a.text("save") {
                let n = differential::save_findings(
                    &t,
                    &s,
                    &found,
                    &l,
                    Path::new(dir),
                    a.number("each")?.unwrap_or(3),
                    Severity::Medium,
                );
                eprintln!("{n} findings saved in {dir}");
            }
        }
        "meta" => {
            let below: &[&str] = match a.text("on") {
                None | Some("generated") => &[],
                Some("examples") => &["examples/expect"],
                Some("tests") => &["tests/decisions", "tests/conformance", "tests/oracles"],
                Some(o) => return Err(format!("`--on {o}` is not generated, examples or tests")),
            };
            let all = if below.is_empty() { generated(&t, &s, seed, count) } else { cases::corpus(&s.repo, below) };
            let tally = metamorphic::campaign(&t, &s, &all, seed, a.text("only"));
            report(&a, &metamorphic::summary(&tally, all.len(), started.elapsed().as_secs_f64()))?;
            if let Some(dir) = a.text("save") {
                let n = metamorphic::save(&t, &s, &all, &tally, seed, Path::new(dir), a.number("each")?.unwrap_or(3));
                eprintln!("{n} findings saved in {dir}");
            }
        }
        "mutate" => {
            let all = cases::corpus(&s.repo, &["examples/expect"]);
            let found = mutation::campaign(&t, &s, &all, &l);
            let sum = differential::summary_of(
                found.iter().enumerate().map(|(i, o)| (i as u64, &o.result)),
                started.elapsed().as_secs_f64(),
            );
            report(&a, &sum)?;
            if let Some(f) = a.text("table") {
                let header = a.text("header").unwrap_or("Written by `pudding-stress mutate`.");
                fs::write(f, mutation::table(&all, &found, header)).map_err(|e| format!("{f}: {e}"))?;
            }
            if let Some(dir) = a.text("save") {
                let outcomes: Vec<differential::Outcome> = found
                    .into_iter()
                    .enumerate()
                    .filter(|(_, o)| all[o.mutant.case].single() && all[o.mutant.case].root.is_none())
                    .map(|(i, o)| differential::Outcome {
                        seed: i as u64,
                        source: o.mutant.source,
                        result: o.result,
                        origin: format!("{}: {}: {}", all[o.mutant.case].name, o.mutant.kind, o.mutant.what),
                    })
                    .collect();
                let n = differential::save_findings(
                    &t,
                    &s,
                    &outcomes,
                    &l,
                    Path::new(dir),
                    a.number("each")?.unwrap_or(3),
                    Severity::Medium,
                );
                eprintln!("{n} findings saved in {dir}");
            }
        }
        "fuzz" => {
            let f = robust::fuzz(&t, &s, seed, count);
            let j = Json::obj([
                ("runs", Json::from(f.runs as i64)),
                ("seconds", Json::from(started.elapsed().as_secs() as i64)),
                ("exits", Json::obj(f.codes.iter().map(|(c, n)| (c.clone(), Json::from(*n as i64))))),
                ("bad", Json::arr(f.bad.iter().map(|(r, _)| r.to_json()))),
            ]);
            report(&a, &j)?;
            if let Some(dir) = a.text("save") {
                for (r, bytes) in &f.bad {
                    let name: String =
                        r.name.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '-' }).collect();
                    let place = Path::new(dir).join(format!("fuzz-{name}"));
                    fs::create_dir_all(&place)
                        .and_then(|()| fs::write(place.join("model.pudding"), bytes))
                        .map_err(|e| format!("{dir}: {e}"))?;
                    fs::write(place.join("finding.json"), r.to_json().to_pretty() + "\n")
                        .map_err(|e| format!("{dir}: {e}"))?;
                }
            }
        }
        "robust" => {
            let rows = robust::extremes(&t, &s);
            report(&a, &Json::arr(rows.iter().map(robust::Row::to_json)))?;
        }
        _ => return Err(format!("unknown mode `{mode}`\n{USAGE}")),
    }
    if a.text("work").is_none() {
        let _ = fs::remove_dir_all(&s.work);
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(2)
        }
    }
}
