//! `pudding-ref FILE [--root R] [--scope N] [--steps K] [--world F] [--json]`

use pudding_ref::{audit, check, Config};
use pudding_util::Json;
use std::process::ExitCode;

const USAGE: &str = "usage: pudding-ref FILE [--root R] [--scope N | --scope T=N] [--start-scope N] [--steps K]
    [--children K] [--depth D] [--work N] [--world F | --start F] [--reach R] [--without ID]
    [--open-inventories] [--no-assumptions] [--no-feasibility] [--json]";

fn json(path: &str) -> Result<Json, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    Json::parse(&text).map_err(|e| format!("{path}: {e:?}"))
}

fn run() -> Result<(), String> {
    let mut c = Config::default();
    let (mut file, mut root, mut world, mut as_json) = (None, None, None, false);
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut value = || args.next().ok_or(format!("`{a}` needs a value\n{USAGE}"));
        let number = |v: String| v.parse::<usize>().map_err(|_| format!("`{v}` is not a number"));
        match a.as_str() {
            "--root" => root = Some(value()?),
            "--scope" => {
                let v = value()?;
                match v.split_once('=') {
                    Some((t, n)) => c.scopes.push((t.to_string(), number(n.to_string())?)),
                    None => c.scope = number(v)?,
                }
            }
            "--start-scope" => c.start_scope = Some(number(value()?)?),
            "--steps" => c.steps = number(value()?)?,
            "--children" => c.children = number(value()?)?,
            "--depth" => c.depth = number(value()?)?,
            "--work" => c.work = number(value()?)? as u64,
            "--world" => world = Some(json(&value()?)?),
            "--start" => c.start = Some(json(&value()?)?),
            "--reach" => c.reach.push(value()?),
            "--without" => c.without.push(value()?),
            "--open-inventories" => c.open_inventories = true,
            "--no-assumptions" => c.no_assumptions = true,
            "--no-feasibility" => c.feasibility = false,
            "--json" => as_json = true,
            _ if a.starts_with('-') || file.is_some() => return Err(format!("unexpected `{a}`\n{USAGE}")),
            _ => file = Some(a),
        }
    }
    let file = file.ok_or(USAGE)?;
    let analysis = pudding_sema::analyze(&file, root.as_deref());
    let Some(model) = &analysis.model else {
        return Err(analysis.errors().map(|d| format!("{}: {}", d.code, d.message)).collect::<Vec<_>>().join("\n"));
    };
    if let Some(w) = world {
        println!("{}", audit(model, &w, &c)?.to_json().to_pretty());
        return Ok(());
    }
    let out = check(model, &c)?;
    println!("{}", if as_json { out.to_json().to_pretty() } else { out.text() });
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
