//! Hostile input: mutated corpus files, extreme sizes, broken environments.

use crate::cases::files;
use crate::compare::{list, text};
use crate::rng::Rng;
use crate::run::{parallel, Output, Tools};
use crate::tree;
use crate::Settings;
use pudding_util::Json;
use std::fs;
use std::path::Path;

/// One run that did not end as it should, or a measurement.
pub struct Row {
    pub name: String,
    pub code: String,
    pub ms: u64,
    pub bad: Option<String>,
    pub note: String,
}

impl Row {
    fn new(name: impl Into<String>, o: &Output, bad: Option<String>) -> Row {
        let from_json = o.json().and_then(|j| {
            let check = |k| j.get("checks").and_then(|c| c.get(k)).map_or("", |c| text(c, "status")).to_string();
            let error = j.get("error").map(|e| text(e, "message").to_string());
            let first = list(&j, "diagnostics").first().map(|d| format!("{} {}", text(d, "code"), text(d, "message")));
            let verdicts: Vec<&str> =
                list(&j, "claims").iter().map(|c| text(c, "verdict")).filter(|v| !v.is_empty()).take(4).collect();
            let summary = format!(
                "consistency {}, feasibility {}, {}",
                check("consistency"),
                check("feasibility"),
                verdicts.join(" ")
            );
            error.or(j.get("acceptance").map(|_| summary)).or(first)
        });
        let note: String =
            from_json.unwrap_or_else(|| o.stderr.lines().next().unwrap_or("").to_string()).chars().take(200).collect();
        let code = o.code.map_or(if o.timed_out { "timeout".into() } else { "signal".into() }, |c| c.to_string());
        Row { name: name.into(), code, ms: o.ms, bad: bad.or(o.failure()), note }
    }
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("name", Json::from(self.name.as_str())),
            ("exit", self.code.as_str().into()),
            ("ms", Json::from(self.ms as i64)),
            ("bad", self.bad.as_deref().map_or(Json::Null, Json::from)),
            ("note", self.note.as_str().into()),
        ])
    }
}

fn write(dir: &Path, name: &str, text: impl AsRef<[u8]>) {
    fs::write(dir.join(name), text).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
}

// ---- Front-end fuzzing ----

fn mutate(source: &[u8], words: &[String], r: &mut Rng) -> Vec<u8> {
    let mut b = source.to_vec();
    // One changed token or line often leaves a valid model, which then reaches the solver.
    let gentle = r.chance(65);
    for _ in 0..if gentle { 1 } else { 1 + r.below(4) } {
        if b.is_empty() {
            break;
        }
        let i = r.below(b.len());
        match if gentle { 6 + r.below(4) } else { r.below(10) } {
            0 => b[i] = r.next() as u8,
            1 => {
                b.remove(i);
            }
            2 => b.insert(i, *r.pick(b"()[]~:=*!.,\"\\#\n\t \x00\xff")),
            3 => b.truncate(i),
            4 => {
                let end = (i + 1 + r.below(80)).min(b.len());
                b.drain(i..end);
            }
            5 => {
                let end = (i + 1 + r.below(80)).min(b.len());
                let copy = b[i..end].to_vec();
                let to = r.below(b.len());
                b.splice(to..to, copy);
            }
            // Whole tokens and lines.
            n => {
                let text = String::from_utf8_lossy(&b).into_owned();
                let mut lines: Vec<String> = text.lines().map(String::from).collect();
                if lines.is_empty() {
                    continue;
                }
                let at = r.below(lines.len());
                match n {
                    6 | 7 => {
                        let t = tree::tokens(&lines[at]);
                        if !t.is_empty() {
                            let t = r.pick(&t).clone();
                            let new = r.pick(words).clone();
                            lines[at].replace_range(t.start..t.end, &new);
                        }
                    }
                    8 => {
                        let line = lines.remove(at);
                        let to = r.below(lines.len() + 1);
                        lines.insert(to, line);
                    }
                    _ => {
                        let pad = " ".repeat(r.below(4) * 4);
                        lines[at] = pad + lines[at].trim_start();
                    }
                }
                b = (lines.join("\n") + "\n").into_bytes();
            }
        }
    }
    b
}

pub struct Fuzz {
    pub runs: usize,
    pub codes: Vec<(String, usize)>,
    pub bad: Vec<(Row, Vec<u8>)>,
}

pub fn fuzz(t: &Tools, s: &Settings, seed: u64, count: usize) -> Fuzz {
    let mut sources = vec![];
    ["examples", "tests"].iter().for_each(|d| files(&s.repo.join(d), "pudding", &mut sources));
    let sources: Vec<(String, Vec<u8>)> = sources
        .iter()
        .map(|p| {
            (
                p.strip_prefix(&s.repo).unwrap_or(p).display().to_string(),
                fs::read(p).expect("a corpus file is readable"),
            )
        })
        .collect();
    let mut words: Vec<String> = sources
        .iter()
        .flat_map(|(_, b)| {
            String::from_utf8_lossy(b).lines().flat_map(tree::tokens).map(|t| t.text).collect::<Vec<_>>()
        })
        .collect();
    words.extend(tree::KEYWORDS.iter().map(|k| k.to_string()));
    words.sort();
    words.dedup();
    let numbers: Vec<u64> = (0..count as u64).collect();
    let rows = parallel(&numbers, s.jobs, &s.work, |i, dir| {
        let mut r = Rng::new(seed.wrapping_mul(1_000_003).wrapping_add(*i));
        let (name, source) = &sources[*i as usize % sources.len()];
        let changed = mutate(source, &words, &mut r);
        write(dir, "m.pudding", &changed);
        let o = t.pd(&["check", "m.pudding", "--json", "--timeout", "3000"], dir);
        let silent =
            (matches!(o.code, Some(0..=2)) && o.json().is_none()).then(|| "no JSON on standard output".to_string());
        (Row::new(format!("{name} #{i}"), &o, silent), changed)
    });
    let mut codes = std::collections::BTreeMap::new();
    rows.iter().for_each(|(r, _)| *codes.entry(r.code.clone()).or_insert(0) += 1);
    Fuzz {
        runs: rows.len(),
        codes: codes.into_iter().collect(),
        bad: rows.into_iter().filter(|(r, _)| r.bad.is_some()).collect(),
    }
}

// ---- Sizes ----

fn door(extra: &str) -> String {
    format!("entity Door:\n    attribute ~open(self) := opaque \"Open\"\n    attribute sealed(self) := opaque \"Sealed\"\n{extra}")
}

/// Sources by name. Each stretches one dimension.
pub fn extreme_sources() -> Vec<(String, String)> {
    let mut out = vec![];
    let mut add = |name: String, text: String| out.push((name, text));
    for n in [10, 20, 30, 50] {
        let mut text = String::new();
        for i in 0..n {
            text += &format!("entity E{i}:\n    attribute ~p{i}(self) := opaque \"P\"\n    ensures ~s{i} := !self.~p{i}() if (first or new(self))\n    requires ~g{i} := !self.~p{i}()\n    closes action *\n    action m{i}():\n        changes only self.~p{i}()\n        ensures !self.~p{i}()\n");
        }
        add(format!("{n} entities"), text);
    }
    for n in [8, 30] {
        let params: Vec<String> = (0..n).map(|i| format!("a{i}: Door")).collect();
        add(format!("action with {n} parameters"), door(&format!("    action m({}):\n        changes only self.~open()\n        ensures self.~open()\n        requires a0.sealed() or !a0.sealed()\n", params.join(", "))));
    }
    for n in [4, 8, 30, 150] {
        let open: String = (0..n).map(|i| format!("(for all Door(x{i}): ")).collect();
        add(
            format!("{n} nested quantifiers"),
            door("") + &format!("requires ~deep := {open}x{}.sealed(){}\n", n - 1, ")".repeat(n)),
        );
    }
    for n in [90, 5_000, 200_000] {
        add(
            format!("{n} nested parentheses"),
            door("") + &format!("requires ~deep := for all Door(x): {}x.sealed(){}\n", "(".repeat(n), ")".repeat(n)),
        );
    }
    add(
        "100000 negations".into(),
        door("") + &format!("requires ~deep := for all Door(x): {}x.sealed()\n", "!".repeat(100_000)),
    );
    for n in [2_000, 50_000] {
        add(
            format!("{n} conjuncts"),
            door("") + &format!("requires ~wide := for all Door(x): {}\n", vec!["x.sealed()"; n].join(" and ")),
        );
    }
    let claims = |n: usize| {
        (0..n)
            .map(|i| format!("    requires ~g{i} := self.~open() or !self.~open() or self.sealed()\n"))
            .collect::<String>()
    };
    add("200 claims".into(), door(&claims(200)));
    add(
        "200 independent goals over changes".into(),
        door(
            &(0..200)
                .map(|i| format!("    requires ~g{i} := !self.~open(){}\n", " or self.sealed()".repeat(i % 7)))
                .collect::<String>(),
        ),
    );
    let mut relations = String::from("entity A:\n");
    (0..60).for_each(|i| relations += &format!("    attribute ~r{i}(self, x: A, y: A) := opaque \"R\"\n"));
    add(
        "60 ternary relations".into(),
        relations + "    requires ~g := for all A(x): (self.~r0(x, x) or !self.~r1(x, x))\n",
    );
    let mut calls = String::from("entity A:\n    action m0():\n        changes nothing\n");
    (1..60).for_each(|i| calls += &format!("    action m{i}():\n        invokes self.m{}()\n", i - 1));
    add("chain of 60 required calls".into(), calls);
    let mut tree_calls = String::from("entity A:\n    action m0():\n        changes nothing\n");
    (1..14).for_each(|i| {
        tree_calls += &format!("    action m{i}():\n        invokes self.m{0}()\n        invokes self.m{0}()\n", i - 1)
    });
    add("binary tree of required calls, depth 13".into(), tree_calls);
    let nested: String = (0..60).map(|i| format!("{}model M{i}:\n", "    ".repeat(i))).collect();
    add("60 nested models".into(), nested + &"    ".repeat(60) + "pass\n");
    add("long name".into(), door("").replace("Door", &"D".repeat(100_000)));
    add("empty file".into(), String::new());
    add("only comments".into(), "# nothing\n".repeat(1000));
    out
}

pub fn extremes(t: &Tools, s: &Settings) -> Vec<Row> {
    let mut rows = parallel(&extreme_sources(), s.jobs.min(4), &s.work, |(name, source), dir| {
        write(dir, "m.pudding", source);
        Row::new(name, &t.pd(&["check", "m.pudding", "--json"], dir), None)
    });
    let dir = s.work.join("extremes");
    let fresh = || {
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    };
    let small = door("    requires ~g := !self.~open()\n");

    // Imports.
    fresh();
    for i in 0..300 {
        write(&dir, &format!("f{i}.pudding"), format!("imports f{}\nentity E{i}:\n    pass\n", i + 1));
    }
    write(&dir, "f300.pudding", &small);
    rows.push(Row::new("chain of 300 imports", &t.pd(&["check", "f0.pudding", "--json"], &dir), None));
    fresh();
    write(&dir, "a.pudding", "imports b\nentity A:\n    pass\n");
    write(&dir, "b.pudding", "imports a\nentity B:\n    pass\n");
    rows.push(Row::new("cycle of imports", &t.pd(&["check", "a.pudding", "--json"], &dir), None));
    write(&dir, "a.pudding", "imports b\nmodel A:\n    includes b.B\n");
    write(&dir, "b.pudding", "imports a\nmodel B:\n    includes a.A\n");
    rows.push(Row::new("cycle of inclusions", &t.pd(&["check", "a.pudding", "--json"], &dir), None));
    write(&dir, "a.pudding", "imports a\nentity A:\n    pass\n");
    rows.push(Row::new("file that imports itself", &t.pd(&["check", "a.pudding", "--json"], &dir), None));

    // Bounds.
    write(&dir, "m.pudding", &small);
    let limits: &[&[&str]] = &[
        &["--scope", "12"],
        &["--scope", "1000"],
        &["--scope", "4294967295"],
        &["--scope", "0"],
        &["--scope", "99999999999999999999"],
        &["--steps", "0"],
        &["--steps", "30"],
        &["--steps", "4294967295"],
        &["--timeout", "1"],
        &["--seed", "4294967295"],
        &["--without", "no.such.claim"],
    ];
    for l in limits {
        let mut args = vec!["check", "m.pudding", "--json"];
        args.extend(*l);
        rows.push(Row::new(l.join(" "), &t.pd(&args, &dir), None));
    }

    // Invocations at the same time in the same directory.
    let turns: Vec<usize> = (0..40).collect();
    let outs = parallel(&turns, s.jobs, &s.work, |_, tmp| t.pd_in(&["check", "m.pudding", "--json"], &dir, tmp, &[]));
    let odd = outs.iter().filter(|o| o.stdout != outs[0].stdout || o.code != outs[0].code).count();
    rows.push(Row::new(
        "40 checks at once in one directory",
        &outs[0],
        (odd > 0).then(|| format!("{odd} runs differ")),
    ));
    rows.extend(receipts_at_once(t, s, &dir));
    rows.extend(solvers(t, &dir));
    rows.extend(worlds(t, &dir));
    rows
}

/// Trusted evidence writes receipts, so several runs write the same files.
fn receipts_at_once(t: &Tools, s: &Settings, dir: &Path) -> Vec<Row> {
    let helper = dir.join("always-passes");
    write(dir, "always-passes", "#!/bin/sh\nexit 0\n");
    make_executable(&helper);
    let source = door("    ensures ~start := !self.~open() if (first or new(self))\n        :: evidence shell(\"./always-passes\")\n    requires ~g := !self.~open()\n        :: evidence shell(\"./always-passes\")\n    closed * changes Door.~open():\n        pass\n");
    write(dir, "e.pudding", source);
    let turns: Vec<usize> = (0..30).collect();
    let outs = parallel(&turns, s.jobs, &s.work, |_, tmp| {
        t.pd_in(&["check", "e.pudding", "--json", "--trust-evidence"], dir, tmp, &[])
    });
    let last = t.pd(&["receipts", "e.pudding", "--json"], dir);
    let codes: std::collections::BTreeSet<Option<i32>> = outs.iter().map(|o| o.code).collect();
    let failed = outs.iter().find_map(Output::failure);
    let bad = failed.or((codes.len() > 1).then(|| format!("exit codes differ: {codes:?}")));
    vec![Row::new("30 checks with receipts at once", &outs[0], bad), Row::new("receipts after them", &last, None)]
}

fn make_executable(p: &Path) {
    use std::os::unix::fs::PermissionsExt;
    fs::set_permissions(p, fs::Permissions::from_mode(0o755)).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
}

/// Missing and misbehaving programs called `z3`.
fn solvers(t: &Tools, dir: &Path) -> Vec<Row> {
    let fakes = [
        ("no z3 on PATH", None),
        ("z3 is not executable", Some(("text", false))),
        ("z3 exits at once", Some(("#!/bin/sh\nexit 1\n", true))),
        ("z3 is silent and exits 0", Some(("#!/bin/sh\nexit 0\n", true))),
        ("z3 prints garbage", Some(("#!/bin/sh\nwhile read l; do echo '((((garbage'; done\n", true))),
        ("z3 says sat to everything", Some(("#!/bin/sh\n[ \"$1\" = --version ] && { echo 'Z3 version 4.13.3 - 64 bit'; exit; }\nwhile read l; do echo sat; done\n", true))),
        ("z3 says unsat to everything", Some(("#!/bin/sh\n[ \"$1\" = --version ] && { echo 'Z3 version 4.13.3 - 64 bit'; exit; }\nwhile read l; do echo unsat; done\n", true))),
        ("z3 hangs", Some(("#!/bin/sh\n[ \"$1\" = --version ] && { echo 'Z3 version 4.13.3 - 64 bit'; exit; }\nexec sleep 1000\n", true))),
        ("z3 is another program", Some(("#!/bin/sh\necho 'Hello 1.0'\n", true))),
        ("z3 is a broken binary", Some(("\u{7f}ELF\0\0\0", true))),
    ];
    let mut out = vec![];
    for (name, fake) in fakes {
        let bin = dir.join("fake-bin");
        let _ = fs::remove_dir_all(&bin);
        fs::create_dir_all(&bin).expect("the work directory is writable");
        if let Some((text, executable)) = fake {
            write(&bin, "z3", text);
            if executable {
                make_executable(&bin.join("z3"));
            }
        }
        for tool in ["sleep", "sh"] {
            let _ = std::os::unix::fs::symlink(format!("/bin/{tool}"), bin.join(tool));
        }
        let path = bin.display().to_string();
        let o = t.pd_in(&["check", "m.pudding", "--json", "--timeout", "1000"], dir, dir, &[("PATH", &path)]);
        let passes = o.code == Some(0);
        let usual = !matches!(o.code, Some(3)) && !name.contains("says") && !name.contains("hangs");
        let bad = passes.then(|| "accepted".to_string()).or(usual.then(|| "exit 3 expected".to_string()));
        out.push(Row::new(name, &o, bad));
    }
    out
}

/// Observation files that are wrong in one way each.
fn worlds(t: &Tools, dir: &Path) -> Vec<Row> {
    let good = r#"{"entities": {"Door": {"instances": ["d1"], "coverage": "complete"}}, "relations": {"Door.open": {"true": [["d1"]], "false": [], "coverage": "complete"}}}"#;
    let many: Vec<String> = (0..20_000).map(|i| format!("\"d{i}\"")).collect();
    let files: Vec<(&str, Vec<u8>)> = vec![
        ("world: valid", good.into()),
        ("world: empty file", vec![]),
        ("world: not JSON", b"{\"entities\": ".to_vec()),
        ("world: not UTF-8", vec![0xff, 0xfe, 0x00]),
        ("world: a list", b"[]".to_vec()),
        ("world: empty object", b"{}".to_vec()),
        ("world: null members", br#"{"entities": null, "relations": null}"#.to_vec()),
        ("world: unknown entity", good.replace("\"Door\"", "\"Window\"").into()),
        ("world: unknown relation", good.replace("Door.open", "Door.closed").into()),
        ("world: unknown instance", good.replace("[[\"d1\"]]", "[[\"d9\"]]").into()),
        ("world: wrong arity", good.replace("[[\"d1\"]]", "[[\"d1\", \"d1\"]]").into()),
        ("world: row both true and false", good.replace("\"false\": []", "\"false\": [[\"d1\"]]").into()),
        ("world: duplicate instance", good.replacen("[\"d1\"]", "[\"d1\", \"d1\"]", 1).into()),
        ("world: bad coverage", good.replace("complete", "total").into()),
        ("world: numbers for names", good.replace("\"d1\"", "1").into()),
        ("world: 20000 instances", good.replacen("[\"d1\"]", &format!("[{}]", many.join(", ")), 1).into()),
        ("world: 100000 nested lists", ("[".repeat(100_000) + &"]".repeat(100_000)).into_bytes()),
    ];
    let mut out = vec![];
    for (name, bytes) in files {
        write(dir, "w.json", bytes);
        for flag in ["--world", "--start"] {
            let o = t.pd(&["check", "m.pudding", "--json", flag, "w.json"], dir);
            out.push(Row::new(name.replace("world", &flag[2..]), &o, None));
        }
    }
    let o = t.pd(&["check", "m.pudding", "--json", "--world", "missing.json"], dir);
    out.push(Row::new("world: missing file", &o, None));
    out
}
