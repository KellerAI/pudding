//! Generated models through both tools.

use crate::compare::{compare, minimize, Comparison, Finding, Limits, Severity};
use crate::gen;
use crate::run::{parallel, Tools};
use crate::Settings;
use pudding_util::Json;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::time::{Duration, Instant};

/// Time for shrinking one model.
pub const PATIENCE: Duration = Duration::from_secs(150);

pub struct Outcome {
    pub seed: u64,
    pub source: String,
    pub result: Comparison,
    pub origin: String,
}

fn number(n: usize) -> Json {
    Json::from(n as i64)
}

/// Median, 95th percentile and maximum.
pub fn percentiles(mut ms: Vec<u64>) -> (u64, u64, u64) {
    ms.sort_unstable();
    let at = |p: usize| ms.get((ms.len() * p / 100).min(ms.len().saturating_sub(1))).copied().unwrap_or(0);
    (at(50), at(95), at(100))
}

/// Compare the models of `count` seeds from `first`.
pub fn campaign(t: &Tools, s: &Settings, first: u64, count: usize, l: &Limits) -> Vec<Outcome> {
    let seeds: Vec<u64> = (first..first + count as u64).collect();
    parallel(&seeds, s.jobs, &s.work, |seed, dir| {
        let source = gen::model(*seed, &s.focus);
        let result = compare(t, &source, dir, l);
        Outcome {
            seed: *seed,
            source,
            result,
            origin: format!("generated, seed {seed}, focus [{}]", s.focus.join(",")),
        }
    })
}

/// Shrink a model for as long as a finding of the same kind remains.
pub fn shrink(t: &Tools, source: &str, finding: &Finding, dir: &Path, l: &Limits, budget: usize) -> String {
    // Every check of a slow model is slow.
    let started = Instant::now();
    let mut keeps = |text: &str| {
        if started.elapsed() > PATIENCE {
            return false;
        }
        // Without this many candidates would only fail after a full check.
        let path = dir.join("m.pudding");
        fs::write(&path, text).expect("the work directory is writable");
        let valid = t.pd(&["check", "--syntax-only", "m.pudding"], dir);
        valid.code == Some(0) && compare(t, text, dir, l).findings.iter().any(|f| f.kind == finding.kind)
    };
    minimize(source, &mut keeps, budget)
}

/// Save a model with both answers.
pub fn save(
    t: &Tools,
    dir: &Path,
    name: &str,
    source: &str,
    original: &str,
    finding: &Finding,
    origin: &str,
    work: &Path,
    l: &Limits,
) {
    let place = dir.join(name);
    fs::create_dir_all(&place).unwrap_or_else(|e| panic!("{}: {e}", place.display()));
    let r = compare(t, source, work, l);
    let write =
        |n: &str, text: &str| fs::write(place.join(n), text).unwrap_or_else(|e| panic!("{}: {e}", place.display()));
    write("model.pudding", source);
    if original != source {
        write("original.pudding", original);
    }
    if let Some(o) = &r.pd {
        write("pd.json", if o.stdout.is_empty() { "{}\n" } else { &o.stdout });
        if !o.stderr.is_empty() {
            write("pd.stderr.txt", &o.stderr);
        }
    }
    if let Some(o) = &r.reference {
        write("oracle.json", if o.stdout.is_empty() { "{}\n" } else { &o.stdout });
    }
    let now = r.findings.iter().find(|f| f.kind == finding.kind).unwrap_or(finding);
    let about = Json::obj([
        ("kind", Json::from(now.kind.as_str())),
        ("severity", now.severity.name().into()),
        ("claim", now.claim.as_str().into()),
        ("detail", now.detail.as_str().into()),
        ("origin", origin.into()),
    ]);
    write("finding.json", &(about.to_pretty() + "\n"));
}

pub fn summary(outcomes: &[Outcome], seconds: f64) -> Json {
    summary_of(outcomes.iter().map(|o| (o.seed, &o.result)), seconds)
}

struct Item<'a> {
    seed: u64,
    result: &'a Comparison,
}

pub fn summary_of<'a>(outcomes: impl Iterator<Item = (u64, &'a Comparison)>, seconds: f64) -> Json {
    let outcomes: Vec<Item> = outcomes.map(|(seed, result)| Item { seed, result }).collect();
    let valid: Vec<&Item> = outcomes.iter().filter(|o| o.result.valid).collect();
    let mut matrix: BTreeMap<String, usize> = BTreeMap::new();
    let mut limits: BTreeMap<String, usize> = BTreeMap::new();
    let mut methods: BTreeMap<String, usize> = BTreeMap::new();
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    let mut seeds: BTreeMap<String, Vec<u64>> = BTreeMap::new();
    let mut details: Vec<String> = vec![];
    for o in &valid {
        for ((a, b), n) in &o.result.matrix {
            *matrix.entry(format!("{a} / {b}")).or_default() += n;
        }
        for ((a, b), n) in &o.result.limits {
            *limits.entry(format!("{a} / {b}")).or_default() += n;
        }
        for ((a, b), n) in &o.result.methods {
            *methods.entry(format!("{a} / {b}")).or_default() += n;
        }
        for f in &o.result.findings {
            let k = format!("{}: {}", f.severity.name(), f.kind);
            *kinds.entry(k.clone()).or_default() += 1;
            if !matches!(f.severity, Severity::Low) && f.claim.is_empty() && f.kind != "pd-timeout" {
                details.push(format!("{}: {}: {}", o.seed, f.kind, f.detail));
            }
            let list = seeds.entry(k).or_default();
            if list.len() < 40 && list.last() != Some(&o.seed) {
                list.push(o.seed);
            }
        }
    }
    let counts = |m: BTreeMap<String, usize>| Json::obj(m.into_iter().map(|(k, n)| (k, number(n))));
    let times = |ms: Vec<u64>| {
        let (p50, p95, max) = percentiles(ms);
        Json::obj([("p50", number(p50 as usize)), ("p95", number(p95 as usize)), ("max", number(max as usize))])
    };
    let mut slow: Vec<&&Item> = valid.iter().collect();
    slow.sort_by_key(|o| std::cmp::Reverse(o.result.pd_ms));
    Json::obj([
        ("models", number(outcomes.len())),
        ("valid", number(valid.len())),
        ("oracle_complete", number(valid.iter().filter(|o| o.result.oracle == Some(true)).count())),
        ("oracle_incomplete", number(valid.iter().filter(|o| o.result.oracle == Some(false)).count())),
        ("oracle_no_answer", number(valid.iter().filter(|o| o.result.oracle.is_none()).count())),
        ("seconds", Json::from(seconds as i64)),
        ("pd_ms", times(valid.iter().map(|o| o.result.pd_ms).collect())),
        ("oracle_ms", times(valid.iter().map(|o| o.result.oracle_ms).collect())),
        ("agreement", counts(matrix)),
        ("limitations", counts(limits)),
        ("actions", counts(methods)),
        ("findings", counts(kinds)),
        ("finding_seeds", Json::obj(seeds.into_iter().map(|(k, s)| (k, Json::arr(s.into_iter().map(|s| s as i64)))))),
        ("details", Json::arr(details)),
        (
            "slowest",
            Json::arr(
                slow.iter().take(8).map(|o| {
                    Json::obj([("seed", Json::from(o.seed as i64)), ("pd_ms", number(o.result.pd_ms as usize))])
                }),
            ),
        ),
    ])
}

/// Minimize and save up to `each` models per kind of finding.
pub fn save_findings(
    t: &Tools,
    s: &Settings,
    outcomes: &[Outcome],
    l: &Limits,
    dir: &Path,
    each: usize,
    least: Severity,
) -> usize {
    let mut taken: BTreeMap<&str, usize> = BTreeMap::new();
    let mut work: Vec<(&Outcome, &Finding)> = vec![];
    for o in outcomes {
        let mut here: Vec<&str> = vec![];
        for f in o.result.findings.iter().filter(|f| f.severity <= least) {
            let n = taken.entry(&f.kind).or_default();
            if *n < each && !here.contains(&f.kind.as_str()) {
                *n += 1;
                here.push(&f.kind);
                work.push((o, f));
            }
        }
    }
    parallel(&work, s.jobs, &s.work, |(o, f), tmp| {
        let small = shrink(t, &o.source, f, tmp, l, s.budget);
        save(t, dir, &format!("{}-{}", f.kind, o.seed), &small, &o.source, f, &o.origin, tmp, l);
    })
    .len()
}
