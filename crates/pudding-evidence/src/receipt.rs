//! Receipts: what a check was run on and what it found. README.md describes the file format.
//!
//! A receipt is a record, not a signature. It lives in the project, so whoever can edit the
//! sources can forge one; the digest only detects damage and accidental edits. What tells a forged
//! one before it stands in for a run is in `record.rs`.

use crate::protocol::{plain_path, Coverage, InputSet};
use crate::subject::ClaimKey;
use crate::{Depth, Review, Status};
use pudding_util::{files, sha256, Json};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::{fs, io};

pub const VERSION: i64 = 2;
/// Below the module root.
pub const DIRECTORY: &str = ".pudding-receipts";
/// In bytes. Enough for the names and digests of some 100,000 inputs.
const MAX_SIZE: u64 = 16 << 20;

/// Everything a result is bound to.
#[derive(Clone, Debug, PartialEq)]
pub struct Binding {
    /// Entry file and selected root: the design that was checked.
    pub entry: String,
    pub root: String,
    /// Shown to people. Never used to match.
    pub claim_id: String,
    pub subject: String,
    pub kind: String,
    pub anonymous: bool,
    pub normalized_claim: String,
    /// Definitions, expansions and members the claim depends on.
    pub resolved: String,
    /// `scope: Role = Implementation`, sorted.
    pub roles: Vec<String>,
    /// `shell` or `citation`.
    pub check: String,
    /// Whether the annotation asks for exhaustive coverage. What the checker reported is in [`Receipt`].
    pub exhaustive: bool,
    pub arguments: Vec<String>,
    /// Relative to the module root.
    pub declaring_file: String,
    pub declaring_sha256: String,
    pub working_dir: String,
    /// Version of pudding and of the runner protocol.
    pub runner: String,
    /// Digest of the program file; absent if it cannot be found.
    pub program_sha256: Option<String>,
    pub depth: Depth,
    pub review: Review,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    /// Reported by the checker in `PUDDING_RESULT`.
    Checker,
    /// A file named by an argument, recorded by pudding.
    Argument,
    /// The cited file.
    Citation,
}

/// A file the result depends on. The path is as reported, relative to the working directory.
#[derive(Clone, Debug, PartialEq)]
pub struct Input {
    pub path: String,
    pub sha256: String,
    pub origin: Origin,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Receipt {
    pub binding: Binding,
    /// `Passed`, `Failed`, `Inconclusive` or `Stale`.
    pub result: Status,
    /// What the checker reported. The request is `binding.exhaustive`.
    pub reported: Option<Coverage>,
    pub inputs: Vec<Input>,
    pub input_sets: Vec<InputSet>,
    /// The checker said that these inputs are all.
    pub inputs_complete: bool,
    /// Digest of the pudding that ran the check. Only there if the receipt can be used in place of a run.
    pub build: Option<String>,
    /// As reported by the checker.
    pub mapping: Json,
    pub notes: Option<String>,
    pub failure: Option<String>,
    /// Seconds since 1970, UTC.
    pub timestamp: i64,
}

impl Binding {
    pub fn key(&self) -> ClaimKey {
        ClaimKey::new(&self.subject, &self.kind, self.anonymous, &self.normalized_claim)
    }

    /// Name of the place for this claim and check. Contains no ordinal, and nothing that merely
    /// makes a receipt stale.
    pub fn slot(&self) -> String {
        let key = self.key();
        let parts = [&self.entry, &self.root, &key.owner, &key.kind, &key.text, &self.check];
        let parts =
            Json::arr([Json::arr(parts.map(|p| p.as_str())), Json::arr(self.arguments.iter().map(String::as_str))]);
        crate::digest(parts.to_compact())[..32].to_string()
    }

    /// Same claim in the same design, whatever the check.
    pub(crate) fn same_claim(&self, other: &Binding) -> bool {
        (&self.entry, &self.root, self.key()) == (&other.entry, &other.root, other.key())
    }

    /// Why a receipt bound to `self` does not speak for `now`.
    fn changes(&self, now: &Binding) -> Vec<String> {
        let mut out = vec![];
        let mut note = |changed: bool, what: &str| {
            if changed {
                out.push(what.to_string());
            }
        };
        note(self.normalized_claim != now.normalized_claim, "the claim changed");
        note(self.resolved != now.resolved, "what the claim resolves to changed");
        note((&self.check, &self.arguments) != (&now.check, &now.arguments), "the arguments changed");
        note(self.exhaustive != now.exhaustive, "the exhaustive label changed");
        note(self.roles != now.roles, "the role selections changed");
        note(self.declaring_file != now.declaring_file, "the declaration moved to another file");
        note(self.declaring_sha256 != now.declaring_sha256, "the declaring file changed");
        note(self.program_sha256 != now.program_sha256, "the checker program changed");
        note(self.runner != now.runner, "the runner changed");
        note((self.depth, self.review) != (now.depth, now.review), "the review settings changed");
        out
    }
}

/// Describe the first input that is not the file now on disk.
fn changed_input(inputs: &[Input], root: &Path, dir: &Path) -> Option<String> {
    inputs.iter().find_map(|i| {
        let digest = match i.origin {
            Origin::Citation => crate::citation::read(root, dir, &i.path).ok().map(crate::digest),
            Origin::Checker | Origin::Argument => sha256::file(&dir.join(&i.path)).ok().map(sha256::hex),
        };
        match digest {
            Some(digest) if digest == i.sha256 => None,
            Some(_) => Some(format!("input {} changed", i.path)),
            None => Some(format!("input {} cannot be read", i.path)),
        }
    })
}

/// What became of a set of files.
#[derive(Debug, PartialEq)]
pub(crate) enum Membership {
    Same,
    Changed(String),
    /// Nobody can say, for example because a directory cannot be read.
    Unknown(String),
}

/// Look again for the files of a set. pudding's own receipts are not among them.
pub(crate) fn membership(set: &InputSet, dir: &Path) -> Membership {
    let mut found = BTreeSet::new();
    let mut open = vec![set.directory.clone()];
    while let Some(directory) = open.pop() {
        let unknown = |e: &dyn std::fmt::Display| Membership::Unknown(format!("{directory} cannot be listed: {e}"));
        let entries = match fs::read_dir(dir.join(&directory)) {
            Ok(entries) => entries,
            // A set in a directory that is gone has no members.
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return unknown(&e),
        };
        for entry in entries {
            let entry = match entry {
                Ok(entry) => entry,
                Err(e) => return unknown(&e),
            };
            let Ok(name) = entry.file_name().into_string() else { return unknown(&"a name is not UTF-8") };
            let path = plain_path(&format!("{directory}/{name}"));
            let (link, kind) = match (entry.file_type(), fs::metadata(entry.path())) {
                (Ok(t), Ok(m)) => (t.is_symlink(), m),
                // A link to nothing is no file.
                (Ok(t), Err(e)) if t.is_symlink() && e.kind() == io::ErrorKind::NotFound => continue,
                (Err(e), _) | (_, Err(e)) => return unknown(&e),
            };
            if kind.is_dir() {
                if set.recursive && link {
                    return Membership::Unknown(format!("{path} is a link to a directory"));
                }
                if set.recursive && name != DIRECTORY {
                    open.push(path);
                }
            } else if fits(&set.pattern, &name) {
                found.insert(path);
            }
        }
    }
    let known: BTreeSet<String> = set.members.iter().cloned().collect();
    let what = format!("the files {} in {}", set.pattern, set.directory);
    if let Some(new) = found.difference(&known).next() {
        return Membership::Changed(format!("{what} changed: {new} is new"));
    }
    match known.difference(&found).next() {
        Some(gone) => Membership::Changed(format!("{what} changed: {gone} is gone")),
        None => Membership::Same,
    }
}

/// Whether a file name fits a pattern in which `*` stands for any number of characters.
fn fits(pattern: &str, name: &str) -> bool {
    let Some((head, rest)) = pattern.split_once('*') else { return pattern == name };
    let Some(mut left) = name.strip_prefix(head) else { return false };
    let mut parts: Vec<&str> = rest.split('*').collect();
    let tail = parts.pop().unwrap_or_default();
    for part in parts {
        let Some(at) = left.find(part) else { return false };
        left = &left[at + part.len()..];
    }
    left.ends_with(tail)
}

impl Receipt {
    /// Why this receipt cannot be relied on for `now`. Empty when it is current. `root` is the
    /// module root and `dir` the working directory of the check.
    pub fn staleness(&self, now: &Binding, root: &Path, dir: &Path) -> Vec<String> {
        let mut out = self.binding.changes(now);
        out.extend(self.changed_input(root, dir));
        out
    }

    /// Describe the first input or set of inputs that is not what it was.
    pub(crate) fn changed_input(&self, root: &Path, dir: &Path) -> Option<String> {
        let sets = || {
            self.input_sets.iter().find_map(|s| match membership(s, dir) {
                Membership::Changed(what) => Some(what),
                Membership::Same | Membership::Unknown(_) => None,
            })
        };
        changed_input(&self.inputs, root, dir).or_else(sets)
    }

    /// Why this receipt cannot stand in for a run although it is current: something the result may
    /// depend on is not known, or cannot be looked at again.
    pub(crate) fn untracked(&self, dir: &Path) -> Option<String> {
        if !self.inputs_complete {
            return Some("the checker does not declare its inputs complete".into());
        }
        if self.binding.program_sha256.is_none() {
            return Some("the checker program is not identified".into());
        }
        if self.build.is_none() || self.build != crate::protocol::build() {
            return Some("another build of pudding recorded it".into());
        }
        let known: BTreeSet<String> = self.inputs.iter().map(|i| plain_path(&i.path)).collect();
        self.input_sets.iter().find_map(|s| {
            if let Some(m) = s.members.iter().find(|m| !known.contains(*m)) {
                return Some(format!("{m} is in a set of inputs, but its content is not recorded"));
            }
            match membership(s, dir) {
                Membership::Same => None,
                Membership::Changed(why) | Membership::Unknown(why) => Some(why),
            }
        })
    }

    /// What the check covered. Unless the checker reports more, that is a sample.
    pub fn coverage(&self) -> Coverage {
        self.reported.unwrap_or(Coverage::Sampled)
    }

    /// In what respects this run established less than `other`.
    pub fn weaker_than(&self, other: &Receipt) -> Vec<String> {
        let mut out = vec![];
        if self.coverage() == Coverage::Sampled && other.coverage() == Coverage::Exhaustive {
            out.push(format!("coverage {} instead of {}", self.coverage_text(), other.coverage_text()));
        }
        let (a, b) = (&self.binding, &other.binding);
        if a.depth < b.depth {
            out.push(format!("depth {} instead of {}", a.depth.name(), b.depth.name()));
        }
        if a.review < b.review {
            out.push(format!("review {} instead of {}", a.review.name(), b.review.name()));
        }
        out
    }

    pub fn coverage_text(&self) -> String {
        crate::protocol::coverage_text(self.reported)
    }

    pub fn to_json(&self) -> Json {
        let mut json = self.content();
        let digest = crate::digest(json.to_compact());
        json.set("digest", digest);
        json
    }

    fn content(&self) -> Json {
        let b = &self.binding;
        let strings = |list: &[String]| Json::arr(list.iter().map(String::as_str));
        let optional = |s: &Option<String>| s.as_deref().map_or(Json::Null, Json::from);
        let input = |i: &Input| {
            Json::obj([
                ("path", i.path.as_str().into()),
                ("sha256", i.sha256.as_str().into()),
                ("origin", i.origin.name().into()),
            ])
        };
        Json::obj([
            ("version", Json::Int(VERSION)),
            ("entry", b.entry.as_str().into()),
            ("root", b.root.as_str().into()),
            ("claim_id", b.claim_id.as_str().into()),
            ("subject", b.subject.as_str().into()),
            ("kind", b.kind.as_str().into()),
            ("anonymous", b.anonymous.into()),
            ("normalized_claim", b.normalized_claim.as_str().into()),
            ("resolved", b.resolved.as_str().into()),
            ("roles", strings(&b.roles)),
            ("check", b.check.as_str().into()),
            ("requested_coverage", requested(b.exhaustive).name().into()),
            ("arguments", strings(&b.arguments)),
            ("declaring_file", b.declaring_file.as_str().into()),
            ("declaring_sha256", b.declaring_sha256.as_str().into()),
            ("working_dir", b.working_dir.as_str().into()),
            ("runner", b.runner.as_str().into()),
            ("program_sha256", optional(&b.program_sha256)),
            ("depth", b.depth.to_json()),
            ("review", b.review.name().into()),
            ("result", self.result.name().into()),
            ("reported_coverage", self.reported.map_or(Json::Null, |c| c.name().into())),
            ("inputs", Json::Array(self.inputs.iter().map(input).collect())),
            ("input_sets", Json::Array(self.input_sets.iter().map(InputSet::to_json).collect())),
            ("inputs_complete", self.inputs_complete.into()),
            ("build", optional(&self.build)),
            ("mapping", self.mapping.clone()),
            ("notes", optional(&self.notes)),
            ("failure", optional(&self.failure)),
            ("timestamp", Json::Int(self.timestamp)),
            ("time", utc(self.timestamp).into()),
        ])
    }

    pub fn from_json(json: &Json) -> Result<Receipt, String> {
        let get = |k: &str| json.get(k).ok_or_else(|| format!("no member `{k}`"));
        let bad = |k: &str| format!("unexpected value of `{k}`");
        let string = |k: &str| get(k)?.as_str().map(String::from).ok_or_else(|| bad(k));
        let boolean = |k: &str| get(k)?.as_bool().ok_or_else(|| bad(k));
        let optional = |k: &str| match get(k)? {
            Json::Null => Ok(None),
            v => v.as_str().map(|s| Some(s.to_string())).ok_or_else(|| bad(k)),
        };
        let strings = |k: &str| {
            let list = get(k)?.as_array().ok_or_else(|| bad(k))?;
            list.iter().map(|v| v.as_str().map(String::from).ok_or_else(|| bad(k))).collect::<Result<Vec<_>, _>>()
        };
        match get("version")?.as_i64() {
            Some(VERSION) => {}
            // Format 1 took the word of the annotation for exhaustive coverage.
            Some(old) if old < VERSION => {
                return Err(format!("receipt format {old} is not {VERSION}, so the check has to run again"));
            }
            _ => return Err(bad("version")),
        }
        let coverage = |k: &str| match optional(k)? {
            None => Ok(None),
            Some(c) => Coverage::parse(&c).map(Some).ok_or_else(|| bad(k)),
        };
        let input = |v: &Json| {
            let text = |k: &str| v.get(k).and_then(Json::as_str);
            Some(Input {
                path: text("path")?.into(),
                sha256: text("sha256")?.into(),
                origin: Origin::ALL.into_iter().find(|o| Some(o.name()) == text("origin"))?,
            })
        };
        let receipt = Receipt {
            binding: Binding {
                entry: string("entry")?,
                root: string("root")?,
                claim_id: string("claim_id")?,
                subject: string("subject")?,
                kind: string("kind")?,
                anonymous: boolean("anonymous")?,
                normalized_claim: string("normalized_claim")?,
                resolved: string("resolved")?,
                roles: strings("roles")?,
                check: string("check")?,
                exhaustive: coverage("requested_coverage")?.ok_or_else(|| bad("requested_coverage"))?
                    == Coverage::Exhaustive,
                arguments: strings("arguments")?,
                declaring_file: string("declaring_file")?,
                declaring_sha256: string("declaring_sha256")?,
                working_dir: string("working_dir")?,
                runner: string("runner")?,
                program_sha256: optional("program_sha256")?,
                depth: Depth::from_json(get("depth")?).ok_or_else(|| bad("depth"))?,
                review: Review::parse(&string("review")?).ok_or_else(|| bad("review"))?,
            },
            result: Status::parse(&string("result")?).ok_or_else(|| bad("result"))?,
            reported: coverage("reported_coverage")?,
            inputs: get("inputs")?
                .as_array()
                .and_then(|l| l.iter().map(input).collect())
                .ok_or_else(|| bad("inputs"))?,
            input_sets: get("input_sets")?
                .as_array()
                .and_then(|l| l.iter().map(InputSet::from_json).collect())
                .ok_or_else(|| bad("input_sets"))?,
            inputs_complete: boolean("inputs_complete")?,
            build: optional("build")?,
            mapping: get("mapping")?.clone(),
            notes: optional("notes")?,
            failure: optional("failure")?,
            timestamp: get("timestamp")?.as_i64().ok_or_else(|| bad("timestamp"))?,
        };
        if string("digest")? != crate::digest(receipt.content().to_compact()) {
            return Err("the content does not match its digest".into());
        }
        Ok(receipt)
    }
}

fn requested(exhaustive: bool) -> Coverage {
    if exhaustive {
        Coverage::Exhaustive
    } else {
        Coverage::Sampled
    }
}

impl Origin {
    const ALL: [Origin; 3] = [Origin::Checker, Origin::Argument, Origin::Citation];
    fn name(self) -> &'static str {
        match self {
            Origin::Checker => "checker",
            Origin::Argument => "argument",
            Origin::Citation => "citation",
        }
    }
}

/// `2026-12-29T08:30:00Z`
pub fn utc(seconds: i64) -> String {
    let (days, rest) = (seconds.div_euclid(86_400), seconds.rem_euclid(86_400));
    // Civil date from days since 1970-01-01, counting years from March.
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let day = z.rem_euclid(146_097);
    let year = (day - day / 1460 + day / 36_524 - day / 146_096) / 365;
    let of_year = day - (365 * year + year / 4 - year / 100);
    let shifted = (5 * of_year + 2) / 153;
    let month = if shifted < 10 { shifted + 3 } else { shifted - 9 };
    let year = year + era * 400 + i64::from(month <= 2);
    let date = of_year - (153 * shifted + 2) / 5 + 1;
    format!("{year:04}-{month:02}-{date:02}T{:02}:{:02}:{:02}Z", rest / 3600, rest / 60 % 60, rest % 60)
}

// ---- Storage ----

/// A receipt on disk.
#[derive(Clone, Debug, PartialEq)]
pub struct Stored {
    pub file: PathBuf,
    /// The approved baseline of its slot, or the last run that could not replace it.
    pub baseline: bool,
    pub receipt: Receipt,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Receipts {
    pub items: Vec<Stored>,
    /// Files that are not intact receipts, with the reason.
    pub damaged: Vec<(PathBuf, String)>,
}

pub(crate) struct Store {
    dir: PathBuf,
}

impl Store {
    pub fn new(module_root: &Path) -> Store {
        Store { dir: module_root.join(DIRECTORY) }
    }

    pub fn file(&self, slot: &str, baseline: bool) -> PathBuf {
        self.dir.join(if baseline { format!("{slot}.json") } else { format!("{slot}.latest.json") })
    }

    pub fn load(&self) -> Receipts {
        let mut out = Receipts::default();
        let entries = match files::not_a_link(&self.dir).and_then(|_| fs::read_dir(&self.dir)) {
            Ok(entries) => entries,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return out,
            Err(e) => {
                out.damaged.push((self.dir.clone(), e.to_string()));
                return out;
            }
        };
        let mut places: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
        places.retain(|p| p.extension().is_some_and(|e| e == "json"));
        places.sort();
        for file in places {
            let read = || -> Result<Stored, String> {
                let text = files::read(&file, MAX_SIZE).map_err(|e| e.to_string())?;
                let receipt = Receipt::from_json(&Json::parse(&text).map_err(|e| e.to_string())?)?;
                let slot = receipt.binding.slot();
                let baseline = [true, false].into_iter().find(|b| self.file(&slot, *b) == file);
                // A copy under another name would justify a claim it was not made for.
                let baseline = baseline.ok_or("the file name belongs to another claim or check")?;
                if baseline && receipt.result != Status::Passed {
                    return Err("a baseline must record a passing run".into());
                }
                if baseline && receipt.binding.exhaustive && receipt.coverage() != Coverage::Exhaustive {
                    return Err("exhaustive coverage was asked for and is not confirmed".into());
                }
                Ok(Stored { file: file.clone(), baseline, receipt })
            };
            match read() {
                Ok(s) => out.items.push(s),
                Err(why) => out.damaged.push((file.clone(), why)),
            }
        }
        out
    }

    pub fn write(&self, receipt: &Receipt, baseline: bool) -> io::Result<()> {
        let text = receipt.to_json().to_pretty();
        if text.len() as u64 > MAX_SIZE {
            return Err(io::Error::other(format!("it is larger than {MAX_SIZE} bytes")));
        }
        fs::create_dir_all(&self.dir)?;
        files::not_a_link(&self.dir)?;
        files::replace(&self.file(&receipt.binding.slot(), baseline), &text)
    }

    pub fn remove(&self, slot: &str, baseline: bool) {
        // Absent is fine. If removal fails the receipt stays and is shown.
        let _ = fs::remove_file(self.file(slot, baseline));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn patterns() {
        for (pattern, name, wanted) in [
            ("*", "a", true),
            ("*.py", "a.py", true),
            ("*.py", "a.pyc", false),
            ("a*b*c", "a--b-bc", true),
            ("a*b*c", "a--c", false),
            ("ab*ba", "aba", false),
            ("a.py", "a.py", true),
            ("a.py", "b.py", false),
        ] {
            assert_eq!(fits(pattern, name), wanted, "{pattern} {name}");
        }
    }
}
