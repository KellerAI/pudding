//! The corpus: every expectation file that runs `pudding check` on a valid source.

use crate::compare::{list, text};
use pudding_util::{toml_lite, Json};
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug)]
pub struct Case {
    /// Path of the expectation without its extension, or `seed N`.
    pub name: String,
    /// The directory of the sources; `None` for a generated model.
    pub dir: Option<PathBuf>,
    pub entry: String,
    pub source: String,
    pub root: Option<String>,
    pub flags: Vec<String>,
}

impl Case {
    /// The source stands alone, so that it may be moved and rewritten.
    pub fn single(&self) -> bool {
        !self.source.lines().any(|l| l.trim_start().starts_with("imports "))
    }
    pub fn has_flag(&self, f: &str) -> bool {
        self.flags.iter().any(|x| x == f)
    }
}

pub fn files(dir: &Path, extension: &str, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    let mut entries: Vec<PathBuf> = entries.filter_map(|e| Some(e.ok()?.path())).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            // What this tool saved is no expectation.
            if !p.ends_with("stress-findings") {
                files(&p, extension, out);
            }
        } else if p.extension().is_some_and(|e| e == extension) {
            out.push(p);
        }
    }
}

fn load(repo: &Path, file: &Path) -> Option<Case> {
    let t = toml_lite::parse(&fs::read_to_string(file).ok()?).ok()?;
    if t.get("exit").and_then(Json::as_i64)? > 1 || t.get("command").is_some() {
        return None;
    }
    let dir = file.parent()?;
    let dir = if dir.ends_with("expect") { dir.parent()? } else { dir };
    let stem = file.file_stem()?.to_str()?;
    let entry = Some(text(&t, "entry")).filter(|e| !e.is_empty()).map_or(format!("{stem}.pudding"), String::from);
    let flags: Vec<String> = list(&t, "flags").iter().filter_map(Json::as_str).map(String::from).collect();
    if flags.iter().any(|f| f == "--syntax-only") {
        return None;
    }
    // Observation files are found from anywhere.
    let flags = flags
        .into_iter()
        .map(|f| if dir.join(&f).is_file() { dir.join(&f).display().to_string() } else { f })
        .collect();
    Some(Case {
        name: file.strip_prefix(repo).unwrap_or(file).with_extension("").display().to_string(),
        source: fs::read_to_string(dir.join(&entry)).ok()?,
        dir: Some(dir.to_path_buf()),
        entry,
        root: t.get("root").and_then(Json::as_str).map(String::from),
        flags,
    })
}

pub fn corpus(repo: &Path, below: &[&str]) -> Vec<Case> {
    let mut found = vec![];
    below.iter().for_each(|d| files(&repo.join(d), "toml", &mut found));
    found.iter().filter_map(|f| load(repo, f)).collect()
}
