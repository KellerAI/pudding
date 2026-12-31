//! `citation("file", 42, "x", "y")`: textual presence, nothing more.
//!
//! Citations run without the trust that commands need, so they read nothing outside the project.
//! The project is what imports can reach: the module root and everything below it.

use crate::receipt::{Input, Origin};
use crate::Status;
use std::io::ErrorKind;
use std::path::{Component, Path, PathBuf};

/// Read a cited file. Where it really lies is settled before any of its content is read: a path that
/// looks harmless may lead out of the project through `..` or a symbolic link.
pub(crate) fn read(root: &Path, dir: &Path, file: &str) -> Result<Vec<u8>, (Status, String)> {
    if Path::new(file).is_absolute() {
        return Err((Status::Failed, format!("{file}: a cited file is named relative to the declaring file")));
    }
    let outside = || {
        let why = "leads outside the module root; a citation reads only files of the project, whatever is trusted";
        (Status::Blocked, format!("{file} {why}"))
    };
    let unavailable = |e: std::io::Error| {
        let why = match e.kind() {
            ErrorKind::NotFound => "no such file".to_string(),
            ErrorKind::PermissionDenied => "permission denied".into(),
            _ => e.to_string(),
        };
        (Status::Unavailable, format!("{file}: {why}"))
    };
    let root = std::fs::canonicalize(root).map_err(unavailable)?;
    let path = dir.join(file);
    let found = match std::fs::canonicalize(&path) {
        Ok(found) => found,
        // Do not tell what exists out there.
        Err(_) if !folded(&path).starts_with(&root) => return Err(outside()),
        Err(e) => return Err(unavailable(e)),
    };
    if !found.starts_with(&root) {
        return Err(outside());
    }
    if !std::fs::metadata(&found).map_err(unavailable)?.is_file() {
        return Err((Status::Unavailable, format!("{file}: not a regular file")));
    }
    std::fs::read(&found).map_err(unavailable)
}

/// The path without `.` and `..`, as far as its text tells.
fn folded(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in path.components() {
        match part {
            Component::ParentDir => drop(out.pop()),
            Component::CurDir => {}
            part => out.push(part),
        }
    }
    out
}

/// Check a citation relative to `dir`. Returns the digest of the file that was read.
pub(crate) fn check(root: &Path, dir: &Path, args: &[String]) -> (Status, Option<String>, Vec<Input>) {
    let failed = |m: String| (Status::Failed, Some(m), vec![]);
    let [file, line, texts @ ..] = args else {
        return failed("a citation needs a file, a line and at least one text".into());
    };
    let number = match line.parse::<usize>() {
        Ok(n) if n > 0 && !texts.is_empty() && texts.iter().all(|t| !t.is_empty()) => n,
        _ => return failed("a citation needs a one-based line and nonempty texts".into()),
    };
    let bytes = match read(root, dir, file) {
        Ok(b) => b,
        Err((status, why)) => return (status, Some(why), vec![]),
    };
    let inputs = vec![Input { path: file.clone(), sha256: crate::digest(&bytes), origin: Origin::Citation }];
    let failed = |m: String, inputs| (Status::Failed, Some(m), inputs);
    let Ok(text) = String::from_utf8(bytes) else {
        return failed(format!("{file}: not UTF-8 text"), inputs);
    };
    // `lines` drops one line ending and does not count an empty line after the last one.
    let Some(found) = text.lines().nth(number - 1) else {
        return failed(format!("{file} has {} lines, so no line {number}", text.lines().count()), inputs);
    };
    let missing: Vec<String> = texts.iter().filter(|t| !found.contains(t.as_str())).map(|t| format!("{t:?}")).collect();
    if missing.is_empty() {
        (Status::Passed, None, inputs)
    } else {
        failed(format!("{file}:{number} does not contain {}", missing.join(", ")), inputs)
    }
}
