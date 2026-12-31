//! What a command is about: an entry file and optionally a declaration in it.

use crate::source::{reason, EXTENSION};
use std::path::{Path, PathBuf};

/// The file a directory stands for.
pub const ENTRY_FILE: &str = "main.pudding";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Target {
    /// Existing source file. Relative to the working directory unless given as absolute.
    pub entry: PathBuf,
    /// A model name or a claim or declaration ID. Only its form has been checked; whether it is a
    /// model or a claim, and whether it exists, is for the resolver to say.
    pub id: Option<String>,
}

/// Resolve the operands of an analysis command, in either order.
///
/// 1. An operand is a path if it ends in `.pudding`, contains a path separator, is `.` or `..`, or
///    names a directory that holds `main.pudding`. Anything else is an ID.
/// 2. A directory stands for its `main.pudding`.
/// 3. Without a path, the target is the working directory.
/// 4. At most one path and one ID; commands that ask about a declaration need the ID.
pub fn resolve(operands: &[String], needs_id: bool, cwd: &Path) -> Result<Target, String> {
    let (mut path, mut id) = (None, None);
    for operand in operands {
        let slot = if is_path(operand, cwd) { &mut path } else { &mut id };
        if let Some(first) = slot.replace(operand.as_str()) {
            return Err(format!("`{first}` and `{operand}` cannot both be the target; give one file and one ID"));
        }
    }
    if let Some(id) = id {
        check_id(id, cwd)?;
    } else if needs_id {
        return Err("this command needs the ID of a declaration, such as Queue.consistent".into());
    }
    Ok(Target { entry: entry(path, id, cwd)?, id: id.map(String::from) })
}

fn is_path(operand: &str, cwd: &Path) -> bool {
    operand.ends_with(&format!(".{EXTENSION}"))
        || operand.contains(std::path::is_separator)
        || matches!(operand, "." | "..")
        || cwd.join(operand).join(ENTRY_FILE).is_file()
}

fn entry(path: Option<&str>, id: Option<&str>, cwd: &Path) -> Result<PathBuf, String> {
    let Some(path) = path else {
        return if cwd.join(ENTRY_FILE).is_file() {
            Ok(PathBuf::from(ENTRY_FILE))
        } else {
            let what = id.map(|i| format!(" to look up `{i}` in")).unwrap_or_default();
            Err(format!("no {ENTRY_FILE} in the working directory{what}; name a .{EXTENSION} file"))
        };
    };
    let full = cwd.join(path);
    let meta = std::fs::metadata(&full).map_err(|e| format!("{path}: {}", reason(&e)))?;
    if !meta.is_dir() {
        return Ok(PathBuf::from(path));
    }
    if full.join(ENTRY_FILE).is_file() {
        // `.` adds nothing to the path shown in messages.
        Ok(if path == "." { PathBuf::from(ENTRY_FILE) } else { Path::new(path).join(ENTRY_FILE) })
    } else {
        Err(format!("{path}: no {ENTRY_FILE} in this directory; name a .{EXTENSION} file"))
    }
}

/// `Owner.member`, optionally with a generated part such as `#requires[1]` or `#given`.
fn check_id(id: &str, cwd: &Path) -> Result<(), String> {
    if cwd.join(id).exists() {
        return Err(format!("{id}: neither a .{EXTENSION} file nor a directory with {ENTRY_FILE}"));
    }
    let (name, clause) = match id.split_once('#') {
        Some((n, c)) => (n, Some(c)),
        None => (id, None),
    };
    let word = |s: &str| {
        s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    };
    let clause_ok = |c: &str| match c.split_once('[') {
        Some((kind, rest)) => {
            word(kind) && rest.strip_suffix(']').is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        }
        None => word(c),
    };
    // A file-level clause has no owner.
    if (name.is_empty() && clause.is_some() || name.split('.').all(word)) && clause.is_none_or(clause_ok) {
        Ok(())
    } else {
        Err(format!(
            "`{id}` is neither a file nor an ID; write IDs without `~` and parentheses, as in Queue.consistent"
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::golden::TempDir;

    fn project() -> TempDir {
        let dir = TempDir::new("target").unwrap();
        for d in ["pkg", "plain"] {
            std::fs::create_dir(dir.path().join(d)).unwrap();
        }
        for f in ["a.pudding", "pkg/main.pudding", "notes.txt"] {
            std::fs::write(dir.path().join(f), "").unwrap();
        }
        dir
    }

    #[test]
    fn rules() {
        let dir = project();
        let go = |line: &str, needs: bool| {
            let ops: Vec<String> = line.split_whitespace().map(String::from).collect();
            resolve(&ops, needs, dir.path()).map(|t| (t.entry.display().to_string(), t.id.unwrap_or_default()))
        };
        let is = |line: &str, entry: &str, id: &str| {
            assert_eq!(go(line, false), Ok((entry.to_string(), id.to_string())), "{line}");
        };
        is("a.pudding", "a.pudding", "");
        is("a.pudding Queue", "a.pudding", "Queue");
        is("Queue.submit#requires[1] a.pudding", "a.pudding", "Queue.submit#requires[1]");
        is("a.pudding Job.owner#given", "a.pudding", "Job.owner#given");
        is("pkg", "pkg/main.pudding", "");
        is("./pkg Q", "./pkg/main.pudding", "Q");

        let fails = |line: &str, needs: bool, part: &str| {
            let e = go(line, needs).unwrap_err();
            assert!(e.contains(part), "{line}: {e}");
        };
        fails("", false, "no main.pudding in the working directory");
        fails("Queue", false, "to look up `Queue`");
        fails("missing.pudding", false, "no such file");
        fails("./plain", false, "no main.pudding in this directory");
        fails("plain", false, "neither");
        fails("notes.txt", false, "neither");
        fails("a.pudding ~empty()", false, "without `~`");
        fails("a.pudding Q#requires[x]", false, "nor an ID");
        fails("a.pudding pkg", false, "cannot both");
        fails("A B", false, "cannot both");
        fails("a.pudding", true, "needs the ID");

        std::fs::write(dir.path().join(ENTRY_FILE), "").unwrap();
        is("", "main.pudding", "");
        is(".", "main.pudding", "");
        is("Queue", "main.pudding", "Queue");
    }
}
