//! `pudding fmt`: canonical source text.

use crate::source::{read, reason, Source, SourceSet};
use pudding_syntax::{ast::File, parse, print};
use pudding_util::{files, FileId};
use std::fs;
use std::path::Path;

/// Canonical text of a source.
#[derive(Debug)]
pub enum Formatted {
    Unchanged,
    Changed(String),
    /// The source has errors.
    Invalid(SourceSet),
    /// The printer lost something, so its text must not be used.
    Defect(&'static str),
}

pub fn format(source: Source) -> Formatted {
    let parsed = parse(&source.text, FileId(0));
    let Some(ast) = parsed.ast else {
        return Formatted::Invalid(SourceSet { files: vec![source], diagnostics: parsed.diagnostics });
    };
    let text = print(&ast);
    if text == source.text {
        return Formatted::Unchanged;
    }
    match parse(&text, FileId(0)).ast {
        None => Formatted::Defect("the formatted text does not parse"),
        Some(again) if again != ast => Formatted::Defect("the formatted text means something else"),
        // Equality of trees ignores comments.
        Some(again) if !same_comments(&again, &ast) => Formatted::Defect("the formatted text lost a comment"),
        Some(_) => Formatted::Changed(text),
    }
}

fn same_comments(a: &File, b: &File) -> bool {
    a.comments.iter().map(|c| &c.text).eq(b.comments.iter().map(|c| &c.text))
}

/// A link may lead out of the project, to a file that nobody asked to format.
fn refuse_links(path: &Path) -> Result<(), String> {
    match files::link_on(path) {
        Some(link) => Err(format!("{}: not formatted, since {} is a symbolic link", path.display(), link.display())),
        None => Ok(()),
    }
}

pub fn format_file(path: &Path) -> Result<Formatted, String> {
    refuse_links(path)?;
    read(path).map(format)
}

/// Replace a file in one step, so an interruption cannot leave half of it. Permissions are kept.
pub fn replace(path: &Path, text: &str) -> Result<(), String> {
    refuse_links(path)?;
    // Renaming would get around a read-only file.
    match fs::metadata(path) {
        Ok(m) if m.permissions().readonly() => return Err(format!("{}: file is read-only", path.display())),
        _ => {}
    }
    files::replace(path, text).map_err(|e| format!("{}: {}", path.display(), reason(&e)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(text: &str) -> Formatted {
        format(Source { path: "a.pudding".into(), text: text.into() })
    }

    #[test]
    fn outcomes() {
        let Formatted::Changed(text) = run("entity Job:   # note\n  pass") else { panic!() };
        assert_eq!(text, "entity Job:  # note\n    pass\n");
        assert!(matches!(run(&text), Formatted::Unchanged));
        assert!(matches!(run("entity"), Formatted::Invalid(s) if s.has_errors()));
    }

    #[test]
    fn examples_are_idempotent() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
        let mut count = 0;
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_none_or(|e| e != "pudding") {
                continue;
            }
            count += 1;
            match format_file(&path).unwrap() {
                Formatted::Unchanged => {}
                Formatted::Changed(text) => {
                    assert!(matches!(run(&text), Formatted::Unchanged), "{}", path.display())
                }
                other => panic!("{}: {other:?}", path.display()),
            }
        }
        assert_eq!(count, 29);
    }
}
