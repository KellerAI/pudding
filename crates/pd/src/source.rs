//! Source files, their diagnostics, and finding `.pudding` files on disk.

use crate::exit::Exit;
use crate::report::{DiagnosticEntry, Related, Severity, SourceFile, Span};
use pudding_util::{files, sha256, span, Diagnostic, FileId, LineIndex};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

pub const EXTENSION: &str = "pudding";

/// One loaded file.
#[derive(Clone, Debug)]
pub struct Source {
    /// As shown to the user.
    pub path: String,
    pub text: String,
}

/// Files with the diagnostics found in them. `Span::file` indexes `files`.
#[derive(Clone, Debug, Default)]
pub struct SourceSet {
    pub files: Vec<Source>,
    pub diagnostics: Vec<Diagnostic>,
}

impl SourceSet {
    pub fn has_errors(&self) -> bool {
        self.diagnostics.iter().any(Diagnostic::is_error)
    }

    pub fn exit(&self) -> Exit {
        if self.has_errors() {
            Exit::InvalidSource
        } else {
            Exit::Pass
        }
    }

    fn file(&self, id: FileId) -> &Source {
        &self.files[id.0 as usize]
    }

    /// Position of a span, for reports.
    pub fn locate(&self, at: span::Span) -> Span {
        let file = self.file(at.file);
        let index = LineIndex::new(&file.text);
        let (line, column) = index.line_col(at.start);
        let (end_line, end_column) = index.line_col(at.end);
        Span { file: file.path.clone(), line, column, end_line, end_column }
    }

    /// Every diagnostic with its source line, secondary positions included.
    pub fn render(&self) -> String {
        let mut out = String::new();
        for d in &self.diagnostics {
            let file = self.file(d.span.file);
            out.push_str(&span::render(d, &file.path, &file.text));
            for (at, label) in &d.related {
                let at = self.locate(*at);
                out.push_str(&format!("    {}:{}:{}: {label}\n", at.file, at.line, at.column));
            }
        }
        out
    }

    pub fn entries(&self) -> Vec<DiagnosticEntry> {
        self.diagnostics
            .iter()
            .map(|d| {
                let at = self.locate(d.span);
                DiagnosticEntry {
                    code: d.code.to_string(),
                    severity: match d.severity {
                        span::Severity::Error => Severity::Error,
                        span::Severity::Warning => Severity::Warning,
                        span::Severity::Note => Severity::Note,
                    },
                    message: d.message.clone(),
                    file: at.file,
                    line: at.line,
                    column: at.column,
                    end_line: at.end_line,
                    end_column: at.end_column,
                    help: d.help.clone(),
                    related: d
                        .related
                        .iter()
                        .map(|(s, label)| Related { label: label.clone(), span: self.locate(*s) })
                        .collect(),
                }
            })
            .collect()
    }

    /// File list with digests, for `report.source.files`.
    pub fn digests(&self) -> Vec<SourceFile> {
        self.files.iter().map(|f| SourceFile { path: f.path.clone(), sha256: digest(&f.text) }).collect()
    }
}

/// SHA-256 in hexadecimal.
pub fn digest(text: &str) -> String {
    sha256::hex(sha256::sha256(text))
}

/// Read a source file. The error is a complete message.
pub fn read(path: &Path) -> Result<Source, String> {
    let shown = path.display().to_string();
    match fs::read_to_string(path) {
        Ok(text) => Ok(Source { path: shown, text }),
        Err(e) if e.kind() == ErrorKind::InvalidData => Err(format!("{shown}: not UTF-8 text")),
        Err(e) => Err(format!("{shown}: {}", reason(&e))),
    }
}

/// An I/O error without the operating system's number.
pub fn reason(e: &std::io::Error) -> String {
    match e.kind() {
        ErrorKind::NotFound => "no such file or directory".into(),
        ErrorKind::PermissionDenied => "permission denied".into(),
        _ => e.to_string(),
    }
}

/// Files named by `paths`, with every `.pudding` file below each directory, in a stable order and
/// without repeats. Hidden directories are skipped and links to directories are not followed.
pub fn collect(paths: &[String]) -> Result<Vec<PathBuf>, String> {
    let mut found = Vec::new();
    for given in paths {
        let path = Path::new(given);
        let meta = fs::metadata(path).map_err(|e| format!("{given}: {}", reason(&e)))?;
        if meta.is_dir() {
            let before = found.len();
            walk(path, EXTENSION, &mut found).map_err(|e| format!("{given}: {}", reason(&e)))?;
            if found.len() == before {
                return Err(format!("{given}: no .{EXTENSION} files in this directory"));
            }
        } else {
            found.push(path.to_path_buf());
        }
    }
    // Of a link and the file it leads to, the file stays, since `pudding fmt` refuses links.
    found.sort_by_cached_key(|p| files::link_on(p).is_some());
    let mut seen = std::collections::HashSet::new();
    found.retain(|p| seen.insert(fs::canonicalize(p).unwrap_or_else(|_| p.clone())));
    Ok(found)
}

/// Append the files with `extension` below `dir`, sorted by name within each directory.
pub(crate) fn walk(dir: &Path, extension: &str, found: &mut Vec<PathBuf>) -> std::io::Result<()> {
    let mut entries = fs::read_dir(dir)?.collect::<Result<Vec<_>, _>>()?;
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        // `pudding fmt .` should print `a.pudding`, not `./a.pudding`.
        let path = if dir == Path::new(".") { PathBuf::from(entry.file_name()) } else { entry.path() };
        if entry.file_type()?.is_dir() {
            if !entry.file_name().to_string_lossy().starts_with('.') {
                walk(&path, extension, found)?;
            }
        } else if path.extension().is_some_and(|e| e == extension) && path.is_file() {
            found.push(path);
        }
    }
    Ok(())
}

/// Read and parse each file on its own, without following imports.
pub fn parse_each(paths: &[PathBuf]) -> Result<SourceSet, String> {
    let mut set = SourceSet::default();
    for path in paths {
        let source = read(path)?;
        let id = FileId(set.files.len() as u32);
        set.diagnostics.extend(pudding_syntax::parse(&source.text, id).diagnostics);
        set.files.push(source);
    }
    Ok(set)
}
