//! Source positions and diagnostics shared by every crate.

use unicode_width::UnicodeWidthStr;

/// Index of a loaded source file (assigned by whoever loads files; 0 for single-file use).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct FileId(pub u32);

/// Half-open byte range in one file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub fn new(file: FileId, start: usize, end: usize) -> Span {
        Span { file, start: start as u32, end: end as u32 }
    }
    pub fn to(self, other: Span) -> Span {
        Span { file: self.file, start: self.start.min(other.start), end: self.end.max(other.end) }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    Note,
}

/// A diagnostic with a stable code.
/// Code ranges: E0xxx syntax, E1xxx loading/linking, E2xxx typing/context,
/// E3xxx authority, W-prefixed warnings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub severity: Severity,
    pub code: &'static str,
    pub message: String,
    pub span: Span,
    /// Secondary labelled spans.
    pub related: Vec<(Span, String)>,
    /// Optional fix hint.
    pub help: Option<String>,
}

impl Diagnostic {
    pub fn error(code: &'static str, span: Span, message: impl Into<String>) -> Diagnostic {
        Diagnostic { severity: Severity::Error, code, message: message.into(), span, related: Vec::new(), help: None }
    }
    pub fn warning(code: &'static str, span: Span, message: impl Into<String>) -> Diagnostic {
        Diagnostic { severity: Severity::Warning, code, message: message.into(), span, related: Vec::new(), help: None }
    }
    pub fn with_help(mut self, help: impl Into<String>) -> Diagnostic {
        self.help = Some(help.into());
        self
    }
    pub fn with_related(mut self, span: Span, label: impl Into<String>) -> Diagnostic {
        self.related.push((span, label.into()));
        self
    }
    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }
}

/// Line/column lookup for rendering.
pub struct LineIndex {
    starts: Vec<u32>,
}

impl LineIndex {
    pub fn new(src: &str) -> LineIndex {
        let mut starts = vec![0u32];
        for (i, b) in src.bytes().enumerate() {
            if b == b'\n' {
                starts.push(i as u32 + 1);
            }
        }
        LineIndex { starts }
    }
    /// One-based (line, column); column counts bytes.
    pub fn line_col(&self, offset: u32) -> (u32, u32) {
        let line = match self.starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i - 1,
        };
        (line as u32 + 1, offset - self.starts[line] + 1)
    }
}

/// Render one diagnostic as `path:line:col: error[E0001]: message` plus the source line.
pub fn render(diag: &Diagnostic, path: &str, src: &str) -> String {
    let idx = LineIndex::new(src);
    let (line, col) = idx.line_col(diag.span.start);
    let sev = match diag.severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
        Severity::Note => "note",
    };
    let mut out = format!("{path}:{line}:{col}: {sev}[{}]: {}\n", diag.code, diag.message);
    if let Some(text) = src.lines().nth(line as usize - 1) {
        out.push_str(&format!("    {text}\n"));
        let start = col as usize - 1;
        let end = start + diag.span.end.saturating_sub(diag.span.start) as usize;
        // Positions count bytes, but the marks go below what is seen. A tab stays a tab, since only
        // the terminal knows its width.
        let before = text.get(..start).unwrap_or(text);
        let marked = text.get(start..end.min(text.len())).unwrap_or("");
        let pad: String = before.split('\t').map(|part| " ".repeat(part.width())).collect::<Vec<_>>().join("\t");
        out.push_str(&format!("    {pad}{}\n", "^".repeat(marked.width().max(1))));
    }
    if let Some(h) = &diag.help {
        out.push_str(&format!("    help: {h}\n"));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The line of marks for the part of `src` that is `what`.
    fn marks(src: &str, what: &str) -> String {
        let start = src.find(what).unwrap();
        let d = Diagnostic::error("E0000", Span::new(FileId(0), start, start + what.len()), "m");
        render(&d, "a", src).lines().nth(2).unwrap().to_string()
    }

    #[test]
    fn marks_are_below_the_text() {
        assert_eq!(marks("one\nab cde f\n", "cde"), "       ^^^");
        assert_eq!(marks("\"\u{e9}\" x", "x"), "        ^");
        assert_eq!(marks("\"\u{6f22}\" x", "x"), "         ^");
        assert_eq!(marks("a\tb x", "x"), "     \t  ^");
        assert_eq!(marks("\u{6f22}\u{e9} x", "\u{6f22}\u{e9}"), "    ^^^");
        // A span over several lines is marked to the end of the first, an empty one with one mark.
        assert_eq!(marks("ab\ncd", "b\ncd"), "     ^");
        assert_eq!(marks("ab", ""), "    ^");
    }
}
