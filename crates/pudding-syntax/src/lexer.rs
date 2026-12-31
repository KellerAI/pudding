//! Lexer and layout. `NL`/`IN`/`OUT` appear as [`Tok::Newline`], [`Tok::Indent`], [`Tok::Dedent`].

use crate::codes;
use crate::token::{Comment, Kw, Tok, Token};
use pudding_util::{Diagnostic, FileId, Span};

#[derive(Clone, Debug, Default)]
pub struct LexResult {
    /// Always ends with [`Tok::Eof`]; `Indent` and `Dedent` are balanced.
    pub tokens: Vec<Token>,
    pub comments: Vec<Comment>,
    /// Start offsets of the first token or comment after a blank line, ascending.
    pub blanks: Vec<u32>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Split a source file into tokens. Never fails; problems are reported as diagnostics.
pub fn lex(src: &str, file: FileId) -> LexResult {
    let mut lexer = Lexer {
        src,
        file,
        out: LexResult::default(),
        levels: vec![0],
        open: Vec::new(),
        quantifiers: 0,
        continues: false,
        started: false,
        line_end: 0,
    };
    lexer.run();
    lexer.out
}

struct Lexer<'a> {
    src: &'a str,
    file: FileId,
    out: LexResult,
    /// Indentation columns of the open suites.
    levels: Vec<usize>,
    // State of the current logical line.
    /// Unclosed `(` and `[`.
    open: Vec<(char, Span)>,
    /// `for`s whose colon has not been seen.
    quantifiers: usize,
    /// The last token leaves the line syntactically incomplete.
    continues: bool,
    started: bool,
    line_end: usize,
}

/// Tokens after which a formula cannot be complete. The quantifier colon is handled separately.
fn needs_more(tok: &Tok) -> bool {
    match tok {
        Tok::Define | Tok::NotEq => true,
        Tok::Sym(c) => matches!(c, '=' | '!' | ',' | '(' | '[' | '.' | '~'),
        Tok::Kw(k) => matches!(
            k,
            Kw::And
                | Kw::Or
                | Kw::If
                | Kw::Contains
                | Kw::Where
                | Kw::Before
                | Kw::After
                | Kw::Invokes
                | Kw::While
                | Kw::Always
                | Kw::Never
                | Kw::Reachable
                | Kw::For
                | Kw::All
                | Kw::Some
                | Kw::Unique
                | Kw::Of
                | Kw::In
                | Kw::Generated
                | Kw::Old
                | Kw::New
                | Kw::Enters
                | Kw::Leaves
        ),
        _ => false,
    }
}

impl<'a> Lexer<'a> {
    fn span(&self, start: usize, end: usize) -> Span {
        Span::new(self.file, start, end)
    }
    fn error(&mut self, code: &'static str, start: usize, end: usize, message: impl Into<String>) {
        let span = self.span(start, end);
        self.out.diagnostics.push(Diagnostic::error(code, span, message));
    }
    fn layout(&mut self, kind: Tok, at: usize) {
        let span = self.span(at, at);
        self.out.tokens.push(Token { kind, span });
    }

    fn run(&mut self) {
        let mut pos = if self.src.starts_with('\u{feff}') { 3 } else { 0 };
        let mut blank = false;
        while pos < self.src.len() {
            let newline = self.src[pos..].find('\n').map(|i| pos + i);
            let next = newline.map_or(self.src.len(), |i| i + 1);
            let mut end = newline.unwrap_or(self.src.len());
            if newline.is_some() && self.src[pos..end].ends_with('\r') {
                end -= 1;
            }
            self.line(pos, end, &mut blank);
            pos = next;
        }
        if self.started {
            self.end_logical_line();
        }
        for _ in 1..self.levels.len() {
            self.layout(Tok::Dedent, self.src.len());
        }
        self.layout(Tok::Eof, self.src.len());
    }

    fn end_logical_line(&mut self) {
        if let Some((c, span)) = self.open.first().copied() {
            self.out.diagnostics.push(Diagnostic::error(
                codes::UNCLOSED_DELIMITER,
                span,
                format!("`{c}` is never closed"),
            ));
        }
        self.layout(Tok::Newline, self.line_end);
        self.open.clear();
        self.quantifiers = 0;
        self.continues = false;
    }

    fn line(&mut self, start: usize, end: usize, blank: &mut bool) {
        let spaces = self.src[start..end].bytes().take_while(|b| *b == b' ').count();
        let first = start + spaces;
        if first == end {
            *blank = true;
            return;
        }
        let row = self.row(first, end, spaces);
        if std::mem::take(blank) {
            self.out.blanks.push(first as u32);
        }
        if row.is_empty() {
            return;
        }
        let row_end = row[row.len() - 1].span.end as usize;
        let mut folded = false;
        if self.started && (self.continues || !self.open.is_empty()) {
            folded = spaces > self.levels[self.levels.len() - 1];
            if !folded && self.open.is_empty() {
                self.error(
                    codes::CONTINUATION_INDENT,
                    first,
                    row[0].span.end as usize,
                    "the previous line is incomplete; indent its continuation deeper than the statement",
                );
            }
        }
        if !folded {
            if self.started {
                self.end_logical_line();
            }
            self.indentation(spaces, first);
            self.started = true;
        }
        for token in row {
            self.track(&token);
            self.out.tokens.push(token);
        }
        self.line_end = row_end;
    }

    fn indentation(&mut self, spaces: usize, at: usize) {
        if spaces > self.levels[self.levels.len() - 1] {
            if !self.started {
                self.error(codes::INDENTED_START, at - spaces, at, "the first declaration must start at column one");
            }
            self.levels.push(spaces);
            self.layout(Tok::Indent, at);
            return;
        }
        while spaces < self.levels[self.levels.len() - 1] {
            self.levels.pop();
            self.layout(Tok::Dedent, at);
        }
        if spaces != self.levels[self.levels.len() - 1] {
            self.error(codes::BAD_DEDENT, at - spaces, at, "this indentation matches no enclosing suite");
            // Adopt the column so that one slip is reported once.
            self.levels.push(spaces);
            self.layout(Tok::Indent, at);
        }
    }

    fn track(&mut self, token: &Token) {
        self.continues = needs_more(&token.kind);
        match token.kind {
            Tok::Sym(c @ ('(' | '[')) => self.open.push((c, token.span)),
            Tok::Sym(c @ (')' | ']')) => {
                let opener = if c == ')' { '(' } else { '[' };
                // A mismatched closer is left to the parser, which knows what it expected.
                if self.open.last().is_some_and(|(o, _)| *o == opener) {
                    self.open.pop();
                }
            }
            Tok::Kw(Kw::For) => self.quantifiers += 1,
            // Domains contain no colon of their own, so colons pair with `for` innermost first.
            Tok::Sym(':') if self.quantifiers > 0 => {
                self.quantifiers -= 1;
                self.continues = true;
            }
            _ => {}
        }
    }

    /// Tokens of one physical line. A trailing comment goes to `out.comments`.
    fn row(&mut self, first: usize, end: usize, spaces: usize) -> Vec<Token> {
        let src = self.src;
        let bytes = src.as_bytes();
        let mut row: Vec<Token> = Vec::new();
        let mut pos = first;
        while pos < end {
            let start = pos;
            let kind = match bytes[pos] {
                b' ' => {
                    pos += 1;
                    continue;
                }
                b'\t' => {
                    while pos < end && bytes[pos] == b'\t' {
                        pos += 1;
                    }
                    self.error(codes::TAB, start, pos, "tabs are allowed only in comments and strings; use spaces");
                    continue;
                }
                b'#' => {
                    self.comment(start, end, row.last().map(|t| t.span.end), spaces);
                    break;
                }
                b'"' => {
                    let (value, after) = self.string(start, end);
                    pos = after;
                    Tok::Str(value)
                }
                b'0'..=b'9' => {
                    while pos < end && bytes[pos].is_ascii_digit() {
                        pos += 1;
                    }
                    Tok::Num(self.number(start, pos))
                }
                b'A'..=b'Z' | b'a'..=b'z' | b'_' => {
                    pos = name_end(bytes, pos, end);
                    let text = &src[start..pos];
                    Kw::from_text(text).map_or_else(|| Tok::Ident(text.to_string()), Tok::Kw)
                }
                c => {
                    let rest = &src[pos..end];
                    let (kind, len) = if rest.starts_with("::") {
                        (Tok::Annotation, 2)
                    } else if rest.starts_with(":=") {
                        (Tok::Define, 2)
                    } else if rest.starts_with("!=") {
                        (Tok::NotEq, 2)
                    } else if rest.starts_with("...") {
                        (Tok::Ellipsis, 3)
                    } else if b".:,()[]~!*=".contains(&c) {
                        (Tok::Sym(c as char), 1)
                    } else {
                        pos = self.invalid(start, end);
                        continue;
                    };
                    pos += len;
                    kind
                }
            };
            let span = self.span(start, pos);
            row.push(Token { kind, span });
        }
        row
    }

    fn invalid(&mut self, start: usize, end: usize) -> usize {
        let c = self.src[start..end].chars().next().unwrap_or(' ');
        let after = start + c.len_utf8();
        let mut diag = Diagnostic::error(
            codes::INVALID_CHARACTER,
            self.span(start, after),
            format!("unexpected character `{}`", c.escape_debug()),
        );
        if c == '-' {
            diag = diag.with_help("a hyphen may join two letters inside a name; there is no subtraction");
        }
        self.out.diagnostics.push(diag);
        after
    }

    fn comment(&mut self, start: usize, end: usize, after: Option<u32>, column: usize) {
        let raw = &self.src[start..end];
        if let Some(i) = raw.find('\r') {
            // Many viewers show a line break here, which would disguise a comment as source.
            self.error(codes::INVALID_CHARACTER, start + i, start + i + 1, "carriage return inside a comment");
        }
        let text = raw.trim_end().to_string();
        let depth = self.levels.iter().rposition(|l| *l <= column).unwrap_or(0);
        let span = self.span(start, start + text.len());
        self.out.comments.push(Comment { text, span, after, depth });
    }

    fn number(&mut self, start: usize, end: usize) -> u64 {
        let text = &self.src[start..end];
        if text.starts_with('0') {
            let message = if text.len() == 1 { "line numbers start at 1" } else { "a number has no leading zeros" };
            self.error(codes::INVALID_NUMBER, start, end, message);
            return 1;
        }
        text.parse().unwrap_or_else(|_| {
            self.error(codes::INVALID_NUMBER, start, end, "number is too large");
            1
        })
    }

    /// Decode the literal opening at `start`; returns its value and the offset after it.
    fn string(&mut self, start: usize, end: usize) -> (String, usize) {
        let src = self.src;
        let mut value = String::new();
        let mut pos = start + 1;
        while let Some(c) = src[pos..end].chars().next() {
            let at = pos;
            pos += c.len_utf8();
            match c {
                '"' => return (value, pos),
                '\\' => match escape(&src[pos..end]) {
                    Ok((decoded, len)) => {
                        value.push(decoded);
                        pos += len;
                    }
                    Err(len) => {
                        pos += len;
                        self.error(codes::INVALID_STRING, at, pos, "invalid escape; strings use JSON escapes");
                    }
                },
                '\t' => value.push(c),
                c if (c as u32) < 0x20 => {
                    self.error(codes::INVALID_STRING, at, pos, "control characters must be escaped in strings");
                }
                c => value.push(c),
            }
        }
        self.error(codes::UNTERMINATED_STRING, start, end, "string is not closed before the end of the line");
        (value, end)
    }
}

/// `[A-Za-z_][A-Za-z0-9_]*`, extended by hyphens that sit between two letters.
fn name_end(bytes: &[u8], mut pos: usize, end: usize) -> usize {
    loop {
        while pos < end && (bytes[pos].is_ascii_alphanumeric() || bytes[pos] == b'_') {
            pos += 1;
        }
        let joins = pos + 1 < end
            && bytes[pos] == b'-'
            && bytes[pos - 1].is_ascii_alphabetic()
            && bytes[pos + 1].is_ascii_alphabetic();
        if !joins {
            return pos;
        }
        pos += 1;
    }
}

/// Decode what follows a backslash: the character and the bytes used, or the bytes to skip.
fn escape(rest: &str) -> Result<(char, usize), usize> {
    let Some(c) = rest.chars().next() else { return Err(0) };
    let simple = match c {
        '"' | '\\' | '/' => c,
        'b' => '\u{8}',
        'f' => '\u{c}',
        'n' => '\n',
        'r' => '\r',
        't' => '\t',
        'u' => {
            let high = hex4(&rest[1..]).ok_or(1usize)?;
            if let Some(c) = char::from_u32(high) {
                return Ok((c, 5));
            }
            // Only surrogates get here. A pair encodes one character; a lone half is no text.
            let low = rest[5..].strip_prefix("\\u").and_then(hex4).ok_or(5usize)?;
            if high >= 0xdc00 || !(0xdc00..0xe000).contains(&low) {
                return Err(5);
            }
            let c = 0x10000 + ((high - 0xd800) << 10) + (low - 0xdc00);
            return char::from_u32(c).map(|c| (c, 11)).ok_or(5);
        }
        other => return Err(other.len_utf8()),
    };
    Ok((simple, 1))
}

fn hex4(text: &str) -> Option<u32> {
    let digits = text.get(..4)?;
    if !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    u32::from_str_radix(digits, 16).ok()
}
