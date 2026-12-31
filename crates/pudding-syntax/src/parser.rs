//! Recursive-descent parser. One function per grammar production, named after it.
//!
//! A failed item pushes its diagnostic and returns `Err(Failed)`. The enclosing suite then skips
//! the rest of that item, with any lines indented below it, and goes on with the next sibling.

use crate::ast::*;
use crate::codes;
use crate::lexer::lex;
use crate::token::{Kw, Tok, Token};
use pudding_util::{Diagnostic, FileId, Span};

#[derive(Clone, Debug)]
pub struct ParseResult {
    /// Present exactly when `diagnostics` contains no error.
    pub ast: Option<File>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Parse one source file. Lexical and layout errors are reported alone, without parsing.
pub fn parse(src: &str, file: FileId) -> ParseResult {
    let lexed = lex(src, file);
    if !lexed.diagnostics.is_empty() {
        return ParseResult { ast: None, diagnostics: lexed.diagnostics };
    }
    let mut parser = Parser {
        tokens: lexed.tokens,
        pos: 0,
        last: Span::new(file, 0, 0),
        depth: 0,
        in_filter: false,
        diagnostics: Vec::new(),
    };
    let decls = parser.file();
    let ast = parser.diagnostics.is_empty().then(|| File {
        decls,
        comments: lexed.comments,
        blanks: lexed.blanks,
        span: Span::new(file, 0, src.len()),
    });
    ParseResult { ast, diagnostics: parser.diagnostics }
}

/// Bound on nested formulas and suites, so that hostile input cannot exhaust the stack.
/// A parenthesis counts twice.
const MAX_DEPTH: usize = 200;

struct Failed;
type Res<T> = Result<T, Failed>;

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    /// Span of the last consumed token that is not layout.
    last: Span,
    depth: usize,
    /// Directly inside a return clause, where a bare `if` starts the case.
    in_filter: bool,
    diagnostics: Vec<Diagnostic>,
}

/// A term that is still usable as a selector on either side of `invokes`.
enum Operand {
    Pattern(Pattern),
    Expr(Expr),
}

/// A line in the suite of an action inventory.
enum Row {
    Pass(Span, Vec<Note>),
    Entry(ActionEntry),
}

impl Parser {
    // ---- Token access ----

    fn tok(&self) -> &Tok {
        &self.tokens[self.pos].kind
    }
    fn peek(&self, n: usize) -> &Tok {
        &self.tokens[(self.pos + n).min(self.tokens.len() - 1)].kind
    }
    fn here(&self) -> Span {
        self.tokens[self.pos].span
    }
    fn kw(&self) -> Option<Kw> {
        match self.tok() {
            Tok::Kw(k) => Some(*k),
            _ => None,
        }
    }
    fn at(&self, kw: Kw) -> bool {
        self.kw() == Some(kw)
    }
    fn at_sym(&self, c: char) -> bool {
        *self.tok() == Tok::Sym(c)
    }
    fn bump(&mut self) {
        if !self.tok().is_layout() {
            self.last = self.here();
        }
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
    }
    fn eat(&mut self, kw: Kw) -> bool {
        let found = self.at(kw);
        if found {
            self.bump();
        }
        found
    }
    fn eat_sym(&mut self, c: char) -> bool {
        let found = self.at_sym(c);
        if found {
            self.bump();
        }
        found
    }
    fn since(&self, start: Span) -> Span {
        start.to(self.last)
    }

    // ---- Errors ----

    fn push(&mut self, diagnostic: Diagnostic) -> Failed {
        self.diagnostics.push(diagnostic);
        Failed
    }
    fn error(&mut self, code: &'static str, message: impl Into<String>) -> Failed {
        let span = self.here();
        self.push(Diagnostic::error(code, span, message))
    }
    fn expected(&mut self, what: &str) -> Failed {
        let message = format!("expected {what}, found {}", self.tok().describe());
        self.error(codes::UNEXPECTED_TOKEN, message)
    }
    fn final_only_on_entities(&mut self) -> Failed {
        let message = "only a concrete entity can be `final`: write `final entity` or `final finite entity`";
        self.error(codes::UNEXPECTED_TOKEN, message.to_string())
    }
    fn expect(&mut self, kw: Kw) -> Res<()> {
        if self.eat(kw) {
            return Ok(());
        }
        Err(self.expected(&format!("`{}`", kw.as_str())))
    }
    fn expect_sym(&mut self, c: char) -> Res<()> {
        if self.eat_sym(c) {
            return Ok(());
        }
        Err(self.expected(&format!("`{c}`")))
    }
    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        if self.depth >= MAX_DEPTH {
            return Err(self.error(codes::TOO_DEEP, "nested too deeply"));
        }
        self.depth += 1;
        let result = f(self);
        self.depth -= 1;
        result
    }

    // ---- Suites and recovery ----

    /// Skip the rest of a failed item, including everything indented below it.
    fn skip_item(&mut self) {
        while !self.tok().is_layout() {
            self.bump();
        }
        if *self.tok() == Tok::Newline {
            self.bump();
        }
        self.skip_block();
    }
    /// Skip a balanced `IN … OUT` block, if one starts here.
    fn skip_block(&mut self) {
        let mut depth = 0usize;
        loop {
            match self.tok() {
                Tok::Indent => depth += 1,
                Tok::Dedent if depth > 0 => depth -= 1,
                Tok::Eof => return,
                _ if depth == 0 => return,
                _ => {}
            }
            self.bump();
            if depth == 0 {
                return;
            }
        }
    }

    fn file(&mut self) -> Vec<Decl> {
        let mut decls = Vec::new();
        while *self.tok() != Tok::Eof {
            if *self.tok() == Tok::Annotation {
                self.error(codes::MISPLACED_ANNOTATION, "this annotation has no declaration to attach to");
                self.skip_item();
                continue;
            }
            let before = self.pos;
            match self.decl() {
                Ok(decl) => decls.push(decl),
                Err(Failed) => self.skip_item(),
            }
            if self.pos == before {
                self.bump();
            }
        }
        self.pass_alone(&decls, |d| (d.kind == DeclKind::Pass, d.span));
        decls
    }

    /// `":" NL IN item { item } { note } OUT`
    fn suite<T>(&mut self, item: fn(&mut Self) -> Res<T>) -> Res<(Vec<T>, Vec<Note>)> {
        self.expect_sym(':')?;
        if *self.tok() != Tok::Newline {
            let message = format!("expected a new line after the header's `:`, found {}", self.tok().describe());
            return Err(self.error(codes::EXPECTED_SUITE, message));
        }
        self.bump();
        let mut items = Vec::new();
        let mut notes = Vec::new();
        if *self.tok() != Tok::Indent {
            let span = self.last;
            self.push(
                Diagnostic::error(codes::EXPECTED_SUITE, span, "this header needs an indented suite")
                    .with_help("write `pass` for an empty suite"),
            );
            return Ok((items, notes));
        }
        if self.depth >= MAX_DEPTH {
            self.error(codes::TOO_DEEP, "nested too deeply");
            self.skip_block();
            return Ok((items, notes));
        }
        self.depth += 1;
        self.bump();
        let mut failed = false;
        let mut misplaced = false;
        while !matches!(self.tok(), Tok::Dedent | Tok::Eof) {
            if *self.tok() == Tok::Annotation {
                if items.is_empty() && !failed {
                    let help = "write `pass` before annotations in an otherwise empty suite";
                    let span = self.here();
                    self.push(
                        Diagnostic::error(codes::EXPECTED_SUITE, span, "a suite cannot start with an annotation")
                            .with_help(help),
                    );
                    failed = true;
                }
                match self.note() {
                    Ok(note) => notes.push(note),
                    Err(Failed) => self.skip_item(),
                }
                continue;
            }
            if let (Some(note), false) = (notes.last(), misplaced) {
                misplaced = true;
                let diagnostic = Diagnostic::error(
                    codes::MISPLACED_ANNOTATION,
                    note.span,
                    "an annotation at this level belongs to the header and must come last in the suite",
                )
                .with_help("indent it one level deeper to attach it to the statement above");
                self.push(diagnostic);
            }
            match item(self) {
                Ok(item) => items.push(item),
                Err(Failed) => {
                    failed = true;
                    self.skip_item();
                }
            }
        }
        self.bump();
        self.depth -= 1;
        Ok((items, notes))
    }

    /// `NL [ IN note { note } OUT ]`
    fn end(&mut self) -> Res<Vec<Note>> {
        let mut notes = Vec::new();
        if *self.tok() != Tok::Newline {
            return Err(self.trailing());
        }
        self.bump();
        if *self.tok() != Tok::Indent {
            return Ok(notes);
        }
        if *self.peek(1) != Tok::Annotation {
            self.error(codes::UNEXPECTED_INDENT, "unexpected indentation; the statement above takes no suite");
            self.skip_block();
            return Ok(notes);
        }
        self.bump();
        while !matches!(self.tok(), Tok::Dedent | Tok::Eof) {
            if *self.tok() != Tok::Annotation {
                self.error(codes::UNEXPECTED_INDENT, "only annotations can be indented below a statement");
                self.skip_item();
                continue;
            }
            match self.note() {
                Ok(note) => notes.push(note),
                Err(Failed) => self.skip_item(),
            }
        }
        self.bump();
        Ok(notes)
    }

    /// Something follows a complete statement on its line. Name the likely cause.
    fn trailing(&mut self) -> Failed {
        let span = self.here();
        match self.tok() {
            Tok::Sym('=') | Tok::NotEq | Tok::Kw(Kw::Contains | Kw::Before | Kw::After) => {
                let message = format!("{} cannot follow a complete comparison or observation", self.tok().describe());
                self.push(
                    Diagnostic::error(codes::CHAINED_OPERATOR, span, message)
                        .with_help("add parentheses to say what it applies to"),
                )
            }
            Tok::Kw(Kw::Invokes) => self.invokes_operand(None),
            _ => self.expected("the end of the line"),
        }
    }

    fn pass_alone<T>(&mut self, items: &[T], is_pass: fn(&T) -> (bool, Span)) {
        if items.len() > 1 {
            if let Some((_, span)) = items.iter().map(is_pass).find(|(pass, _)| *pass) {
                self.push(Diagnostic::error(
                    codes::PASS_NOT_ALONE,
                    span,
                    "`pass` stands alone in an otherwise empty suite",
                ));
            }
        }
    }

    // ---- Annotations ----

    fn note(&mut self) -> Res<Note> {
        let start = self.here();
        self.bump();
        let kind = match self.kw() {
            Some(Kw::Assumption) => {
                self.bump();
                NoteKind::Assumption(self.string("a reason in quotes")?)
            }
            Some(Kw::Evidence) => {
                self.bump();
                let exhaustive = self.eat(Kw::Exhaustive);
                NoteKind::Evidence { exhaustive, check: self.check()? }
            }
            Some(Kw::Requires) => {
                self.bump();
                self.expect(Kw::Evidence)?;
                let mut checks = vec![self.check()?];
                while self.eat(Kw::Or) {
                    checks.push(self.check()?);
                }
                NoteKind::RequiresEvidence(checks)
            }
            _ => {
                let message = format!("unknown annotation {}", self.tok().describe());
                let span = self.here();
                return Err(self.push(
                    Diagnostic::error(codes::UNKNOWN_ANNOTATION, span, message)
                        .with_help("use `:: assumption`, `:: evidence` or `:: requires evidence`"),
                ));
            }
        };
        let span = self.since(start);
        if *self.tok() != Tok::Newline {
            return Err(self.expected("the end of the line"));
        }
        self.bump();
        if *self.tok() == Tok::Indent {
            self.error(codes::UNEXPECTED_INDENT, "nothing can be indented below an annotation");
            self.skip_block();
        }
        Ok(Note { kind, span })
    }

    fn check(&mut self) -> Res<Check> {
        let start = self.here();
        let Some(kind) = self.kw().and_then(CheckKind::from_kw) else {
            return Err(self.expected("`shell` or `citation`"));
        };
        self.bump();
        self.expect_sym('(')?;
        let args = self.list(Self::value)?;
        self.expect_sym(')')?;
        Ok(Check { kind, args, span: self.since(start) })
    }

    fn value(&mut self) -> Res<Value> {
        let span = self.here();
        let kind = match self.tok() {
            Tok::Str(s) => ValueKind::String(s.clone()),
            Tok::Num(n) => ValueKind::Number(*n),
            Tok::Sym('*') => ValueKind::Any,
            Tok::Ellipsis => ValueKind::Rest,
            _ => return Err(self.expected("a string, a line number, `*` or `...`")),
        };
        self.bump();
        Ok(Value { kind, span })
    }

    fn string(&mut self, what: &str) -> Res<StringLit> {
        let span = self.here();
        let Tok::Str(value) = self.tok() else { return Err(self.expected(what)) };
        let value = value.clone();
        self.bump();
        Ok(StringLit { value, span })
    }

    // ---- Names and types ----

    /// `x { "," x }`
    fn list<T>(&mut self, item: fn(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        let mut items = vec![item(self)?];
        while self.eat_sym(',') {
            items.push(item(self)?);
        }
        Ok(items)
    }

    /// `"(" [ x { "," x } ] ")"`. Parentheses end the reach of a return filter.
    fn parens<T>(&mut self, item: fn(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        self.expect_sym('(')?;
        if self.eat_sym(')') {
            return Ok(Vec::new());
        }
        self.enclosed(|p| p.list(item))
    }
    fn enclosed<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let outer = std::mem::replace(&mut self.in_filter, false);
        let result = f(self);
        self.in_filter = outer;
        let value = result?;
        if !self.at_sym(')') {
            return Err(match self.tok() {
                Tok::Sym('=') | Tok::NotEq | Tok::Kw(Kw::Contains | Kw::Before | Kw::After | Kw::Invokes) => {
                    self.trailing()
                }
                _ => self.expected("`)`"),
            });
        }
        self.bump();
        Ok(value)
    }

    fn ident(&mut self) -> Res<Ident> {
        let span = self.here();
        match self.tok() {
            Tok::Ident(text) => {
                let text = text.clone();
                self.bump();
                Ok(Ident { text, span })
            }
            Tok::Kw(k) => {
                let message = format!("`{}` is a reserved word and cannot be used as a name", k.as_str());
                Err(self.error(codes::RESERVED_WORD, message))
            }
            _ => Err(self.expected("a name")),
        }
    }
    fn name(&mut self) -> Res<Name> {
        let start = self.here();
        let mutable = self.eat_sym('~');
        let text = self.ident()?.text;
        Ok(Name { mutable, text, span: self.since(start) })
    }
    fn path(&mut self) -> Res<Path> {
        let start = self.here();
        let mut segments = vec![self.ident()?];
        while self.eat_sym('.') {
            segments.push(self.ident()?);
        }
        Ok(Path { segments, span: self.since(start) })
    }
    fn element(&mut self) -> Res<Element> {
        let start = self.here();
        let kind = if self.eat(Kw::Bool) { ElementKind::Bool } else { ElementKind::Path(self.path()?) };
        Ok(Element { kind, span: self.since(start) })
    }
    fn ty(&mut self) -> Res<Type> {
        let start = self.here();
        let kind = if self.eat(Kw::Set) {
            self.expect_sym('[')?;
            if self.at(Kw::Set) {
                return Err(self.expected("an element type (sets do not nest)"));
            }
            let element = self.element()?;
            self.expect_sym(']')?;
            TypeKind::Set(element)
        } else {
            TypeKind::Element(self.element()?)
        };
        Ok(Type { kind, span: self.since(start) })
    }
    fn param(&mut self) -> Res<Param> {
        let start = self.here();
        let kind = if self.eat(Kw::SelfKw) {
            ParamKind::Receiver
        } else {
            let name = self.ident()?;
            self.expect_sym(':')?;
            ParamKind::Typed { name, ty: self.ty()? }
        };
        Ok(Param { kind, span: self.since(start) })
    }
    fn binder(&mut self) -> Res<Binder> {
        let start = self.here();
        let element = self.element()?;
        self.expect_sym('(')?;
        let name = self.ident()?;
        self.expect_sym(')')?;
        Ok(Binder { element, name, span: self.since(start) })
    }

    // ---- Declarations ----

    fn access(&mut self) -> Option<Access> {
        let span = self.here();
        let kind = self.kw().and_then(AccessKind::from_kw)?;
        self.bump();
        Some(Access { kind, span })
    }
    fn no_access(&mut self, access: &Option<Access>, what: &str) {
        if let Some(a) = access {
            let message = format!("`{}` does not apply to {what}", a.kind.keyword());
            self.push(Diagnostic::error(codes::ACCESS_NOT_ALLOWED, a.span, message));
        }
    }

    /// A fact has no boundary (D72). What the modifier was meant to do has to be said in another way, and
    /// only the author knows which.
    fn no_fact_access(&mut self, access: &Option<Access>) {
        let Some(a) = access else { return };
        let word = a.kind.keyword();
        self.push(
            Diagnostic::error(
                codes::FACT_ACCESS,
                a.span,
                format!("`{word}` does not apply to an attribute: it states a fact, and facts have no access control"),
            )
            .with_help(
                "remove the modifier. If it kept others from changing the fact, nothing is lost: only actions of its \
                 owner change it. If it protected a way to learn the fact, make that way a `private` or `guarded` action",
            ),
        );
    }

    fn body(&mut self) -> Res<(Vec<Decl>, Vec<Note>)> {
        let (decls, notes) = self.suite(Self::decl)?;
        self.pass_alone(&decls, |d| (d.kind == DeclKind::Pass, d.span));
        Ok((decls, notes))
    }

    fn decl(&mut self) -> Res<Decl> {
        let start = self.here();
        let access = self.access();
        let after_access = self.kw();
        // `header` is taken when the first logical line ends, before suite or annotations.
        let mut header = None;
        let (kind, notes) = match after_access {
            Some(Kw::Requires) if *self.peek(1) == Tok::Kw(Kw::Implementation) => {
                self.no_access(&access, "a role demand");
                self.bump();
                self.bump();
                let role = self.path()?;
                (DeclKind::RequiresImplementation(role), self.end_header(start, &mut header)?)
            }
            Some(Kw::Requires | Kw::Ensures) => {
                let claim = self.claim(start, access)?;
                (DeclKind::Claim(claim), self.end_header(start, &mut header)?)
            }
            None if self.at_assumes() => {
                let claim = self.claim(start, access)?;
                (DeclKind::Claim(claim), self.end_header(start, &mut header)?)
            }
            None if self.at_word("selects") && *self.peek(1) == Tok::Kw(Kw::Implementation) => {
                self.no_access(&access, "a role binding");
                (self.selection()?, self.end_header(start, &mut header)?)
            }
            Some(Kw::Imports) => {
                self.no_access(&access, "an import");
                self.bump();
                let path = self.path()?;
                let alias = if !self.eat(Kw::As) {
                    ImportAlias::None
                } else if self.eat_sym('*') {
                    ImportAlias::All
                } else {
                    ImportAlias::Name(self.ident()?)
                };
                let import = Import { path, alias, span: self.since(start) };
                (DeclKind::Import(import), self.end_header(start, &mut header)?)
            }
            Some(Kw::Permits | Kw::Blocks) => {
                self.no_access(&access, "a policy");
                let (policy, notes) = self.policy(&mut header)?;
                (DeclKind::Policy(policy), notes)
            }
            Some(Kw::Includes) => {
                self.no_access(&access, "an inclusion");
                self.bump();
                let path = self.path()?;
                (DeclKind::Includes(path), self.end_header(start, &mut header)?)
            }
            Some(Kw::Uses) => {
                self.no_access(&access, "a role binding");
                self.bump();
                let implementation = self.path()?;
                self.expect(Kw::As)?;
                let role = self.path()?;
                (DeclKind::Uses { implementation, role }, self.end_header(start, &mut header)?)
            }
            Some(Kw::Closes) => {
                self.no_access(&access, "an inventory");
                self.bump();
                let inventory = self.inventory()?;
                (DeclKind::Closes(inventory), self.end_header(start, &mut header)?)
            }
            Some(Kw::Closed) if *self.peek(1) == Tok::Kw(Kw::Enum) => {
                self.bump();
                self.bump();
                let name = self.ident()?;
                self.expect_sym(':')?;
                let variants = self.list(Self::ident)?;
                let decl = EnumDecl { access, name, variants, span: self.since(start) };
                (DeclKind::Enum(decl), self.end_header(start, &mut header)?)
            }
            Some(Kw::Closed) => {
                self.no_access(&access, "an inventory");
                self.closed(start, &mut header)?
            }
            Some(Kw::Checks) => {
                self.no_access(&access, "a dependency check");
                self.bump();
                let claim = self.path()?;
                self.expect(Kw::Without)?;
                let without = self.path()?;
                (DeclKind::Checks { claim, without }, self.end_header(start, &mut header)?)
            }
            Some(Kw::Pass) => {
                self.no_access(&access, "`pass`");
                self.bump();
                (DeclKind::Pass, self.end_header(start, &mut header)?)
            }
            Some(Kw::Effect) => {
                self.bump();
                let name = self.ident()?;
                let params = self.parens(Self::param)?;
                let (body, notes) = self.optional_suite(start, &mut header, Self::body)?;
                (DeclKind::Effect(Effect { access, name, params, body, span: self.since(start) }), notes)
            }
            Some(Kw::Given) => {
                let given = self.given(start, access)?;
                (DeclKind::Given(given), self.end_header(start, &mut header)?)
            }
            Some(
                Kw::Abstract
                | Kw::Override
                | Kw::Static
                | Kw::Final
                | Kw::Finite
                | Kw::Model
                | Kw::Entity
                | Kw::State
                | Kw::Attribute
                | Kw::Action,
            ) => self.modified(start, access, &mut header)?,
            None if self.at_word("method") => self.modified(start, access, &mut header)?,
            _ => return Err(self.unknown("a declaration")),
        };
        let span = self.since(start);
        Ok(Decl { kind, notes, header: header.unwrap_or(span), span })
    }

    fn unknown(&mut self, what: &str) -> Failed {
        let message = format!("expected {what}, found {}", self.tok().describe());
        self.error(codes::UNKNOWN_STATEMENT, message)
    }

    fn end_header(&mut self, start: Span, header: &mut Option<Span>) -> Res<Vec<Note>> {
        *header = Some(self.since(start));
        self.end()
    }

    /// Parse a suite, recording the header up to and including its colon.
    fn header_suite<T>(
        &mut self,
        start: Span,
        header: &mut Option<Span>,
        suite: impl FnOnce(&mut Self) -> Res<T>,
    ) -> Res<T> {
        if !self.at_sym(':') {
            return Err(match self.tok() {
                Tok::Sym('=') | Tok::NotEq | Tok::Kw(Kw::Contains | Kw::Before | Kw::After | Kw::Invokes) => {
                    self.trailing()
                }
                _ => self.expected("`:` and an indented suite"),
            });
        }
        *header = Some(start.to(self.here()));
        suite(self)
    }

    #[allow(clippy::type_complexity)]
    fn optional_suite<T>(
        &mut self,
        start: Span,
        header: &mut Option<Span>,
        suite: fn(&mut Self) -> Res<(Vec<T>, Vec<Note>)>,
    ) -> Res<(Option<Vec<T>>, Vec<Note>)> {
        if self.at_sym(':') {
            let (body, notes) = self.header_suite(start, header, suite)?;
            return Ok((Some(body), notes));
        }
        Ok((None, self.end_header(start, header)?))
    }

    /// Declarations that accept `abstract`, `final`, `finite`, `override` or `static` before the keyword.
    fn modified(
        &mut self,
        start: Span,
        access: Option<Access>,
        header: &mut Option<Span>,
    ) -> Res<(DeclKind, Vec<Note>)> {
        let is_final = self.eat(Kw::Final);
        if is_final && !self.at(Kw::Finite) && !self.at(Kw::Entity) {
            return Err(self.final_only_on_entities());
        }
        let is_abstract = self.eat(Kw::Abstract);
        if is_abstract && self.at(Kw::Final) {
            return Err(self.final_only_on_entities());
        }
        if self.eat(Kw::Model) {
            let name = self.ident()?;
            let (body, notes) = self.header_suite(start, header, Self::body)?;
            return Ok((DeclKind::Model(Model { access, is_abstract, name, body, span: self.since(start) }), notes));
        }
        if self.at(Kw::State) {
            self.no_access(&access, "a state");
            self.bump();
            let name = self.name()?;
            let params = self.parens(Self::param)?;
            let filter = if self.eat(Kw::Where) { Some(self.expr()?) } else { None };
            let (body, notes) = self.header_suite(start, header, Self::body)?;
            let state = State { is_abstract, name, params, filter, body, span: self.since(start) };
            return Ok((DeclKind::State(state), notes));
        }
        if self.at(Kw::Finite) || self.at(Kw::Entity) {
            let is_finite = self.eat(Kw::Finite);
            self.expect(Kw::Entity)?;
            let name = self.ident()?;
            let mut parent = None;
            if self.eat_sym('(') {
                parent = Some(self.path()?);
                self.expect_sym(')')?;
            }
            let (body, notes) = self.header_suite(start, header, Self::body)?;
            let entity =
                Entity { access, is_abstract, is_final, is_finite, name, parent, body, span: self.since(start) };
            return Ok((DeclKind::Entity(entity), notes));
        }
        let is_override = !is_abstract && self.eat(Kw::Override);
        let is_static = self.eat(Kw::Static);
        if !is_override && self.at(Kw::Attribute) {
            self.no_fact_access(&access);
            let attribute = self.attribute(start, is_abstract, is_static)?;
            return Ok((DeclKind::Attribute(attribute), self.end_header(start, header)?));
        }
        if !self.eat_action() {
            return Err(self.expected(match (is_abstract, is_override, is_static) {
                (true, _, false) => "`model`, `entity`, `finite entity`, `state`, `attribute` or `action`",
                (_, true, _) => "`action`",
                _ => "`attribute` or `action`",
            }));
        }
        let name = self.ident()?;
        let params = self.parens(Self::param)?;
        let returns = if self.eat(Kw::Returns) { Some(self.ty()?) } else { None };
        let (body, notes) = self.optional_suite(start, header, Self::clauses)?;
        let span = self.since(start);
        Ok((
            DeclKind::Method(Method { access, is_abstract, is_override, is_static, name, params, returns, body, span }),
            notes,
        ))
    }

    fn attribute(&mut self, start: Span, mut is_abstract: bool, mut is_static: bool) -> Res<Attribute> {
        self.bump();
        let misplaced = self.here();
        while self.at(Kw::Abstract) || self.at(Kw::Static) {
            is_abstract |= self.at(Kw::Abstract);
            is_static |= self.at(Kw::Static);
            self.bump();
        }
        if self.here() != misplaced {
            let modifiers = match (is_abstract, is_static) {
                (true, true) => "abstract static",
                (true, false) => "abstract",
                _ => "static",
            };
            let span = self.since(misplaced);
            self.push(
                Diagnostic::error(codes::ATTRIBUTE_MODIFIERS, span, "modifiers stand before `attribute`")
                    .with_help(format!("write `{modifiers} attribute …`")),
            );
        }
        let name = self.name()?;
        let params = self.parens(Self::param)?;
        let definition = if *self.tok() != Tok::Define {
            None
        } else {
            self.bump();
            Some(if self.eat(Kw::Opaque) {
                Definition::Opaque(self.string("a description in quotes")?)
            } else {
                Definition::Derived(self.expr()?)
            })
        };
        Ok(Attribute { is_abstract, is_static, name, params, definition, span: self.since(start) })
    }

    fn given(&mut self, start: Span, access: Option<Access>) -> Res<Given> {
        self.bump();
        let is_static = self.eat(Kw::Static);
        let name = self.name()?;
        self.expect_sym(':')?;
        let singular = if self.eat(Kw::Some) {
            self.expect(Kw::Unique)?;
            true
        } else if self.eat(Kw::All) {
            false
        } else {
            return Err(self.expected("`some unique` or `all`"));
        };
        let binder = self.binder()?;
        let filter = if self.eat(Kw::Where) { Some(self.expr()?) } else { None };
        Ok(Given { access, is_static, name, singular, binder, filter, span: self.since(start) })
    }

    // ---- Retired spellings ----
    //
    // Their words are ordinary names now, so each is recognized only where no name can stand. The parser
    // then goes on as if the present spelling had been written, and reports every use.

    fn at_word(&self, word: &str) -> bool {
        matches!(self.tok(), Tok::Ident(s) if s == word)
    }

    /// The keyword `action`, or `method` in its place.
    fn eat_action(&mut self) -> bool {
        if self.at_word("method") {
            let span = self.here();
            self.push(
                Diagnostic::error(codes::METHOD_RETIRED, span, "`method` is now spelled `action`")
                    .with_help("write `action`; `tools/migrate_syntax.py` rewrites whole files"),
            );
            self.bump();
            return true;
        }
        self.eat(Kw::Action)
    }

    /// `selects implementation role = implementation`, read as `uses implementation as role`.
    fn selection(&mut self) -> Res<DeclKind> {
        let start = self.here();
        self.bump();
        self.bump();
        let role = self.path()?;
        self.expect_sym('=')?;
        let implementation = self.path()?;
        let span = self.since(start);
        self.push(
            Diagnostic::error(
                codes::SELECTS_RETIRED,
                span,
                "a role is bound with `uses`, not `selects implementation`",
            )
            .with_help(format!("write `uses {implementation} as {role}`")),
        );
        Ok(DeclKind::Uses { implementation, role })
    }

    /// `sometime` where a formula follows it. A call `sometime(x)` counts too: it cannot be told from the
    /// old operator, and reading it as a call would report an unknown name.
    fn at_sometime(&self) -> bool {
        if !self.at_word("sometime") {
            return false;
        }
        match self.peek(1) {
            Tok::Ident(_) | Tok::Sym('(' | '!' | '~' | '*') => true,
            Tok::Kw(k) => {
                Observer::from_kw(*k).is_some()
                    || Temporal::from_kw(*k).is_some()
                    || matches!(
                        k,
                        Kw::SelfKw | Kw::Result | Kw::True | Kw::False | Kw::First | Kw::Generated | Kw::For | Kw::Some
                    )
            }
            // The old word left its line incomplete, so the formula could stand on the next.
            Tok::Newline => *self.peek(2) == Tok::Indent && *self.peek(3) != Tok::Annotation,
            _ => false,
        }
    }

    /// `assumes` is an ordinary identifier, but no statement can start with `assumes x`.
    fn at_assumes(&self) -> bool {
        matches!(self.tok(), Tok::Ident(s) if s == "assumes")
            && !match self.peek(1) {
                Tok::Sym('.') => true,
                Tok::Kw(k) => Verb::from_kw(*k).is_some(),
                Tok::Ident(s) => s == "reads" || s == "writes",
                _ => false,
            }
    }

    fn claim(&mut self, start: Span, access: Option<Access>) -> Res<Claim> {
        let kind = match self.kw().and_then(ClaimKind::from_kw) {
            Some(kind) => kind,
            None => {
                let span = self.here();
                self.push(Diagnostic::error(codes::ASSUMES_RETIRED, span, "`assumes` is not part of Pudding v0.1").with_help(
                    "write `ensures …` and record the external reliance on an indented line below it: `:: assumption \"reason\"`",
                ));
                ClaimKind::Ensures
            }
        };
        self.bump();
        let is_static = self.eat(Kw::Static);
        let named = match self.tok() {
            Tok::Sym('~') => *self.peek(2) == Tok::Define,
            _ => *self.peek(1) == Tok::Define,
        };
        let name = if named {
            let name = self.name()?;
            self.bump();
            Some(name)
        } else if is_static {
            return Err(self.expected("a name and `:=` after `static`"));
        } else {
            None
        };
        let formula = self.expr()?;
        Ok(Claim { access, kind, is_static, name, formula, span: self.since(start) })
    }

    fn inventory(&mut self) -> Res<Inventory> {
        let start = self.here();
        let kind = if self.eat_action() {
            self.expect_sym('*')?;
            InventoryKind::Methods
        } else if self.eat(Kw::Entity) {
            self.expect_sym('*')?;
            self.expect_sym('(')?;
            let parent = self.path()?;
            self.expect_sym(')')?;
            InventoryKind::Descendants(parent)
        } else {
            return Err(self.expected("`action *` or `entity *(…)`"));
        };
        Ok(Inventory { kind, span: self.since(start) })
    }

    fn closed(&mut self, start: Span, header: &mut Option<Span>) -> Res<(DeclKind, Vec<Note>)> {
        self.bump();
        if !self.at_sym('*') {
            if !self.at(Kw::Action) && !self.at_word("method") && !self.at(Kw::Entity) {
                return Err(self.expected("`enum`, `action *`, `entity *(…)` or `*` and a verb"));
            }
            let inventory = self.inventory()?;
            let (body, notes) = self.header_suite(start, header, Self::body)?;
            return Ok((DeclKind::ClosedMembers { inventory, body }, notes));
        }
        self.bump();
        let verb = self.inventory_verb()?;
        let target = self.inventory_target(verb)?;
        let (rows, notes) = self.header_suite(start, header, |p| p.suite(Self::entry))?;
        self.pass_alone(&rows, |r| match r {
            Row::Pass(span, _) => (true, *span),
            Row::Entry(e) => (false, e.span),
        });
        let mut entries = Vec::new();
        let mut pass_notes = Vec::new();
        for row in rows {
            match row {
                Row::Entry(entry) => entries.push(entry),
                Row::Pass(_, notes) => pass_notes = notes,
            }
        }
        let inventory = ActionInventory { verb, target, entries, pass_notes, span: self.since(start) };
        Ok((DeclKind::ClosedActions(inventory), notes))
    }

    fn entry(&mut self) -> Res<Row> {
        let start = self.here();
        if self.eat(Kw::Pass) {
            return Ok(Row::Pass(start, self.end()?));
        }
        if !self.at_pattern() {
            return Err(self.unknown("an inventory row such as `Owner.action changes Owner.~attribute()`"));
        }
        let actor = self.source()?;
        let verb = self.inventory_verb()?;
        if verb == Verb::Changes && actor.kind == PatternKind::Environment {
            let message = "`environment` changes no fact directly; it only invokes, creates and generates";
            self.push(
                Diagnostic::error(codes::ENVIRONMENT_POSITION, actor.span, message)
                    .with_help("list the action through which the change comes about, and let `environment` invoke it"),
            );
            return Err(Failed);
        }
        let target = self.inventory_target(verb)?;
        let header = self.since(start);
        let notes = self.end()?;
        Ok(Row::Entry(ActionEntry { actor, verb, target, notes, header, span: self.since(start) }))
    }

    fn inventory_verb(&mut self) -> Res<Verb> {
        if let Some(verb) = self.kw().and_then(Verb::from_kw) {
            self.bump();
            return Ok(verb);
        }
        let help = match self.fact_word() {
            Some("reads") => {
                "a model says what is true, not who looks it up. If a way to learn the fact matters, model it as an \
                 action and list its callers with `closed * invokes …`"
            }
            Some(_) => {
                "write `changes` if the list is complete for the actions that directly change the fact, in the header \
                 and in each row. A row that named an owner's trustee names the owner's action now"
            }
            None => return Err(self.expected("`changes`, `creates`, `invokes` or `generates`")),
        };
        let message = format!("`{}` is not part of Pudding v0.1", self.tok_text());
        let span = self.here();
        Err(self.push(Diagnostic::error(codes::FACT_VERB, span, message).with_help(help)))
    }

    /// What a policy is about. Facts have no access control (D72), so no verb for them is one.
    fn verb(&mut self) -> Res<Verb> {
        let help = match self.fact_word() {
            None => match self.kw().and_then(Verb::from_kw) {
                Some(verb) => {
                    self.bump();
                    return Ok(verb);
                }
                None => return Err(self.expected("`creates`, `invokes` or `generates`")),
            },
            Some("reads") => {
                "mentioning a fact takes no permission, so a `permits` can go. If a `blocks` protected a way to learn \
                 the fact, model that way as an action and block `invokes`"
            }
            Some(_) => {
                "an owner's facts change only through its own actions. Restrict who `invokes` these. To say that no \
                 other action changes the fact, use an inventory: `closed * changes Owner.~fact():`"
            }
        };
        let message = format!("`{}` is not an access verb: facts have no access control", self.tok_text());
        let span = self.here();
        Err(self.push(Diagnostic::error(codes::FACT_VERB, span, message).with_help(help)))
    }

    /// A verb about facts: `changes`, or one of those before D72. They are names otherwise.
    fn fact_word(&self) -> Option<&'static str> {
        match self.tok() {
            Tok::Ident(s) if s == "reads" => Some("reads"),
            Tok::Ident(s) if s == "writes" => Some("writes"),
            Tok::Kw(Kw::Changes) => Some("changes"),
            _ => None,
        }
    }
    fn tok_text(&self) -> &'static str {
        self.fact_word().unwrap_or_default()
    }

    /// A change is one of a fact, named with its arguments. The other verbs select more.
    fn inventory_target(&mut self, verb: Verb) -> Res<Pattern> {
        if verb != Verb::Changes {
            return self.pattern();
        }
        let start = self.here();
        let named = self.at_pattern() && !self.at_sym('*');
        let (target, args) = self.changed(named, "an inventory of changes names one `~` attribute or state")?;
        Ok(Pattern { kind: PatternKind::Ref { target, args: Some(args) }, span: self.since(start) })
    }

    /// The source of an act: a selector or `environment`.
    fn source(&mut self) -> Res<Pattern> {
        let span = self.here();
        if self.eat(Kw::Environment) {
            return Ok(Pattern { kind: PatternKind::Environment, span });
        }
        self.pattern()
    }

    // ---- Policy ----

    fn policy(&mut self, header: &mut Option<Span>) -> Res<(Policy, Vec<Note>)> {
        let start = self.here();
        let Some(kind) = self.kw().and_then(PolicyKind::from_kw) else {
            return Err(self.expected("`permits` or `blocks`"));
        };
        self.bump();
        if self.at_sym(':') {
            let (rules, notes) = self.header_suite(start, header, |p| {
                p.suite(|p| {
                    let mut rule = p.rule()?;
                    rule.notes = p.end()?;
                    rule.span = p.since(rule.span);
                    Ok(rule)
                })
            })?;
            return Ok((Policy { kind, grouped: true, rules, span: self.since(start) }, notes));
        }
        let rule = self.rule()?;
        let policy = Policy { kind, grouped: false, rules: vec![rule], span: self.since(start) };
        let notes = self.end_header(start, header)?;
        Ok((policy, notes))
    }

    fn rule(&mut self) -> Res<Rule> {
        let start = self.here();
        let tree = self.eat(Kw::Tree);
        let subject = if tree { Subject::Tree } else { Subject::Selector(self.selector(Self::source)?) };
        let verb = self.verb()?;
        let target = self.selector(Self::pattern)?;
        // The grammar gives `tree` rules no `at`.
        let at = if !tree && self.eat(Kw::At) { Some(self.reference(false)?) } else { None };
        let span = self.since(start);
        Ok(Rule { subject, verb, target, at, notes: Vec::new(), header: span, span })
    }

    fn selector(&mut self, one: fn(&mut Self) -> Res<Pattern>) -> Res<Selector> {
        let start = self.here();
        if !self.eat_sym('(') {
            let pattern = one(self)?;
            return Ok(Selector { pattern, except: Vec::new(), span: self.since(start) });
        }
        let pattern = one(self)?;
        self.expect(Kw::Except)?;
        let except = self.list(one)?;
        self.expect_sym(')')?;
        Ok(Selector { pattern, except, span: self.since(start) })
    }

    // ---- Action clauses ----

    fn clauses(&mut self) -> Res<(Vec<Clause>, Vec<Note>)> {
        let (clauses, notes) = self.suite(Self::clause)?;
        self.pass_alone(&clauses, |c| (c.kind == ClauseKind::Pass, c.span));
        Ok((clauses, notes))
    }

    fn clause(&mut self) -> Res<Clause> {
        let start = self.here();
        let access = self.access();
        let mut header = None;
        if access.is_some() && !self.at(Kw::Requires) && !self.at(Kw::Ensures) && !self.at_assumes() {
            self.no_access(&access, "an action clause");
        }
        let kind = match self.kw() {
            Some(Kw::Requires | Kw::Ensures) => ClauseKind::Claim(self.claim(start, access)?),
            None if self.at_assumes() => ClauseKind::Claim(self.claim(start, access)?),
            Some(Kw::Permits | Kw::Blocks) => {
                let (policy, notes) = self.policy(&mut header)?;
                let span = self.since(start);
                return Ok(Clause { kind: ClauseKind::Policy(policy), notes, header: header.unwrap_or(span), span });
            }
            Some(Kw::Pass) => {
                self.bump();
                ClauseKind::Pass
            }
            Some(Kw::Accepts) => {
                self.bump();
                self.expect(Kw::If)?;
                ClauseKind::AcceptsIf(self.expr()?)
            }
            Some(Kw::Rejects) => {
                self.bump();
                self.expect(Kw::If)?;
                ClauseKind::RejectsIf(self.expr()?)
            }
            Some(Kw::Returns) => ClauseKind::Returns(self.returns()?),
            Some(Kw::Changes) => {
                self.bump();
                if self.eat(Kw::Nothing) {
                    ClauseKind::Changes(Vec::new())
                } else if self.eat(Kw::Only) {
                    ClauseKind::Changes(self.list(Self::location)?)
                } else {
                    return Err(self.expected("`nothing` or `only`"));
                }
            }
            Some(kw @ (Kw::Invokes | Kw::Generates)) if *self.peek(1) == Tok::Kw(Kw::Only) => {
                self.bump();
                self.bump();
                let verb = if kw == Kw::Invokes { ContractVerb::Invokes } else { ContractVerb::Generates };
                let allowed = self.list(Self::pattern)?;
                let among = if self.eat(Kw::Among) { self.list(Self::pattern)? } else { Vec::new() };
                ClauseKind::Only { verb, allowed, among }
            }
            Some(kw @ (Kw::Invokes | Kw::Generates)) if self.only_while() => {
                self.bump();
                let verb = if kw == Kw::Invokes { ContractVerb::Invokes } else { ContractVerb::Generates };
                let pattern = self.pattern()?;
                self.expect(Kw::Only)?;
                self.expect(Kw::While)?;
                ClauseKind::OnlyWhile { verb, pattern, condition: self.expr()? }
            }
            Some(Kw::Binds | Kw::Invokes) => ClauseKind::Invokes(self.invocation()?),
            Some(Kw::Generates) => {
                self.bump();
                ClauseKind::Generates(self.arm()?)
            }
            Some(Kw::Never) => {
                self.bump();
                let Some(verb) = self.kw().and_then(ContractVerb::from_kw) else {
                    return Err(self.expected("`invokes` or `generates`"));
                };
                self.bump();
                ClauseKind::Never { verb, patterns: self.list(Self::pattern)? }
            }
            _ => return Err(self.unknown("an action clause")),
        };
        if matches!(kind, ClauseKind::Invokes(_) | ClauseKind::Generates(_)) && self.at(Kw::Only) {
            let message =
                "`only while` is a clause of its own about every matching attempt, not a condition of this one";
            let help = "write the requirement, and beside it `invokes pattern only while …` or `generates pattern only while …`";
            let diagnostic = Diagnostic::error(codes::UNEXPECTED_TOKEN, self.here(), message).with_help(help);
            return Err(self.push(diagnostic));
        }
        let notes = self.end_header(start, &mut header)?;
        let span = self.since(start);
        Ok(Clause { kind, notes, header: header.unwrap_or(span), span })
    }

    /// `verb pattern only while …` starts here. Up to `only` the pattern looks like a call.
    fn only_while(&self) -> bool {
        let mut depth = 0;
        for n in 1.. {
            match self.peek(n) {
                Tok::Sym('(') => depth += 1,
                Tok::Sym(')') => depth -= 1,
                Tok::Kw(Kw::Only) if depth == 0 => return *self.peek(n + 1) == Tok::Kw(Kw::While),
                Tok::Kw(Kw::While | Kw::Otherwise | Kw::Fallible) | Tok::Newline | Tok::Eof => return false,
                _ => {}
            }
        }
        false
    }

    fn returns(&mut self) -> Res<Returns> {
        let start = self.here();
        self.bump();
        let kind = if self.eat(Kw::Some) {
            let name = self.ident()?;
            self.expect_sym(':')?;
            ReturnKind::Some { name, element: self.element()? }
        } else if self.eat(Kw::All) {
            ReturnKind::All(self.binder()?)
        } else {
            return Err(self.expected("`some` or `all`"));
        };
        if !self.eat(Kw::Where) {
            let case = if self.eat(Kw::If) { Some(self.expr()?) } else { None };
            return Ok(Returns { kind, filter: None, case, span: self.since(start) });
        }
        // With a filter present at most one bare `if` is readable, whatever it is nested in.
        self.in_filter = true;
        let parts = self.filter_and_case();
        self.in_filter = false;
        let (filter, case) = parts?;
        Ok(Returns { kind, filter: Some(filter), case, span: self.since(start) })
    }

    fn filter_and_case(&mut self) -> Res<(Expr, Option<Expr>)> {
        let filter = self.disj()?;
        let case = if self.eat(Kw::If) { Some(self.expr()?) } else { None };
        Ok((filter, case))
    }

    fn location(&mut self) -> Res<Location> {
        let start = self.here();
        if self.eat(Kw::New) {
            let kind = if self.eat_sym('(') {
                self.expect(Kw::Result)?;
                self.expect_sym(')')?;
                LocationKind::NewResult
            } else {
                LocationKind::New(self.path()?)
            };
            return Ok(Location { kind, span: self.since(start) });
        }
        let named = self.at_pattern() && !self.at_sym('*');
        let (target, args) = self.changed(named, "a frame lists `~` attributes and `new` locations")?;
        Ok(Location { kind: LocationKind::Attribute { target, args }, span: self.since(start) })
    }

    /// `ref.~name(args)`, the only thing that can change.
    fn changed(&mut self, named: bool, what: &str) -> Res<(Ref, Vec<Target>)> {
        if !named {
            return Err(self.expected("a `~` attribute or state"));
        }
        let target = self.reference(true)?;
        let last = match (&target.root, target.members.last()) {
            (_, Some(name)) | (Root::Name(name), None) => name.mutable,
            _ => false,
        };
        if !last {
            let diagnostic = Diagnostic::error(codes::FRAME_TARGET, target.span, what)
                .with_help("what changes is a `~` attribute or state, for example `self.~ready()`");
            return Err(self.push(diagnostic));
        }
        Ok((target, self.parens(Self::target)?))
    }

    fn invocation(&mut self) -> Res<Invocation> {
        let start = self.here();
        let mut binds = None;
        if self.eat(Kw::Binds) {
            binds = Some(self.ident()?);
            self.expect_sym(':')?;
        }
        self.expect(Kw::Invokes)?;
        let fallible = self.eat(Kw::Fallible);
        let call = self.arm()?;
        let otherwise = if self.eat(Kw::Otherwise) { Some(self.arm()?) } else { None };
        Ok(Invocation { binds, fallible, call, otherwise, span: self.since(start) })
    }

    fn arm(&mut self) -> Res<Call> {
        let start = self.here();
        let callee = self.reference(false)?;
        let args = self.parens(Self::expr)?;
        let condition = if self.eat(Kw::While) { Some(self.expr()?) } else { None };
        Ok(Call { callee, args, condition, span: self.since(start) })
    }

    // ---- References and patterns ----

    /// `ref`. With `bare`, also a lone `~name` (Q16: bare members of the current model).
    fn reference(&mut self, bare: bool) -> Res<Ref> {
        let start = self.here();
        self.no_environment()?;
        let root = if self.eat(Kw::SelfKw) {
            Root::Receiver
        } else if self.eat(Kw::Result) {
            Root::Result
        } else if bare && self.at_sym('~') {
            let name = self.name()?;
            return Ok(Ref { root: Root::Name(name), members: Vec::new(), span: self.since(start) });
        } else {
            let ident = self.ident()?;
            Root::Name(Name { mutable: false, text: ident.text, span: ident.span })
        };
        let mut members = Vec::new();
        while self.at_sym('.') && *self.peek(1) != Tok::Sym('*') {
            self.bump();
            members.push(self.name()?);
        }
        Ok(Ref { root, members, span: self.since(start) })
    }

    /// `environment` is no participant: nothing can be asked of it or done to it (D76).
    fn no_environment(&mut self) -> Res<()> {
        if !self.at(Kw::Environment) {
            return Ok(());
        }
        let message = "`environment` stands for whoever acts from outside the design; it is no participant";
        let span = self.here();
        Err(self.push(Diagnostic::error(codes::ENVIRONMENT_POSITION, span, message).with_help(
            "it can be the source in `permits`, `blocks`, their `except`, and rows of `closed * invokes`, `creates` or \
             `generates`. To speak of a particular outside cause, declare an entity for it",
        )))
    }

    fn at_pattern(&self) -> bool {
        matches!(self.tok(), Tok::Ident(_) | Tok::Kw(Kw::SelfKw | Kw::Result | Kw::Environment) | Tok::Sym('~' | '*'))
    }

    fn pattern(&mut self) -> Res<Pattern> {
        let start = self.here();
        if self.eat_sym('*') {
            return Ok(Pattern { kind: PatternKind::Any, span: start });
        }
        let target = self.reference(true)?;
        let bare = matches!(&target.root, Root::Name(n) if n.mutable);
        let kind = if self.at_sym('.') && !bare {
            self.bump();
            self.bump();
            PatternKind::Members(target)
        } else {
            let args = if self.at_sym('(') { Some(self.parens(Self::target)?) } else { None };
            PatternKind::Ref { target, args }
        };
        Ok(Pattern { kind, span: self.since(start) })
    }

    fn target(&mut self) -> Res<Target> {
        let span = self.here();
        if self.eat_sym('*') {
            // `* invokes x` is a formula that starts with the same token.
            if !self.at(Kw::Invokes) {
                return Ok(Target { kind: TargetKind::Any, span });
            }
            self.pos -= 1;
        }
        let expr = self.expr()?;
        let span = expr.span;
        Ok(Target { kind: TargetKind::Expr(expr), span })
    }

    // ---- Formulas ----

    fn expr(&mut self) -> Res<Expr> {
        self.nested(|p| {
            let start = p.here();
            let consequent = p.disj()?;
            if !p.at(Kw::If) {
                return Ok(consequent);
            }
            if p.in_filter {
                let span = p.here();
                return Err(p.push(
                    Diagnostic::error(
                        codes::AMBIGUOUS_RETURN_FILTER,
                        span,
                        "this `if` could belong to the return filter or to the case",
                    )
                    .with_help(
                        "parenthesize: `where (P if Q)` keeps it in the filter, `where (P) if Q` starts the case",
                    ),
                ));
            }
            p.bump();
            let condition = p.expr()?;
            let kind = ExprKind::If { consequent: Box::new(consequent), condition: Box::new(condition) };
            Ok(p.mk(start, kind))
        })
    }
    fn mk(&self, start: Span, kind: ExprKind) -> Expr {
        Expr { kind, parenthesized: false, span: self.since(start) }
    }

    fn disj(&mut self) -> Res<Expr> {
        self.chain(Kw::Or, Self::conj, ExprKind::Or)
    }
    fn conj(&mut self) -> Res<Expr> {
        self.chain(Kw::And, Self::relation, ExprKind::And)
    }
    fn chain(&mut self, op: Kw, operand: fn(&mut Self) -> Res<Expr>, build: fn(Vec<Expr>) -> ExprKind) -> Res<Expr> {
        let start = self.here();
        let first = operand(self)?;
        if !self.at(op) {
            return Ok(first);
        }
        let mut operands = vec![first];
        while self.eat(op) {
            operands.push(operand(self)?);
        }
        Ok(self.mk(start, build(operands)))
    }

    fn relation(&mut self) -> Res<Expr> {
        let start = self.here();
        let first = match self.unary()? {
            Operand::Pattern(caller) if self.at(Kw::Invokes) => {
                self.bump();
                if !self.at_pattern() {
                    return Err(self.invokes_operand(None));
                }
                let callee = self.pattern()?;
                let kind = ExprKind::Invokes { caller: Box::new(caller), callee: Box::new(callee) };
                return Ok(self.mk(start, kind));
            }
            operand => self.value_of(operand)?,
        };
        let left = self.observed(start, first)?;
        let op = match self.tok() {
            Tok::Sym('=') => CompareOp::Eq,
            Tok::NotEq => CompareOp::NotEq,
            Tok::Kw(Kw::Contains) => CompareOp::Contains,
            _ => {
                if self.at(Kw::Invokes) {
                    return Err(self.invokes_operand(Some(&left)));
                }
                return Ok(left);
            }
        };
        self.bump();
        let right_start = self.here();
        let right = self.unary_expr()?;
        let right = self.observed(right_start, right)?;
        let compared = self.mk(start, ExprKind::Compare { op, left: Box::new(left), right: Box::new(right) });
        if self.at(Kw::Invokes) {
            return Err(self.invokes_operand(Some(&compared)));
        }
        Ok(compared)
    }

    fn invokes_operand(&mut self, left: Option<&Expr>) -> Failed {
        let negated = matches!(left, Some(Expr { kind: ExprKind::Not(_), parenthesized: false, .. }));
        let help = if negated {
            "write `!(A invokes B)` to deny the call"
        } else {
            "both sides are selectors such as `self.run(x)`, `m` or `Owner.*`; parenthesize the whole relation, not one side"
        };
        let span = self.here();
        self.push(
            Diagnostic::error(codes::INVOKES_OPERAND, span, "relational `invokes` relates two selectors")
                .with_help(help),
        )
    }

    /// Optional `before x` / `after x` suffix.
    fn observed(&mut self, start: Span, expr: Expr) -> Res<Expr> {
        let Some(side) = self.kw().and_then(Side::from_kw) else { return Ok(expr) };
        self.bump();
        let event = self.ident()?;
        Ok(self.mk(start, ExprKind::At { expr: Box::new(expr), side, event }))
    }

    fn unary_expr(&mut self) -> Res<Expr> {
        let operand = self.unary()?;
        self.value_of(operand)
    }

    /// Read a selector as a value, which excludes wildcards.
    fn value_of(&mut self, operand: Operand) -> Res<Expr> {
        let pattern = match operand {
            Operand::Expr(expr) => return Ok(expr),
            Operand::Pattern(pattern) => pattern,
        };
        let span = pattern.span;
        let mut wildcard = None;
        let kind = match pattern.kind {
            PatternKind::Any | PatternKind::Members(_) | PatternKind::Environment => {
                wildcard = Some(span);
                ExprKind::Empty
            }
            PatternKind::Ref { target, args: None } => {
                let bare_empty = target.members.is_empty()
                    && matches!(&target.root, Root::Name(n) if !n.mutable && n.text == "empty");
                if bare_empty {
                    ExprKind::Empty
                } else {
                    ExprKind::Ref(target)
                }
            }
            PatternKind::Ref { target, args: Some(targets) } => {
                let mut args = Vec::with_capacity(targets.len());
                for target in targets {
                    match target.kind {
                        TargetKind::Expr(expr) => args.push(expr),
                        TargetKind::Any => wildcard = wildcard.or(Some(target.span)),
                    }
                }
                ExprKind::Call { callee: target, args }
            }
        };
        if let Some(at) = wildcard {
            return Err(self.push(
                Diagnostic::error(codes::WILDCARD_IN_EXPRESSION, at, "`*` is a selector, not a value")
                    .with_help("quantify instead, for example `for all T(x): …`"),
            ));
        }
        Ok(Expr { kind, parenthesized: false, span })
    }

    fn unary(&mut self) -> Res<Operand> {
        self.nested(|p| {
            if p.at_sometime() {
                let start = p.here();
                p.push(
                    Diagnostic::error(codes::SOMETIME_RETIRED, start, "`sometime` is now spelled `reachable`")
                        .with_help("write `reachable P`, or `(reachable P) and Q` to keep Q out of the search"),
                );
                p.bump();
                if *p.tok() == Tok::Newline {
                    return Err(Failed);
                }
                let body = Box::new(p.expr()?);
                return Ok(Operand::Expr(p.mk(start, ExprKind::Temporal(Temporal::Reachable, body))));
            }
            if p.at_pattern() {
                return Ok(Operand::Pattern(p.pattern()?));
            }
            let start = p.here();
            let kind = p.prefix(start)?;
            Ok(Operand::Expr(match kind {
                Ok(kind) => p.mk(start, kind),
                Err(inner) => inner,
            }))
        })
    }

    /// Terms that are not selectors. `Err` is a finished parenthesized formula.
    fn prefix(&mut self, start: Span) -> Res<Result<ExprKind, Expr>> {
        let kw = match self.tok() {
            Tok::Sym('!') => {
                self.bump();
                return Ok(Ok(ExprKind::Not(Box::new(self.unary_expr()?))));
            }
            Tok::Sym('(') => {
                self.bump();
                let mut inner = self.enclosed(Self::expr)?;
                inner.parenthesized = true;
                inner.span = self.since(start);
                return Ok(Err(inner));
            }
            Tok::Kw(kw) => *kw,
            _ => return Err(self.no_expression()),
        };
        if let Some(observer) = Observer::from_kw(kw) {
            self.bump();
            self.expect_sym('(')?;
            let inner = self.enclosed(Self::expr)?;
            return Ok(Ok(ExprKind::Observe(observer, Box::new(inner))));
        }
        if let Some(temporal) = Temporal::from_kw(kw) {
            self.bump();
            return Ok(Ok(ExprKind::Temporal(temporal, Box::new(self.expr()?))));
        }
        Ok(Ok(match kw {
            Kw::True | Kw::False => {
                self.bump();
                ExprKind::Bool(kw == Kw::True)
            }
            Kw::First => {
                self.bump();
                ExprKind::First
            }
            Kw::Generated => {
                self.bump();
                let effect = self.path()?;
                ExprKind::Generated { effect, args: self.parens(Self::expr)? }
            }
            Kw::Some => {
                self.bump();
                ExprKind::Exists(self.path()?)
            }
            Kw::For => {
                self.bump();
                let quantifier = if self.eat(Kw::All) {
                    Quantifier::All
                } else if self.eat(Kw::Some) {
                    if self.eat(Kw::Unique) {
                        Quantifier::Unique
                    } else {
                        Quantifier::Some
                    }
                } else {
                    return Err(self.expected("`all` or `some`"));
                };
                let domain = Box::new(self.domain()?);
                self.expect_sym(':')?;
                ExprKind::Quantified { quantifier, domain, body: Box::new(self.expr()?) }
            }
            _ => return Err(self.no_expression()),
        }))
    }

    fn no_expression(&mut self) -> Failed {
        if self.no_environment().is_err() {
            return Failed;
        }
        let message = format!("expected an expression, found {}", self.tok().describe());
        self.error(codes::EXPECTED_EXPRESSION, message)
    }

    fn domain(&mut self) -> Res<Domain> {
        let start = self.here();
        let kind = match self.kw() {
            Some(Kw::SelfKw) => {
                self.bump();
                DomainKind::Receiver
            }
            _ if self.at(Kw::Action) || self.at_word("method") && matches!(self.peek(1), Tok::Ident(_)) => {
                self.eat_action();
                let name = self.ident()?;
                let owner = if self.eat(Kw::In) { Some(self.reference(false)?) } else { None };
                DomainKind::Method { name, owner }
            }
            Some(Kw::Step) => {
                self.bump();
                let name = self.ident()?;
                self.expect(Kw::Of)?;
                DomainKind::Step { name, pattern: self.pattern()? }
            }
            Some(Kw::Event) => {
                self.bump();
                let name = self.ident()?;
                self.expect(Kw::Of)?;
                let effect = self.path()?;
                DomainKind::Event { name, effect, params: self.parens(Self::ident)? }
            }
            _ => DomainKind::Binder(self.binder()?),
        };
        Ok(Domain { kind, span: self.since(start) })
    }
}
