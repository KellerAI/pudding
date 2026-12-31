//! Tokens, reserved words and source trivia.

use pudding_util::Span;

macro_rules! keywords {
    ($($variant:ident = $text:literal),* $(,)?) => {
        /// Reserved words. `empty` is contextual and not listed. Neither are the retired
        /// words `assumes`, `method`, `reads`, `selects`, `sometime` and `writes`, which are
        /// ordinary names now.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum Kw { $($variant),* }
        impl Kw {
            pub const ALL: &'static [Kw] = &[$(Kw::$variant),*];
            pub fn as_str(self) -> &'static str {
                match self { $(Kw::$variant => $text),* }
            }
            pub fn from_text(text: &str) -> Option<Kw> {
                match text { $($text => Some(Kw::$variant),)* _ => None }
            }
        }
    };
}

keywords! {
    Abstract = "abstract", Accepts = "accepts", Action = "action", After = "after", All = "all", Always = "always", Among = "among",
    And = "and", As = "as", Assumption = "assumption", At = "at", Attribute = "attribute",
    Before = "before", Binds = "binds", Blocks = "blocks", Bool = "Bool", Changes = "changes",
    Checks = "checks", Citation = "citation", Closed = "closed", Closes = "closes",
    Contains = "contains", Creates = "creates", Effect = "effect", Ensures = "ensures",
    Enters = "enters", Entity = "entity", Enum = "enum", Environment = "environment", Event = "event", Evidence = "evidence",
    Except = "except", Exhaustive = "exhaustive", Fallible = "fallible", False = "false",
    Final = "final", Finite = "finite", First = "first", For = "for", Generated = "generated",
    Generates = "generates", Given = "given", Guarded = "guarded", If = "if",
    Implementation = "implementation", Imports = "imports", In = "in", Includes = "includes",
    Invokes = "invokes", Leaves = "leaves", Model = "model", Never = "never",
    New = "new", Nothing = "nothing", Of = "of", Old = "old", Only = "only", Opaque = "opaque",
    Or = "or", Otherwise = "otherwise", Override = "override", Pass = "pass",
    Permits = "permits", Private = "private", Reachable = "reachable", Rejects = "rejects",
    Requires = "requires", Result = "result", Returns = "returns", SelfKw = "self",
    Set = "Set", Shell = "shell", Some = "some",
    State = "state", Static = "static", Step = "step", Tree = "tree", True = "true",
    Unique = "unique", Uses = "uses", Where = "where", While = "while", Without = "without",
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    Ident(String),
    Kw(Kw),
    /// Decoded value of a string literal.
    Str(String),
    Num(u64),
    /// `::`
    Annotation,
    /// `:=`
    Define,
    /// `!=`
    NotEq,
    /// `...`
    Ellipsis,
    /// One of `. : , ( ) [ ] ~ ! * =`
    Sym(char),
    /// End of a logical line.
    Newline,
    /// Start of an indented suite.
    Indent,
    /// End of an indented suite.
    Dedent,
    Eof,
}

impl Tok {
    /// Text for messages such as "expected X, found Y".
    pub fn describe(&self) -> String {
        match self {
            Tok::Ident(s) => format!("`{s}`"),
            Tok::Kw(k) => format!("`{}`", k.as_str()),
            Tok::Str(_) => "a string".into(),
            Tok::Num(n) => format!("`{n}`"),
            Tok::Annotation => "`::`".into(),
            Tok::Define => "`:=`".into(),
            Tok::NotEq => "`!=`".into(),
            Tok::Ellipsis => "`...`".into(),
            Tok::Sym(c) => format!("`{c}`"),
            Tok::Newline => "end of line".into(),
            Tok::Indent => "an indented line".into(),
            Tok::Dedent => "end of the suite".into(),
            Tok::Eof => "end of file".into(),
        }
    }
    pub fn is_layout(&self) -> bool {
        matches!(self, Tok::Newline | Tok::Indent | Tok::Dedent | Tok::Eof)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: Tok,
    pub span: Span,
}

/// A `#` comment. Comments never influence layout or meaning; the printer re-places them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Comment {
    /// Including the `#`, without trailing whitespace.
    pub text: String,
    pub span: Span,
    /// End offset of the token before it on the same line; `None` when alone on its line.
    pub after: Option<u32>,
    /// Suite depth suggested by the column of a comment that stands alone.
    pub depth: usize,
}
