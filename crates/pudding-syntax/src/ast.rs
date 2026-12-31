//! Syntax tree. Every struct has a `span`; `==` compares structure and ignores spans, comments,
//! blank lines and redundant parentheses, so a reformatted file equals its original.

use crate::token::{Comment, Kw};
use pudding_util::Span;

/// Define a node: compared fields, then `ignoring` fields that `==` skips.
macro_rules! node {
    ($(#[$m:meta])* $name:ident { $($(#[$fm:meta])* $f:ident: $t:ty),* $(,)? }
     $(ignoring { $($(#[$im:meta])* $i:ident: $it:ty),* $(,)? })?) => {
        $(#[$m])*
        #[derive(Clone, Debug)]
        pub struct $name {
            $($(#[$fm])* pub $f: $t,)*
            $($($(#[$im])* pub $i: $it,)*)?
            pub span: Span,
        }
        impl PartialEq for $name {
            fn eq(&self, other: &Self) -> bool {
                let _ = other;
                true $(&& self.$f == other.$f)*
            }
        }
    };
}

// ---- Names and types ----

node!(Ident { text: String });
node!(
    /// `[ "~" ] ID`
    Name { mutable: bool, text: String }
);
node!(
    /// `a.b.c`, never empty.
    Path { segments: Vec<Ident> }
);
node!(StringLit { value: String });

node!(Element { kind: ElementKind });
#[derive(Clone, Debug, PartialEq)]
pub enum ElementKind {
    Bool,
    Path(Path),
}

node!(Type { kind: TypeKind });
#[derive(Clone, Debug, PartialEq)]
pub enum TypeKind {
    Element(Element),
    Set(Element),
}

node!(Param { kind: ParamKind });
#[derive(Clone, Debug, PartialEq)]
pub enum ParamKind {
    /// `self`. Position and repetition are checked later.
    Receiver,
    Typed {
        name: Ident,
        ty: Type,
    },
}

node!(
    /// `T(x)`: `x` ranges over `T`.
    Binder { element: Element, name: Ident }
);

// ---- File and declarations ----

node!(File { decls: Vec<Decl> } ignoring {
    /// In source order.
    comments: Vec<Comment>,
    /// Offsets of tokens and comments that follow a blank line, ascending.
    blanks: Vec<u32>,
});

node!(
    /// A declaration in a file, model, entity, effect, state or grouped inventory.
    Decl {
        kind: DeclKind,
        /// Annotations of this declaration: child-aligned ones closing its suite, or the
        /// indented ones under a declaration without a suite.
        notes: Vec<Note>,
    } ignoring {
        /// The first logical line only. `span` covers suite and annotations too.
        header: Span,
    }
);

#[derive(Clone, Debug, PartialEq)]
pub enum DeclKind {
    Import(Import),
    Model(Model),
    Entity(Entity),
    Enum(EnumDecl),
    Effect(Effect),
    Attribute(Attribute),
    Given(Given),
    State(State),
    Method(Method),
    Claim(Claim),
    Policy(Policy),
    /// `includes path`
    Includes(Path),
    /// `uses implementation as role`
    Uses {
        implementation: Path,
        role: Path,
    },
    /// `requires implementation role`
    RequiresImplementation(Path),
    /// `closes action *`, `closes entity *(T)`
    Closes(Inventory),
    /// `closed action *:` or `closed entity *(T):` with the members listed in the suite
    ClosedMembers {
        inventory: Inventory,
        body: Vec<Decl>,
    },
    /// `closed * changes target:`
    ClosedActions(ActionInventory),
    /// `checks claim without premise`
    Checks {
        claim: Path,
        without: Path,
    },
    Pass,
}

node!(Access { kind: AccessKind });
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AccessKind {
    Private,
    Guarded,
}

node!(Import { path: Path, alias: ImportAlias });
#[derive(Clone, Debug, PartialEq)]
pub enum ImportAlias {
    None,
    Name(Ident),
    /// `as *`
    All,
}

node!(Model { access: Option<Access>, is_abstract: bool, name: Ident, body: Vec<Decl> });
node!(Entity {
    access: Option<Access>,
    is_abstract: bool,
    /// Nothing extends it.
    is_final: bool,
    is_finite: bool,
    name: Ident,
    parent: Option<Path>,
    body: Vec<Decl>,
});
node!(EnumDecl { access: Option<Access>, name: Ident, variants: Vec<Ident> });
node!(Effect { access: Option<Access>, name: Ident, params: Vec<Param>, body: Option<Vec<Decl>> });

node!(Attribute {
    is_abstract: bool,
    is_static: bool,
    name: Name,
    params: Vec<Param>,
    /// `None` without a right side, which only an abstract attribute may omit.
    definition: Option<Definition>,
});
#[derive(Clone, Debug, PartialEq)]
pub enum Definition {
    Opaque(StringLit),
    Derived(Expr),
}

node!(Given {
    /// Always an error (Q16); kept so that the checker can say why.
    access: Option<Access>,
    is_static: bool,
    name: Name,
    /// `some unique` rather than `all`
    singular: bool,
    binder: Binder,
    filter: Option<Expr>,
});
node!(State { is_abstract: bool, name: Name, params: Vec<Param>, filter: Option<Expr>, body: Vec<Decl> });
node!(Method {
    access: Option<Access>,
    is_abstract: bool,
    is_override: bool,
    is_static: bool,
    name: Ident,
    params: Vec<Param>,
    returns: Option<Type>,
    /// `None` without a suite, which only an abstract method may omit.
    body: Option<Vec<Clause>>,
});

node!(
    /// `requires` or `ensures`, as a declaration or a method clause.
    Claim {
        /// Always an error (Q16); kept so that the checker can say why.
        access: Option<Access>,
        kind: ClaimKind,
        is_static: bool,
        /// `None` for an anonymous claim, legal only in method, state and effect suites.
        name: Option<Name>,
        formula: Expr,
    }
);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ClaimKind {
    Requires,
    Ensures,
}

node!(Inventory { kind: InventoryKind });
#[derive(Clone, Debug, PartialEq)]
pub enum InventoryKind {
    /// `action *`
    Methods,
    /// `entity *(T)`
    Descendants(Path),
}
node!(ActionInventory {
    verb: Verb,
    target: Pattern,
    /// Empty when the suite is `pass`.
    entries: Vec<ActionEntry>,
    /// Annotations indented below that `pass`.
    pass_notes: Vec<Note>,
});
node!(ActionEntry { actor: Pattern, verb: Verb, target: Pattern, notes: Vec<Note> } ignoring { header: Span });

// ---- Policy ----

node!(Policy {
    kind: PolicyKind,
    /// Written with a suite. A single-line policy has exactly one rule, without notes of its own.
    grouped: bool,
    rules: Vec<Rule>,
});
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PolicyKind {
    Permits,
    Blocks,
}
node!(Rule {
    subject: Subject,
    verb: Verb,
    target: Selector,
    at: Option<Ref>,
    notes: Vec<Note>,
} ignoring { header: Span });
#[derive(Clone, Debug, PartialEq)]
pub enum Subject {
    /// `tree`: the invocation and everything it calls. Legal only with `blocks` in a method.
    /// Its position is the start of the rule.
    Tree,
    Selector(Selector),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Verb {
    /// Only in an inventory, where it speaks of the direct causes of a change to a fact.
    Changes,
    Creates,
    Invokes,
    Generates,
}
node!(
    /// `pattern` or `(pattern except patterns)`
    Selector { pattern: Pattern, except: Vec<Pattern> }
);

// ---- Method clauses ----

node!(Clause {
    kind: ClauseKind,
    notes: Vec<Note>,
} ignoring {
    /// The first logical line only.
    header: Span,
});
#[derive(Clone, Debug, PartialEq)]
pub enum ClauseKind {
    Claim(Claim),
    Policy(Policy),
    Pass,
    AcceptsIf(Expr),
    RejectsIf(Expr),
    Returns(Returns),
    /// `changes nothing` has an empty list.
    Changes(Vec<Location>),
    Invokes(Invocation),
    Generates(Call),
    /// `invokes only …` / `generates only …`, optionally `among …`
    Only {
        verb: ContractVerb,
        allowed: Vec<Pattern>,
        among: Vec<Pattern>,
    },
    /// `invokes pattern only while condition` / `generates …`: about every matching attempt.
    OnlyWhile {
        verb: ContractVerb,
        pattern: Pattern,
        condition: Expr,
    },
    /// `never invokes …` / `never generates …`
    Never {
        verb: ContractVerb,
        patterns: Vec<Pattern>,
    },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContractVerb {
    Invokes,
    Generates,
}

node!(Returns {
    kind: ReturnKind,
    filter: Option<Expr>,
    /// The operational case after `if`.
    case: Option<Expr>,
});
#[derive(Clone, Debug, PartialEq)]
pub enum ReturnKind {
    /// `some x: T`
    Some { name: Ident, element: Element },
    /// `all T(x)`
    All(Binder),
}

node!(
    /// `[binds x:] invokes [fallible] call [otherwise call]`
    Invocation { binds: Option<Ident>, fallible: bool, call: Call, otherwise: Option<Call> }
);
node!(
    /// A direct call or emission with actual arguments.
    Call { callee: Ref, args: Vec<Expr>, condition: Option<Expr> }
);

node!(
    /// A target of `changes only`.
    Location { kind: LocationKind }
);
#[derive(Clone, Debug, PartialEq)]
pub enum LocationKind {
    /// `self.~a(x, *)`; the last name of the reference is the `~` attribute.
    Attribute { target: Ref, args: Vec<Target> },
    /// `new T`
    New(Path),
    /// `new(result)`
    NewResult,
}

// ---- References and patterns ----

node!(
    /// `root { "." name }`. Which prefix is a declaration path is settled by the resolver.
    Ref { root: Root, members: Vec<Name> }
);
#[derive(Clone, Debug, PartialEq)]
pub enum Root {
    /// `mutable` only for a bare member such as `~paused`, which has no `members`.
    Name(Name),
    Receiver,
    Result,
}

node!(Pattern { kind: PatternKind });
#[derive(Clone, Debug, PartialEq)]
pub enum PatternKind {
    /// `*`
    Any,
    /// `environment`: all callers outside the design. Only as a source.
    Environment,
    /// `a.b` or `a.b(x, *)`
    Ref { target: Ref, args: Option<Vec<Target>> },
    /// `a.b.*`
    Members(Ref),
}
node!(Target { kind: TargetKind });
#[derive(Clone, Debug, PartialEq)]
pub enum TargetKind {
    Any,
    Expr(Expr),
}

// ---- Formulas ----

node!(Expr { kind: ExprKind } ignoring {
    /// Written in parentheses. `span` includes them.
    parenthesized: bool,
});
#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Bool(bool),
    First,
    /// Contextual `empty` with neither members nor arguments.
    Empty,
    Ref(Ref),
    Call {
        callee: Ref,
        args: Vec<Expr>,
    },
    /// `some T`: the population is not empty
    Exists(Path),
    /// `generated E(args)`
    Generated {
        effect: Path,
        args: Vec<Expr>,
    },
    Not(Box<Expr>),
    /// `new(e)`, `old(e)`, `enters(e)`, `leaves(e)`
    Observe(Observer, Box<Expr>),
    /// `always e`, `never e`, `reachable e`
    Temporal(Temporal, Box<Expr>),
    /// `e before x`, `e after x`
    At {
        expr: Box<Expr>,
        side: Side,
        event: Ident,
    },
    Compare {
        op: CompareOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    /// Relational `invokes`
    Invokes {
        caller: Box<Pattern>,
        callee: Box<Pattern>,
    },
    /// Two or more operands.
    And(Vec<Expr>),
    /// Two or more operands.
    Or(Vec<Expr>),
    /// `consequent if condition`
    If {
        consequent: Box<Expr>,
        condition: Box<Expr>,
    },
    Quantified {
        quantifier: Quantifier,
        domain: Box<Domain>,
        body: Box<Expr>,
    },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Observer {
    New,
    Old,
    Enters,
    Leaves,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Temporal {
    Always,
    Never,
    Reachable,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Side {
    Before,
    After,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CompareOp {
    Eq,
    NotEq,
    Contains,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Quantifier {
    All,
    Some,
    Unique,
}

node!(Domain { kind: DomainKind });
#[derive(Clone, Debug, PartialEq)]
pub enum DomainKind {
    Binder(Binder),
    /// `for all self`
    Receiver,
    /// `method m [in owner]`
    Method {
        name: Ident,
        owner: Option<Ref>,
    },
    /// `step s of pattern`
    Step {
        name: Ident,
        pattern: Pattern,
    },
    /// `event e of Effect(a, b)`
    Event {
        name: Ident,
        effect: Path,
        params: Vec<Ident>,
    },
}

// ---- Annotations ----

node!(Note { kind: NoteKind });
#[derive(Clone, Debug, PartialEq)]
pub enum NoteKind {
    Assumption(StringLit),
    Evidence {
        /// `exhaustive` applies to shell checks only; checked later.
        exhaustive: bool,
        check: Check,
    },
    /// Alternatives joined by `or`.
    RequiresEvidence(Vec<Check>),
}
node!(Check { kind: CheckKind, args: Vec<Value> });
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CheckKind {
    Shell,
    Citation,
}
node!(Value { kind: ValueKind });
#[derive(Clone, Debug, PartialEq)]
pub enum ValueKind {
    String(String),
    Number(u64),
    /// `*`
    Any,
    /// `...`
    Rest,
}

// ---- Accessors ----

/// Declare the reserved word each variant is written with.
macro_rules! words {
    ($($ty:ident { $($v:ident = $kw:ident),* })*) => { $(impl $ty {
        pub fn keyword(self) -> &'static str { match self { $($ty::$v => Kw::$kw.as_str()),* } }
        pub(crate) fn from_kw(kw: Kw) -> Option<$ty> {
            match kw { $(Kw::$kw => Some($ty::$v),)* _ => None }
        }
    })* };
}
words! {
    AccessKind { Private = Private, Guarded = Guarded }
    ClaimKind { Requires = Requires, Ensures = Ensures }
    PolicyKind { Permits = Permits, Blocks = Blocks }
    Verb { Changes = Changes, Creates = Creates, Invokes = Invokes, Generates = Generates }
    ContractVerb { Invokes = Invokes, Generates = Generates }
    Observer { New = New, Old = Old, Enters = Enters, Leaves = Leaves }
    Temporal { Always = Always, Never = Never, Reachable = Reachable }
    Side { Before = Before, After = After }
    CheckKind { Shell = Shell, Citation = Citation }
}

impl CompareOp {
    pub fn symbol(self) -> &'static str {
        match self {
            CompareOp::Eq => "=",
            CompareOp::NotEq => "!=",
            CompareOp::Contains => "contains",
        }
    }
}

impl std::fmt::Display for Path {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (i, segment) in self.segments.iter().enumerate() {
            write!(f, "{}{}", if i > 0 { "." } else { "" }, segment.text)?;
        }
        Ok(())
    }
}
impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}{}", if self.mutable { "~" } else { "" }, self.text)
    }
}
impl std::fmt::Display for Ref {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.root {
            Root::Name(n) => write!(f, "{n}")?,
            Root::Receiver => f.write_str("self")?,
            Root::Result => f.write_str("result")?,
        }
        self.members.iter().try_for_each(|m| write!(f, ".{m}"))
    }
}

impl Decl {
    /// Declared name without `~`, and its position. `None` for anonymous declarations.
    pub fn name(&self) -> Option<(&str, Span)> {
        match &self.kind {
            DeclKind::Model(d) => Some((&d.name.text, d.name.span)),
            DeclKind::Entity(d) => Some((&d.name.text, d.name.span)),
            DeclKind::Enum(d) => Some((&d.name.text, d.name.span)),
            DeclKind::Effect(d) => Some((&d.name.text, d.name.span)),
            DeclKind::Attribute(d) => Some((&d.name.text, d.name.span)),
            DeclKind::Given(d) => Some((&d.name.text, d.name.span)),
            DeclKind::State(d) => Some((&d.name.text, d.name.span)),
            DeclKind::Method(d) => Some((&d.name.text, d.name.span)),
            DeclKind::Claim(d) => d.name.as_ref().map(|n| (n.text.as_str(), n.span)),
            _ => None,
        }
    }

    /// Nested declarations. Method clauses are in [`Method::body`].
    pub fn members(&self) -> &[Decl] {
        match &self.kind {
            DeclKind::Model(d) => &d.body,
            DeclKind::Entity(d) => &d.body,
            DeclKind::State(d) => &d.body,
            DeclKind::Effect(d) => d.body.as_deref().unwrap_or(&[]),
            DeclKind::ClosedMembers { body, .. } => body,
            _ => &[],
        }
    }

    pub fn access(&self) -> Option<&Access> {
        match &self.kind {
            DeclKind::Model(d) => d.access.as_ref(),
            DeclKind::Entity(d) => d.access.as_ref(),
            DeclKind::Enum(d) => d.access.as_ref(),
            DeclKind::Effect(d) => d.access.as_ref(),
            DeclKind::Given(d) => d.access.as_ref(),
            DeclKind::Method(d) => d.access.as_ref(),
            DeclKind::Claim(d) => d.access.as_ref(),
            _ => None,
        }
    }
}
