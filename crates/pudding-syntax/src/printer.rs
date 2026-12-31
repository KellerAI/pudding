//! Canonical printer: four spaces per suite, lines up to [`WIDTH`] columns where a break is
//! possible, single blank lines and the author's parentheses kept.
//!
//! Comments go back in source order. One that trails a statement stays on its last header line;
//! one inside a statement that spans several lines moves above it.

use crate::ast::*;
use crate::token::Comment;
use pudding_util::Span;

const WIDTH: usize = 100;
const STEP: usize = 4;

/// Print a file in canonical form. The result parses to an equal tree.
pub fn print(file: &File) -> String {
    let mut p = Printer { out: String::new(), comments: &file.comments, blanks: &file.blanks, open: true };
    p.decls(&file.decls, 0, u32::MAX);
    p.comments_before(u32::MAX, 0);
    p.out
}

/// Print a formula on one line.
pub fn print_expr(expr: &Expr) -> String {
    flat(expr, Level::Formula)
}

/// Print a selector on one line.
pub fn print_pattern(p: &Pattern) -> String {
    match &p.kind {
        PatternKind::Any => "*".into(),
        PatternKind::Environment => "environment".into(),
        PatternKind::Ref { target, args: None } => target.to_string(),
        PatternKind::Ref { target, args: Some(args) } => format!("{target}({})", join(args, target_text)),
        PatternKind::Members(owner) => format!("{owner}.*"),
    }
}

struct Printer<'a> {
    out: String,
    /// Not yet printed.
    comments: &'a [Comment],
    blanks: &'a [u32],
    /// At the start of the file or of a suite, where no blank line goes.
    open: bool,
}

impl Printer<'_> {
    fn raw_line(&mut self, source: u32, depth: usize, text: &str) {
        if self.blanks.binary_search(&source).is_ok() && !self.open {
            self.out.push('\n');
        }
        self.open = false;
        self.out.push_str(&pad(depth * STEP));
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn comments_before(&mut self, bound: u32, depth: usize) {
        while let Some((comment, rest)) = self.comments.split_first() {
            if comment.span.start >= bound {
                break;
            }
            self.comments = rest;
            self.raw_line(comment.span.start, depth, &comment.text);
        }
    }

    /// Comments after the last line of a suite that are still indented like it.
    fn comments_closing(&mut self, bound: u32, depth: usize) {
        while let Some((comment, rest)) = self.comments.split_first() {
            if comment.span.start >= bound || comment.after.is_some() || comment.depth < depth {
                break;
            }
            self.comments = rest;
            self.raw_line(comment.span.start, depth, &comment.text);
        }
    }

    /// One logical line, given the source range it came from.
    fn line(&mut self, source: Span, depth: usize, text: &str) {
        self.comments_before(source.end, depth);
        let trailing = match self.comments.split_first() {
            Some((c, rest)) if c.after == Some(source.end) => {
                self.comments = rest;
                format!("  {}", c.text)
            }
            _ => String::new(),
        };
        self.raw_line(source.start, depth, &format!("{text}{trailing}"));
    }

    fn notes(&mut self, notes: &[Note], depth: usize) {
        for note in notes {
            self.line(note.span, depth, &note_text(note));
        }
    }

    /// Annotations indented below a statement that has no suite.
    fn indented_notes(&mut self, notes: &[Note], depth: usize, bound: u32) {
        if !notes.is_empty() {
            self.notes(notes, depth + 1);
            self.comments_closing(bound, depth + 1);
        }
    }

    /// Items of a suite with, for each, the source offset where whatever follows it starts.
    fn items<T>(&mut self, items: &[T], bound: u32, start: fn(&T) -> u32, print: impl Fn(&mut Self, &T, u32)) {
        for (i, item) in items.iter().enumerate() {
            let next = items.get(i + 1).map_or(bound, start);
            print(self, item, next);
        }
    }

    /// A suite below its header: items, the header's annotations, closing comments.
    fn suite(&mut self, notes: &[Note], depth: usize, bound: u32, items: impl FnOnce(&mut Self, u32)) {
        self.open = true;
        items(self, notes.first().map_or(bound, |n| n.span.start));
        self.notes(notes, depth + 1);
        self.comments_closing(bound, depth + 1);
        self.open = false;
    }

    fn decls(&mut self, decls: &[Decl], depth: usize, bound: u32) {
        self.items(decls, bound, |d| d.span.start, |p, d, next| p.decl(d, depth, next));
    }

    fn decl(&mut self, decl: &Decl, depth: usize, bound: u32) {
        let col = depth * STEP;
        let simple = |p: &mut Self, text: String| {
            p.line(decl.header, depth, &text);
            p.indented_notes(&decl.notes, depth, bound);
        };
        let with_body = |p: &mut Self, header: String, body: &[Decl]| {
            p.line(decl.header, depth, &header);
            p.suite(&decl.notes, depth, bound, |p, end| {
                if body.is_empty() {
                    p.raw_line(u32::MAX, depth + 1, "pass");
                }
                p.decls(body, depth + 1, end)
            });
        };
        match &decl.kind {
            DeclKind::Import(d) => simple(
                self,
                match &d.alias {
                    ImportAlias::None => format!("imports {}", d.path),
                    ImportAlias::Name(n) => format!("imports {} as {}", d.path, n.text),
                    ImportAlias::All => format!("imports {} as *", d.path),
                },
            ),
            DeclKind::Model(d) => {
                let header = format!("{}{}model {}:", access(&d.access), word(d.is_abstract, "abstract"), d.name.text);
                with_body(self, header, &d.body)
            }
            DeclKind::Entity(d) => {
                let parent = d.parent.as_ref().map_or(String::new(), |p| format!("({p})"));
                let header = format!(
                    "{}{}{}{}entity {}{parent}:",
                    access(&d.access),
                    word(d.is_abstract, "abstract"),
                    word(d.is_final, "final"),
                    word(d.is_finite, "finite"),
                    d.name.text
                );
                with_body(self, header, &d.body)
            }
            DeclKind::Enum(d) => {
                let head = format!("{}closed enum {}: ", access(&d.access), d.name.text);
                simple(self, wrapped(head, &d.variants, |v| v.text.clone(), col))
            }
            DeclKind::Effect(d) => {
                let header = format!("{}effect {}({})", access(&d.access), d.name.text, join(&d.params, param_text));
                match &d.body {
                    Some(body) => with_body(self, header + ":", body),
                    None => simple(self, header),
                }
            }
            DeclKind::Attribute(d) => {
                let head = format!(
                    "{}{}attribute {}({})",
                    word(d.is_abstract, "abstract"),
                    word(d.is_static, "static"),
                    d.name,
                    join(&d.params, param_text)
                );
                simple(
                    self,
                    match &d.definition {
                        None => head,
                        Some(Definition::Opaque(s)) => format!("{head} := opaque {}", quoted(&s.value)),
                        Some(Definition::Derived(e)) => with_formula(format!("{head} :="), e, "", col),
                    },
                )
            }
            DeclKind::Given(d) => {
                let head = format!(
                    "{}given {}{}: {} {}",
                    access(&d.access),
                    word(d.is_static, "static"),
                    d.name,
                    if d.singular { "some unique" } else { "all" },
                    binder_text(&d.binder)
                );
                simple(
                    self,
                    match &d.filter {
                        None => head,
                        Some(e) => with_formula(format!("{head} where"), e, "", col),
                    },
                )
            }
            DeclKind::State(d) => {
                let head =
                    format!("{}state {}({})", word(d.is_abstract, "abstract"), d.name, join(&d.params, param_text));
                let header = match &d.filter {
                    None => format!("{head}:"),
                    Some(e) => with_formula(format!("{head} where"), e, ":", col),
                };
                with_body(self, header, &d.body)
            }
            DeclKind::Method(d) => self.method(decl, d, depth, bound),
            DeclKind::Claim(d) => simple(self, claim_text(d, col)),
            DeclKind::Policy(d) => self.policy(d, decl.header, &decl.notes, depth, bound),
            DeclKind::Includes(path) => simple(self, format!("includes {path}")),
            DeclKind::Uses { implementation, role } => simple(self, format!("uses {implementation} as {role}")),
            DeclKind::RequiresImplementation(role) => simple(self, format!("requires implementation {role}")),
            DeclKind::Closes(i) => simple(self, format!("closes {}", inventory_text(i))),
            DeclKind::ClosedMembers { inventory, body } => {
                with_body(self, format!("closed {}:", inventory_text(inventory)), body)
            }
            DeclKind::ClosedActions(d) => {
                self.line(decl.header, depth, &format!("closed * {} {}:", d.verb.keyword(), print_pattern(&d.target)));
                self.suite(&decl.notes, depth, bound, |p, end| {
                    if d.entries.is_empty() {
                        p.raw_line(u32::MAX, depth + 1, "pass");
                        p.indented_notes(&d.pass_notes, depth + 1, end);
                    }
                    p.items(
                        &d.entries,
                        end,
                        |e| e.span.start,
                        |p, e, next| {
                            let text = format!(
                                "{} {} {}",
                                print_pattern(&e.actor),
                                e.verb.keyword(),
                                print_pattern(&e.target)
                            );
                            p.line(e.header, depth + 1, &text);
                            p.indented_notes(&e.notes, depth + 1, next);
                        },
                    )
                });
            }
            DeclKind::Checks { claim, without } => simple(self, format!("checks {claim} without {without}")),
            DeclKind::Pass => simple(self, "pass".into()),
        }
    }

    fn method(&mut self, decl: &Decl, d: &Method, depth: usize, bound: u32) {
        let returns = d.returns.as_ref().map_or(String::new(), |t| format!(" returns {}", type_text(t)));
        let header = format!(
            "{}{}{}{}action {}({}){returns}",
            access(&d.access),
            word(d.is_abstract, "abstract"),
            word(d.is_override, "override"),
            word(d.is_static, "static"),
            d.name.text,
            join(&d.params, param_text)
        );
        let Some(body) = &d.body else {
            self.line(decl.header, depth, &header);
            self.indented_notes(&decl.notes, depth, bound);
            return;
        };
        self.line(decl.header, depth, &(header + ":"));
        self.suite(&decl.notes, depth, bound, |p, end| {
            if body.is_empty() {
                p.raw_line(u32::MAX, depth + 1, "pass");
            }
            p.items(body, end, |c| c.span.start, |p, c, next| p.clause(c, depth + 1, next))
        });
    }

    fn policy(&mut self, d: &Policy, header: Span, notes: &[Note], depth: usize, bound: u32) {
        if !d.grouped {
            let rule = d.rules.first().map_or(String::new(), rule_text);
            self.line(header, depth, &format!("{} {rule}", d.kind.keyword()));
            self.indented_notes(notes, depth, bound);
            return;
        }
        self.line(header, depth, &format!("{}:", d.kind.keyword()));
        self.suite(notes, depth, bound, |p, end| {
            p.items(
                &d.rules,
                end,
                |r| r.span.start,
                |p, r, next| {
                    p.line(r.header, depth + 1, &rule_text(r));
                    p.indented_notes(&r.notes, depth + 1, next);
                },
            )
        });
    }

    fn clause(&mut self, clause: &Clause, depth: usize, bound: u32) {
        let col = depth * STEP;
        let text = match &clause.kind {
            ClauseKind::Policy(d) => return self.policy(d, clause.header, &clause.notes, depth, bound),
            ClauseKind::Claim(d) => claim_text(d, col),
            ClauseKind::Pass => "pass".into(),
            ClauseKind::AcceptsIf(e) => with_formula("accepts if".into(), e, "", col),
            ClauseKind::RejectsIf(e) => with_formula("rejects if".into(), e, "", col),
            ClauseKind::Returns(d) => returns_text(d, col),
            ClauseKind::Changes(targets) if targets.is_empty() => "changes nothing".into(),
            ClauseKind::Changes(targets) => wrapped("changes only ".into(), targets, location_text, col),
            ClauseKind::Invokes(d) => {
                let mut head = d.binds.as_ref().map_or(String::new(), |b| format!("binds {}: ", b.text));
                head += "invokes ";
                head += &word(d.fallible, "fallible");
                match &d.otherwise {
                    None => call_text(head, &d.call, col),
                    Some(other) => call_text(format!("{} otherwise ", call_text(head, &d.call, col)), other, col),
                }
            }
            ClauseKind::Generates(call) => call_text("generates ".into(), call, col),
            ClauseKind::Only { verb, allowed, among } => {
                let text = wrapped(format!("{} only ", verb.keyword()), allowed, print_pattern, col);
                if among.is_empty() {
                    text
                } else {
                    wrapped(format!("{text} among "), among, print_pattern, col)
                }
            }
            ClauseKind::OnlyWhile { verb, pattern, condition } => {
                let head = format!("{} {} only while", verb.keyword(), print_pattern(pattern));
                with_formula(head, condition, "", col)
            }
            ClauseKind::Never { verb, patterns } => {
                wrapped(format!("never {} ", verb.keyword()), patterns, print_pattern, col)
            }
        };
        self.line(clause.header, depth, &text);
        self.indented_notes(&clause.notes, depth, bound);
    }
}

// ---- Statement fragments ----

fn pad(n: usize) -> String {
    " ".repeat(n)
}
/// An optional modifier with its separating space.
fn word(present: bool, text: &str) -> String {
    if present {
        format!("{text} ")
    } else {
        String::new()
    }
}
fn access(a: &Option<Access>) -> String {
    a.as_ref().map_or(String::new(), |a| format!("{} ", a.kind.keyword()))
}
fn join<T>(items: &[T], text: impl Fn(&T) -> String) -> String {
    items.iter().map(text).collect::<Vec<_>>().join(", ")
}
/// Columns used by the last line of `text`, whose first line starts at `col`.
fn last_width(text: &str, col: usize) -> usize {
    match text.rfind('\n') {
        Some(i) => text[i + 1..].chars().count(),
        None => col + text.chars().count(),
    }
}
/// Append a comma-separated list, breaking after commas when it is too long.
fn wrapped<T>(head: String, items: &[T], text: fn(&T) -> String, col: usize) -> String {
    let mut out = head;
    for (i, item) in items.iter().enumerate() {
        let item = text(item);
        if i > 0 {
            out.push(',');
            if last_width(&out, col) + 2 + item.chars().count() > WIDTH {
                out.push('\n');
                out.push_str(&pad(col + STEP));
            } else {
                out.push(' ');
            }
        }
        out.push_str(&item);
    }
    out
}
/// `head formula tail`, moving the formula to its own line when it does not fit.
fn with_formula(head: String, e: &Expr, tail: &str, col: usize) -> String {
    formula_at(head, e, Level::Formula, tail, col)
}
fn formula_at(head: String, e: &Expr, level: Level, tail: &str, col: usize) -> String {
    let one = flat(e, level);
    if !stacked(e) && last_width(&head, col) + 1 + one.chars().count() + tail.len() <= WIDTH {
        return format!("{head} {one}{tail}");
    }
    let inner = col + STEP;
    format!("{head}\n{}{}{tail}", pad(inner), broken(e, level, inner))
}
fn claim_text(d: &Claim, col: usize) -> String {
    let head = format!("{}{}", access(&d.access), d.kind.keyword());
    let is_static = if d.is_static { " static" } else { "" };
    match &d.name {
        Some(name) => with_formula(format!("{head}{is_static} {name} :="), &d.formula, "", col),
        // Without `:=` nothing invites a break before the formula, so break inside it.
        None => format!("{head} {}", inline(&d.formula, last_width(&head, col) + 1, col)),
    }
}
fn inline(e: &Expr, at: usize, col: usize) -> String {
    let one = flat(e, Level::Formula);
    if !stacked(e) && at + one.chars().count() <= WIDTH {
        one
    } else {
        broken(e, Level::Formula, col + STEP)
    }
}
fn returns_text(d: &Returns, col: usize) -> String {
    let mut text = match &d.kind {
        ReturnKind::Some { name, element } => format!("returns some {}: {}", name.text, element_text(element)),
        ReturnKind::All(binder) => format!("returns all {}", binder_text(binder)),
    };
    // Beside a filter, everything that could contain a bare `if` is parenthesized.
    let mut level = Level::Formula;
    if let Some(filter) = &d.filter {
        level = Level::Or;
        text = formula_at(text + " where", filter, level, "", col);
    }
    if let Some(case) = &d.case {
        text = formula_at(text + " if", case, level, "", col);
    }
    text
}
fn call_text(head: String, c: &Call, col: usize) -> String {
    let text = format!("{head}{}({})", c.callee, join(&c.args, print_expr));
    match &c.condition {
        None => text,
        Some(e) => with_formula(text + " while", e, "", col),
    }
}
fn rule_text(r: &Rule) -> String {
    let subject = match &r.subject {
        Subject::Tree => "tree".into(),
        Subject::Selector(s) => selector_text(s),
    };
    let at = r.at.as_ref().map_or(String::new(), |a| format!(" at {a}"));
    format!("{subject} {} {}{at}", r.verb.keyword(), selector_text(&r.target))
}
fn selector_text(s: &Selector) -> String {
    let pattern = print_pattern(&s.pattern);
    if s.except.is_empty() {
        pattern
    } else {
        format!("({pattern} except {})", join(&s.except, print_pattern))
    }
}
fn location_text(l: &Location) -> String {
    match &l.kind {
        LocationKind::Attribute { target, args } => format!("{target}({})", join(args, target_text)),
        LocationKind::New(path) => format!("new {path}"),
        LocationKind::NewResult => "new(result)".into(),
    }
}
fn inventory_text(i: &Inventory) -> String {
    match &i.kind {
        InventoryKind::Methods => "action *".into(),
        InventoryKind::Descendants(parent) => format!("entity *({parent})"),
    }
}
fn target_text(t: &Target) -> String {
    match &t.kind {
        TargetKind::Any => "*".into(),
        TargetKind::Expr(e) => print_expr(e),
    }
}
fn element_text(e: &Element) -> String {
    match &e.kind {
        ElementKind::Bool => "Bool".into(),
        ElementKind::Path(p) => p.to_string(),
    }
}
fn type_text(t: &Type) -> String {
    match &t.kind {
        TypeKind::Element(e) => element_text(e),
        TypeKind::Set(e) => format!("Set[{}]", element_text(e)),
    }
}
fn param_text(p: &Param) -> String {
    match &p.kind {
        ParamKind::Receiver => "self".into(),
        ParamKind::Typed { name, ty } => format!("{}: {}", name.text, type_text(ty)),
    }
}
fn binder_text(b: &Binder) -> String {
    format!("{}({})", element_text(&b.element), b.name.text)
}
fn note_text(n: &Note) -> String {
    match &n.kind {
        NoteKind::Assumption(reason) => format!(":: assumption {}", quoted(&reason.value)),
        NoteKind::Evidence { exhaustive, check } => {
            format!(":: evidence {}{}", if *exhaustive { "exhaustive " } else { "" }, check_text(check))
        }
        NoteKind::RequiresEvidence(checks) => {
            let checks: Vec<String> = checks.iter().map(check_text).collect();
            format!(":: requires evidence {}", checks.join(" or "))
        }
    }
}
fn check_text(c: &Check) -> String {
    let value = |v: &Value| match &v.kind {
        ValueKind::String(s) => quoted(s),
        ValueKind::Number(n) => n.to_string(),
        ValueKind::Any => "*".into(),
        ValueKind::Rest => "...".into(),
    };
    format!("{}({})", c.kind.keyword(), join(&c.args, value))
}
fn quoted(value: &str) -> String {
    let mut out = String::from("\"");
    for c in value.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

// ---- Formulas ----

/// What a position accepts without parentheses, loosest first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Level {
    Formula,
    Or,
    And,
    Relation,
    Compared,
    Observed,
    Term,
}

fn level_of(e: &Expr) -> Level {
    match &e.kind {
        // Quantifiers and temporal prefixes swallow everything to their right, so as an operand
        // they are parenthesized even in last position.
        ExprKind::If { .. } | ExprKind::Quantified { .. } | ExprKind::Temporal(..) => Level::Formula,
        ExprKind::Or(_) => Level::Or,
        ExprKind::And(_) => Level::And,
        ExprKind::Invokes { .. } | ExprKind::Compare { .. } => Level::Relation,
        ExprKind::At { .. } => Level::Compared,
        _ => Level::Term,
    }
}

fn needs_parens(e: &Expr, position: Level) -> bool {
    e.parenthesized || level_of(e) < position
}

fn flat(e: &Expr, position: Level) -> String {
    let text = unparenthesized(e);
    if needs_parens(e, position) {
        format!("({text})")
    } else {
        text
    }
}

fn unparenthesized(e: &Expr) -> String {
    let args = |args: &[Expr]| join(args, print_expr);
    let chain = |items: &[Expr], op: &str, level| items.iter().map(|e| flat(e, level)).collect::<Vec<_>>().join(op);
    match &e.kind {
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::First => "first".into(),
        ExprKind::Empty => "empty".into(),
        ExprKind::Ref(r) => r.to_string(),
        ExprKind::Call { callee, args: a } => format!("{callee}({})", args(a)),
        ExprKind::Exists(path) => format!("some {path}"),
        ExprKind::Generated { effect, args: a } => format!("generated {effect}({})", args(a)),
        ExprKind::Not(e) => format!("!{}", flat(e, Level::Term)),
        // The construct brings its own parentheses.
        ExprKind::Observe(o, e) => format!("{}({})", o.keyword(), unparenthesized(e)),
        ExprKind::Temporal(t, e) => format!("{} {}", t.keyword(), print_expr(e)),
        ExprKind::At { expr, side, event } => {
            format!("{} {} {}", flat(expr, Level::Observed), side.keyword(), event.text)
        }
        ExprKind::Compare { op, left, right } => {
            format!("{} {} {}", flat(left, Level::Compared), op.symbol(), flat(right, Level::Compared))
        }
        ExprKind::Invokes { caller, callee } => format!("{} invokes {}", print_pattern(caller), print_pattern(callee)),
        ExprKind::And(items) => chain(items, " and ", Level::Relation),
        ExprKind::Or(items) => chain(items, " or ", Level::And),
        ExprKind::If { consequent, condition } => {
            format!("{} if {}", flat(consequent, Level::Or), print_expr(condition))
        }
        ExprKind::Quantified { body, .. } => format!("{} {}", quantifier_text(e), print_expr(body)),
    }
}

fn quantifier_text(e: &Expr) -> String {
    let ExprKind::Quantified { quantifier, domain, .. } = &e.kind else { return String::new() };
    let quantifier = match quantifier {
        Quantifier::All => "for all",
        Quantifier::Some => "for some",
        Quantifier::Unique => "for some unique",
    };
    let domain = match &domain.kind {
        DomainKind::Binder(b) => binder_text(b),
        DomainKind::Receiver => "self".into(),
        DomainKind::Method { name, owner: None } => format!("action {}", name.text),
        DomainKind::Method { name, owner: Some(o) } => format!("action {} in {o}", name.text),
        DomainKind::Step { name, pattern } => format!("step {} of {}", name.text, print_pattern(pattern)),
        DomainKind::Event { name, effect, params } => {
            format!("event {} of {effect}({})", name.text, join(params, |p| p.text.clone()))
        }
    };
    format!("{quantifier} {domain}:")
}

/// Directly nested quantifiers read better on a line each, even when they would fit on one.
fn stacked(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Quantified { body, .. }
        if !body.parenthesized && matches!(body.kind, ExprKind::Quantified { .. }))
}

/// Print over several lines. Every break follows a token that continues the logical line, and
/// every new line starts at `col` or deeper, which the caller keeps right of the statement.
fn broken(e: &Expr, position: Level, col: usize) -> String {
    let one = flat(e, position);
    if !stacked(e) && col + one.chars().count() <= WIDTH {
        return one;
    }
    let chain = |items: &[Expr], op: &str, level| {
        let separator = format!(" {op}\n{}", pad(col));
        items.iter().map(|e| broken(e, level, col)).collect::<Vec<_>>().join(&separator)
    };
    let text = match &e.kind {
        ExprKind::Quantified { body, .. } => {
            let inner = col + STEP;
            format!("{}\n{}{}", quantifier_text(e), pad(inner), broken(body, Level::Formula, inner))
        }
        ExprKind::Temporal(t, inner) => format!("{} {}", t.keyword(), broken(inner, Level::Formula, col)),
        ExprKind::And(items) => chain(items, "and", Level::Relation),
        ExprKind::Or(items) => chain(items, "or", Level::And),
        ExprKind::If { consequent, condition } => {
            format!("{} if\n{}{}", broken(consequent, Level::Or, col), pad(col), broken(condition, Level::Formula, col))
        }
        ExprKind::Compare { op, left, right } => format!(
            "{} {}\n{}{}",
            broken(left, Level::Compared, col),
            op.symbol(),
            pad(col),
            broken(right, Level::Compared, col)
        ),
        _ => return one,
    };
    if needs_parens(e, position) {
        format!("({text})")
    } else {
        text
    }
}
