//! Canonical text of Core formulas and patterns. It depends only on what names resolve to, not
//! on import aliases, spacing or redundant parentheses.

use crate::core::*;

/// Binding strength, loosest first.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Level {
    Formula,
    Or,
    And,
    Invokes,
    Compare,
    At,
    Unary,
}

impl Model {
    pub fn expr_text(&self, e: &Expr) -> String {
        self.at_level(e, Level::Formula)
    }

    pub fn ty_text(&self, ty: &Ty) -> String {
        match ty {
            Ty::Bool => "Bool".into(),
            Ty::Named(t) => self.ty(*t).path.clone(),
            Ty::Set(t) => format!("Set[{}]", self.ty_text(t)),
            Ty::Method => "action".into(),
            Ty::Step => "step".into(),
            Ty::Event(e) => format!("event of {}", self.effect(*e).path),
        }
    }

    fn name(&self, v: VarId) -> &str {
        &self.var(v).name
    }

    fn binder(&self, v: VarId) -> String {
        format!("{}({})", self.ty_text(&self.var(v).ty), self.name(v))
    }

    fn list(&self, items: &[Expr]) -> String {
        items.iter().map(|e| self.expr_text(e)).collect::<Vec<_>>().join(", ")
    }

    fn at_level(&self, e: &Expr, wanted: Level) -> String {
        let (level, text) = self.leveled(e);
        if level < wanted {
            format!("({text})")
        } else {
            text
        }
    }

    fn leveled(&self, e: &Expr) -> (Level, String) {
        let f = |e: &Expr| self.expr_text(e);
        let word = |q: &Quantifier| match q {
            Quantifier::All => "for all",
            Quantifier::Some => "for some",
            Quantifier::Unique => "for some unique",
        };
        let join = |items: &[Expr], op: &str, level| {
            items.iter().map(|e| self.at_level(e, level)).collect::<Vec<_>>().join(op)
        };
        let compare = |a, op, b| {
            (Level::Compare, format!("{} {op} {}", self.at_level(a, Level::At), self.at_level(b, Level::At)))
        };
        match &e.kind {
            ExprKind::Bool(b) => (Level::Unary, b.to_string()),
            ExprKind::Variant(t, i) => {
                let TypeKind::Enum(variants) = &self.ty(*t).kind else { unreachable!("a variant of an enum") };
                (Level::Unary, format!("{}.{}", self.ty(*t).path, variants[*i]))
            }
            ExprKind::Participant(t) => (Level::Unary, self.ty(*t).path.clone()),
            ExprKind::Var(v) => (Level::Unary, self.name(*v).into()),
            ExprKind::Read(r, args) => {
                let r = self.relation(*r);
                let has_receiver = matches!(r.scope, RelationScope::Instance | RelationScope::Participant);
                let (receiver, rest) = args.split_at(usize::from(has_receiver));
                let target = self.member_text(&r.path, r.mutable, receiver.first());
                (Level::Unary, format!("{target}({})", self.list(rest)))
            }
            ExprKind::Given(g, receiver) => {
                let g = self.given(*g);
                (Level::Unary, self.member_text(&g.path, g.mutable, receiver.as_deref()))
            }
            ExprKind::First => (Level::Unary, "first".into()),
            ExprKind::Empty => (Level::Unary, "empty".into()),
            ExprKind::Exists(t) => (Level::Unary, format!("(some {})", self.ty(*t).path)),
            ExprKind::Not(inner) => match &inner.kind {
                ExprKind::Eq(a, b) => compare(a, "!=", b),
                _ => (Level::Unary, format!("!{}", self.at_level(inner, Level::Unary))),
            },
            ExprKind::And(items) => (Level::And, join(items, " and ", Level::Invokes)),
            ExprKind::Or(items) => (Level::Or, join(items, " or ", Level::And)),
            ExprKind::Implies(g, p) => {
                (Level::Formula, format!("{} if {}", self.at_level(p, Level::Or), self.at_level(g, Level::Or)))
            }
            ExprKind::Eq(a, b) => compare(a, "=", b),
            ExprKind::Contains(a, b) => compare(a, "contains", b),
            ExprKind::Collect { element, filter } => {
                (Level::Unary, format!("{{{} where {}}}", self.binder(*element), f(filter)))
            }
            ExprKind::Quantified(q, v, body) => {
                let domain = match self.var(*v).role {
                    VarRole::Receiver => "self".into(),
                    _ => self.binder(*v),
                };
                (Level::Formula, format!("{} {domain}: {}", word(q), f(body)))
            }
            ExprKind::Old(e) => (Level::Unary, format!("old({})", f(e))),
            ExprKind::New(e) => (Level::Unary, format!("new({})", f(e))),
            ExprKind::Enters(e) => (Level::Unary, format!("enters({})", f(e))),
            ExprKind::Leaves(e) => (Level::Unary, format!("leaves({})", f(e))),
            ExprKind::Generated { effect, args, .. } => {
                (Level::Unary, format!("generated {}({})", self.effect(*effect).path, self.list(args)))
            }
            ExprKind::Temporal(t, e) => (Level::Formula, format!("{} {}", t.keyword(), self.at_level(e, Level::Unary))),
            ExprKind::ForStep { quantifier, step, pattern, body } => (
                Level::Formula,
                format!("{} step {} of {}: {}", word(quantifier), self.name(*step), pattern.text, f(body)),
            ),
            ExprKind::ForEvent { quantifier, event, effect, payload, body } => {
                let payload: Vec<_> = payload.iter().map(|p| self.name(*p)).collect();
                let of = format!("{}({})", self.effect(*effect).path, payload.join(", "));
                (Level::Formula, format!("{} event {} of {of}: {}", word(quantifier), self.name(*event), f(body)))
            }
            ExprKind::ForMethod { quantifier, method, domain, body } => {
                let of = match domain {
                    MethodDomain::All => String::new(),
                    MethodDomain::Owner(o) => format!(" in {}", self.owner(*o).path),
                    MethodDomain::Receiver(e) => format!(" in {}", f(e)),
                };
                (Level::Formula, format!("{} action {}{of}: {}", word(quantifier), self.name(*method), f(body)))
            }
            ExprKind::At(side, v, e) => {
                (Level::At, format!("{} {} {}", self.at_level(e, Level::Unary), side.keyword(), self.name(*v)))
            }
            ExprKind::Invokes(a, b) => (Level::Invokes, format!("{} invokes {}", a.text, b.text)),
        }
    }

    /// `receiver.~name`, or the full path without a receiver.
    pub(crate) fn member_text(&self, path: &str, mutable: bool, receiver: Option<&Expr>) -> String {
        let (owner, name) = path.rsplit_once('.').unwrap_or(("", path));
        let name = format!("{}{name}", if mutable { "~" } else { "" });
        match receiver {
            Some(r) => format!("{}.{name}", self.at_level(r, Level::Unary)),
            None if owner.is_empty() => name,
            None => format!("{owner}.{name}"),
        }
    }

    fn arg_text(&self, a: &Arg) -> String {
        match a {
            Arg::Any => "*".into(),
            Arg::Is(e) => self.expr_text(e),
        }
    }

    fn args_text(&self, args: &[Arg]) -> String {
        format!("({})", args.iter().map(|a| self.arg_text(a)).collect::<Vec<_>>().join(", "))
    }

    pub(crate) fn pattern_text(&self, kind: &PatternKind) -> String {
        match kind {
            PatternKind::Any => "*".into(),
            PatternKind::Environment => "environment".into(),
            PatternKind::Receiver(v) | PatternKind::Variable(v) => self.name(*v).into(),
            PatternKind::Owner(o) => match self.owner(*o).path.as_str() {
                "" => "root".into(),
                path => path.into(),
            },
            PatternKind::Members(o) => match self.owner(*o).path.as_str() {
                "" => "root.*".into(),
                path => format!("{path}.*"),
            },
            PatternKind::ReceiverMembers(e) => format!("{}.*", self.expr_text(e)),
            PatternKind::Method { slot, within, receiver, args } => {
                let slot = self.slot(*slot);
                let owner = match (receiver, within) {
                    (Some(e), _) => self.expr_text(e),
                    (None, Some(t)) => self.ty(*t).path.clone(),
                    (None, None) => self.owner(slot.owner).path.clone(),
                };
                let args = args.as_ref().map(|a| self.args_text(a)).unwrap_or_default();
                format!("{owner}.{}{args}", slot.name)
            }
            PatternKind::Relation { relation, within, args } => {
                let r = self.relation(*relation);
                let name = r.path.rsplit('.').next().unwrap_or_default();
                let mark = if r.mutable { "~" } else { "" };
                let has_receiver = matches!(r.scope, RelationScope::Instance | RelationScope::Participant);
                let (receiver, rest) = args.split_at(usize::from(has_receiver && !args.is_empty()));
                let owner = match (receiver.first(), within) {
                    (Some(Arg::Is(e)), _) => self.expr_text(e),
                    (_, Some(t)) => self.ty(*t).path.clone(),
                    _ => self.owner(r.owner).path.clone(),
                };
                format!("{owner}.{mark}{name}{}", self.args_text(rest))
            }
            PatternKind::Effect { effect, args } => {
                format!("{}{}", self.effect(*effect).path, args.as_ref().map(|a| self.args_text(a)).unwrap_or_default())
            }
            PatternKind::Inactive => "(inactive)".into(),
        }
    }

    pub(crate) fn selector_text(&self, s: &Selector) -> String {
        if s.except.is_empty() {
            return s.pattern.text.clone();
        }
        format!("({} except {})", s.pattern.text, patterns(&s.except))
    }

    pub(crate) fn location_text(&self, l: &Location) -> String {
        match l {
            Location::NewResult => "new(result)".into(),
            Location::New(t) => format!("new {}", self.ty(*t).path),
            Location::Relation { relation, args } => {
                self.pattern_text(&PatternKind::Relation { relation: *relation, within: None, args: args.clone() })
            }
        }
    }

    pub(crate) fn call_text(&self, c: &Call) -> String {
        let slot = self.slot(c.slot);
        let owner = match &c.receiver {
            Some(e) => self.expr_text(e),
            None => self.owner(slot.owner).path.clone(),
        };
        let condition = c.condition.as_ref().map(|e| format!(" while {}", self.expr_text(e))).unwrap_or_default();
        format!("{owner}.{}({}){condition}", slot.name, self.list(&c.args))
    }

    /// `Owner.name(a: T, b: U) returns V`. Together with a clause's text it fixes the meaning of
    /// the clause.
    pub fn signature(&self, m: &Method) -> String {
        let params: Vec<_> =
            m.params.iter().map(|p| format!("{}: {}", self.name(*p), self.ty_text(&self.var(*p).ty))).collect();
        let result = m.result.map(|r| format!(" returns {}", self.ty_text(&self.var(r).ty))).unwrap_or_default();
        format!("{}({}){result}", m.path, params.join(", "))
    }
}

pub(crate) fn patterns(items: &[Pattern]) -> String {
    items.iter().map(|p| p.text.as_str()).collect::<Vec<_>>().join(", ")
}
