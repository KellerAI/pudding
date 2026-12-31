//! Resolves and types formulas, references and selectors into Core.
//!
//! Text is always read in the scope of its author, but possibly on behalf of an heir: then roles
//! mean what the heir binds and members resolve to the heir's realizations.

use crate::codes;
use crate::core::*;
use crate::design::Env;
use crate::elab::Elab;
use crate::symbols::{Id, Kind};
use pudding_syntax::ast::{
    self, Element, ElementKind, Ident, Name, Path, Root, Target, TargetKind, TypeKind as AstType,
};
use pudding_util::Span;
use std::rc::Rc;

/// What `self` denotes.
#[derive(Clone, Copy, Debug)]
pub(crate) enum This {
    /// Nothing, for this reason.
    None(&'static str),
    Object(VarId),
    Model(Id),
    /// In the policies of an effect suite: the effect.
    Effect(Id),
}

pub(crate) const FILE_SCOPE: &str = "file scope has no `self`";
const STATIC: &str = "a static declaration has no implicit `self`";
pub(crate) const PARTICIPANT: &str = "a finite entity has static facts only, so there is no `self`";

#[derive(Clone)]
pub(crate) struct Ctx {
    /// The container the text is written in.
    pub scope: Id,
    pub env: Rc<Env>,
    /// The entity or model on whose behalf the text is read.
    pub heir: Option<Id>,
    pub this: This,
    /// The implicit participant of static facts in a finite entity.
    pub participant: Option<VarId>,
    pub locals: Vec<(String, VarId)>,
    /// Names of merged declarations that a new variable must not repeat in reports.
    pub reserved: Vec<String>,
    pub result: Option<VarId>,
}

impl Ctx {
    pub fn is_static(&self) -> bool {
        matches!(self.this, This::None(STATIC))
    }
    pub fn make_static(&mut self) {
        self.this = This::None(STATIC);
    }
}

/// What a reference denotes.
#[derive(Clone, Debug)]
pub(crate) enum Res {
    Value(Expr),
    /// A file or model.
    Space(Id),
    Type(Id),
    Effect(Id),
    /// An attribute, state or method; `ty` is the entity type it was found through.
    Member {
        id: Id,
        ty: Option<Id>,
        receiver: Option<Expr>,
    },
    MethodVar(VarId),
    Inactive(Id),
}

pub(crate) fn expr(kind: ExprKind, ty: Ty, span: Span) -> Expr {
    Expr { kind, ty, flags: Flags::default(), span }
}

/// Whether a selector may name declarations that are not active.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Dormant {
    Allowed,
    Rejected,
}

impl<'a> Elab<'a> {
    // ---- Variables ----

    pub fn new_var(&mut self, name: &str, ty: Ty, role: VarRole) -> VarId {
        self.m.vars.push(Var { name: name.to_string(), ty, role });
        VarId(self.m.vars.len() as u32 - 1)
    }

    pub fn var_expr(&self, v: VarId, span: Span) -> Expr {
        expr(ExprKind::Var(v), self.m.var(v).ty.clone(), span)
    }

    /// Introduce a local name, which must not hide another one.
    pub fn bind(&mut self, cx: &mut Ctx, name: &Ident, ty: Ty, role: VarRole) -> VarId {
        self.check_fresh(cx, name);
        let mut shown = name.text.clone();
        while role != VarRole::Param && cx.reserved.contains(&shown) {
            shown.push('\'');
        }
        let v = self.new_var(&shown, ty, role);
        cx.locals.push((name.text.clone(), v));
        v
    }

    pub fn check_fresh(&mut self, cx: &Ctx, name: &Ident) {
        let local = cx.locals.iter().any(|(n, _)| *n == name.text);
        let outer = self.d.syms.first(cx.scope, &[&name.text]).is_some_and(|(id, _)| {
            let s = &self.d.syms.syms[id];
            let owner = s.parent.map(|p| self.d.syms.syms[p].kind);
            s.kind != Kind::Claim && owner != Some(Kind::Entity)
        });
        if local || outer {
            let message = format!("`{}` hides a name that is already visible here", name.text);
            self.error(codes::SHADOWING, name.span, message);
        }
    }

    // ---- Types ----

    pub fn element(&mut self, cx: &Ctx, e: &Element) -> Option<Ty> {
        match &e.kind {
            ElementKind::Bool => Some(Ty::Bool),
            ElementKind::Path(p) => self.type_path(cx, p).map(|id| Ty::Named(self.types[&id])),
        }
    }

    pub fn ty(&mut self, cx: &Ctx, t: &ast::Type) -> Option<Ty> {
        match &t.kind {
            AstType::Element(e) => self.element(cx, e),
            AstType::Set(e) => Some(Ty::Set(Box::new(self.element(cx, e)?))),
        }
    }

    /// An active entity or enum, after role substitution.
    pub fn type_path(&mut self, cx: &Ctx, p: &Path) -> Option<Id> {
        let id = self.path(cx, p)?;
        if !matches!(self.kind(id), Kind::Entity | Kind::Enum) {
            let message = format!("`{p}` is {}, not a type", self.kind(id).one());
            self.error(codes::WRONG_KIND, p.span, message);
            return None;
        }
        self.require_active(id, p.span)
    }

    pub fn effect_path(&mut self, cx: &Ctx, p: &Path) -> Option<Id> {
        let id = self.path(cx, p)?;
        if self.kind(id) != Kind::Effect {
            let message = format!("`{p}` is {}, not an effect", self.kind(id).one());
            self.error(codes::WRONG_KIND, p.span, message);
            return None;
        }
        self.require_active(id, p.span)
    }

    pub fn require_active(&mut self, id: Id, span: Span) -> Option<Id> {
        if self.d.active[id] {
            return Some(id);
        }
        let message =
            format!("`{}` is not active in this design; include the model that declares it", self.d.syms.syms[id].path);
        self.error(codes::INACTIVE_REFERENCE, span, message);
        None
    }

    fn path(&mut self, cx: &Ctx, p: &Path) -> Option<Id> {
        let names: Vec<&str> = p.segments.iter().map(|s| s.text.as_str()).collect();
        let found = self.d.syms.first(cx.scope, &names);
        let mut at = found.map(|(id, used)| (self.implementation(cx, id), used));
        while let Some((id, used)) = at.filter(|(_, used)| *used < names.len()) {
            let next = self.lookup(id, names[used]);
            at = next.map(|id| (self.implementation(cx, id), used + 1));
        }
        if at.is_none() {
            self.error(codes::UNRESOLVED_NAME, p.span, format!("no declaration `{p}` is visible here"));
        }
        at.map(|(id, _)| id)
    }

    /// A member by name; for an entity the nearest one on its line of ancestors.
    pub fn lookup(&self, owner: Id, name: &str) -> Option<Id> {
        match self.kind(owner) {
            Kind::Entity => self.d.ancestors(owner).find_map(|a| self.d.syms.member(a, name)),
            _ => self.d.syms.member(owner, name),
        }
    }

    pub fn kind(&self, id: Id) -> Kind {
        self.d.syms.syms[id].kind
    }

    pub fn id_of(&self, ty: &Ty) -> Option<Id> {
        match ty {
            Ty::Named(t) => Some(self.type_ids[t.index()]),
            _ => None,
        }
    }

    /// A value of type `arg` may stand where `param` is expected.
    pub fn fits(&self, arg: &Ty, param: &Ty) -> bool {
        match (arg, param) {
            (Ty::Named(a), Ty::Named(b)) => self.m.is_subtype(*a, *b),
            (Ty::Set(a), Ty::Set(b)) => self.fits(a, b),
            _ => arg == param,
        }
    }

    // ---- References ----

    fn marker(&mut self, name: &Name, declared: bool, what: &str) -> Option<()> {
        if name.mutable == declared {
            return Some(());
        }
        let message = match declared {
            true => format!("{what} `{}` depends on the world, so refer to it as `~{}`", name.text, name.text),
            false => format!("{what} `{}` carries no marker; drop the `~`", name.text),
        };
        self.error(codes::MARKER, name.span, message);
        None
    }

    fn marker_of(&mut self, name: &Name, id: Id) -> Option<()> {
        let word = self.kind(id).word();
        self.marker(name, self.d.syms.mutable(id), word)
    }

    pub fn receiver(&mut self, cx: &Ctx, span: Span) -> Option<Res> {
        match cx.this {
            This::Object(v) => Some(Res::Value(self.var_expr(v, span))),
            This::Model(m) => Some(Res::Space(m)),
            This::Effect(e) => Some(Res::Effect(e)),
            This::None(why) => {
                self.error(codes::NO_RECEIVER, span, format!("`self` denotes nothing here: {why}"));
                None
            }
        }
    }

    pub fn reference(&mut self, cx: &Ctx, r: &ast::Ref) -> Option<Res> {
        let mut rest = r.members.as_slice();
        let mut at = match &r.root {
            Root::Receiver => self.receiver(cx, r.span)?,
            Root::Result => match cx.result {
                Some(v) => Res::Value(self.var_expr(v, r.span)),
                None => {
                    let message = "`result` is not available here; it exists in the exit promises and goals of an action that returns a value";
                    self.error(codes::RESULT_UNAVAILABLE, r.span, message.into());
                    return None;
                }
            },
            Root::Name(n) => {
                if let Some((_, v)) = cx.locals.iter().rev().find(|(name, _)| *name == n.text) {
                    let v = *v;
                    self.marker(n, false, "the variable")?;
                    match self.m.var(v).ty {
                        Ty::Method => Res::MethodVar(v),
                        Ty::Step | Ty::Event(_) => {
                            let message = format!("`{}` names an occurrence; use it after `before` or `after`", n.text);
                            self.error(codes::NOT_A_VALUE, n.span, message);
                            return None;
                        }
                        _ => Res::Value(self.var_expr(v, n.span)),
                    }
                } else {
                    let names: Vec<&str> = std::iter::once(n).chain(rest).map(|n| n.text.as_str()).collect();
                    let Some((id, used)) = self.d.syms.first(cx.scope, &names) else {
                        self.error(
                            codes::UNRESOLVED_NAME,
                            n.span,
                            format!("nothing named `{}` is visible here", n.text),
                        );
                        return None;
                    };
                    for name in std::iter::once(n).chain(rest).take(used - 1) {
                        self.marker(name, false, "a namespace")?;
                    }
                    let name = if used > 1 { &rest[used - 2] } else { n };
                    rest = &rest[used - 1..];
                    let owner = self.d.syms.syms[id].parent;
                    if owner.is_some_and(|o| self.kind(o) == Kind::Entity) {
                        let owner = &self.d.syms.syms[owner.expect("checked")].name;
                        let qualified = match self.d.syms.is_static(id) {
                            true => format!("{owner}.{n}"),
                            false => format!("self.{n}"),
                        };
                        let message = format!("`{}` belongs to entity `{owner}`; write `{qualified}`", n.text);
                        self.error(codes::NO_RECEIVER, n.span, message);
                        return None;
                    }
                    self.enter(cx, id, name)?
                }
            }
        };
        for name in rest {
            at = self.step(cx, at, name)?;
        }
        Some(at)
    }

    /// The meaning of a declaration reached without a value.
    fn enter(&mut self, cx: &Ctx, id: Id, name: &Name) -> Option<Res> {
        self.marker_of(name, id)?;
        let id = self.implementation(cx, id);
        // An inactive container may still lead to an active declaration.
        if !self.d.active[id] && !matches!(self.kind(id), Kind::File | Kind::Model) {
            return Some(Res::Inactive(id));
        }
        match self.kind(id) {
            Kind::File | Kind::Model => Some(Res::Space(id)),
            Kind::Entity | Kind::Enum => Some(Res::Type(id)),
            Kind::Effect => Some(Res::Effect(id)),
            Kind::Given => self.given_value(cx, id, None, None, name.span).map(Res::Value),
            Kind::Attribute | Kind::State | Kind::Method => Some(Res::Member { id, ty: None, receiver: None }),
            Kind::Claim => {
                self.error(codes::NOT_A_VALUE, name.span, format!("`{}` is a claim; claims cannot be read", name.text));
                None
            }
        }
    }

    fn step(&mut self, cx: &Ctx, at: Res, name: &Name) -> Option<Res> {
        let missing = |s: &mut Self, owner: &str| {
            s.error(codes::UNRESOLVED_NAME, name.span, format!("`{owner}` has no member `{}`", name.text));
            None
        };
        match at {
            Res::Space(owner) => match self.d.syms.member(owner, &name.text) {
                Some(id) if self.kind(owner) != Kind::File || self.d.syms.syms[id].parent == Some(owner) => {
                    self.enter(cx, id, name)
                }
                // Names a module merely imports are not re-exported.
                _ => missing(
                    self,
                    if self.d.syms.syms[owner].path.is_empty() { "the file" } else { &self.d.syms.syms[owner].path },
                ),
            },
            Res::Type(ty) if self.kind(ty) == Kind::Enum => {
                let t = self.types[&ty];
                let TypeKind::Enum(variants) = &self.m.ty(t).kind else { unreachable!("enum symbol") };
                match variants.iter().position(|v| *v == name.text) {
                    Some(i) => {
                        self.marker(name, false, "the value")?;
                        Some(Res::Value(expr(ExprKind::Variant(t, i), Ty::Named(t), name.span)))
                    }
                    None => missing(self, &self.d.syms.syms[ty].path),
                }
            }
            Res::Type(ty) => match self.lookup(ty, &name.text) {
                Some(id) => self.member(cx, id, ty, None, name),
                None => missing(self, &self.d.syms.syms[ty].path),
            },
            Res::Value(value) => {
                let ty = self.id_of(&value.ty).filter(|t| self.kind(*t) == Kind::Entity);
                match ty.map(|ty| (ty, self.lookup(ty, &name.text))) {
                    Some((ty, Some(id))) => self.member(cx, id, ty, Some(value), name),
                    _ => missing(self, &self.m.ty_text(&value.ty)),
                }
            }
            Res::Member { id, .. } => {
                let s = &self.d.syms.syms[id];
                let message = format!("{} `{}` has no members", s.kind.word(), s.name);
                self.error(codes::UNRESOLVED_NAME, name.span, message);
                None
            }
            Res::Effect(id) | Res::Inactive(id) if self.kind(id) == Kind::Effect => {
                missing(self, self.d.syms.syms[id].name)
            }
            Res::Inactive(id) => match self.lookup(id, &name.text) {
                Some(id) => {
                    self.marker_of(name, id)?;
                    Some(Res::Inactive(id))
                }
                None => missing(self, &self.d.syms.syms[id].path),
            },
            Res::Effect(_) | Res::MethodVar(_) => missing(self, "this name"),
        }
    }

    fn member(&mut self, cx: &Ctx, id: Id, ty: Id, receiver: Option<Expr>, name: &Name) -> Option<Res> {
        self.marker_of(name, id)?;
        match self.kind(id) {
            Kind::Given => self.given_value(cx, id, Some(ty), receiver, name.span).map(Res::Value),
            Kind::Claim => {
                self.error(codes::NOT_A_VALUE, name.span, format!("`{}` is a claim; claims cannot be read", name.text));
                None
            }
            _ => {
                let finite = self.d.syms.entity(ty).is_some_and(|e| e.is_finite);
                if receiver.is_some() && self.d.syms.is_static(id) && !finite {
                    let message = format!("`{}` is static; qualify it with the type instead of an object", name.text);
                    self.error(codes::NO_RECEIVER, name.span, message);
                    return None;
                }
                // A static slot of an abstract type means the heir's realization.
                let (mut id, mut ty) = (id, ty);
                let heir = cx.heir.filter(|h| *h != ty && self.kind(*h) == Kind::Entity && self.d.is_subtype(*h, ty));
                if let Some(heir) =
                    heir.filter(|_| receiver.is_none() && self.d.syms.is_static(id) && self.d.syms.is_abstract(id))
                {
                    ty = heir;
                    id = self.lookup(heir, &name.text).unwrap_or(id);
                }
                Some(Res::Member { id, ty: Some(ty), receiver })
            }
        }
    }

    /// A `given` is visible in its declaring entity or model only (Q16).
    fn given_value(&mut self, cx: &Ctx, id: Id, ty: Option<Id>, receiver: Option<Expr>, span: Span) -> Option<Expr> {
        let s = &self.d.syms.syms[id];
        let owner = s.parent.expect("a given has an owner");
        if !self.d.syms.is_within(cx.scope, owner) {
            let message = format!(
                "given `{}` is shorthand of `{}` and visible only inside it",
                s.name, self.d.syms.syms[owner].path
            );
            self.error(codes::GIVEN_SCOPE, span, message);
            return None;
        }
        let finite = self.d.syms.entity(owner).is_some_and(|e| e.is_finite);
        let receiver = match (self.kind(owner), self.d.syms.is_static(id)) {
            (Kind::Entity, true) if finite => Some(self.participant(cx, ty, receiver, span)?),
            (Kind::Entity, true) | (Kind::Model, _) => {
                if receiver.is_some() {
                    self.error(
                        codes::NO_RECEIVER,
                        span,
                        format!("given `{}` is static; qualify it with the type", s.name),
                    );
                    return None;
                }
                None
            }
            _ if receiver.is_none() => {
                self.error(codes::NO_RECEIVER, span, format!("given `{}` belongs to an object", s.name));
                return None;
            }
            _ => receiver,
        };
        let element = self.given_type(id, ty)?;
        if let Some(g) = self.givens.get(&id) {
            return Some(expr(ExprKind::Given(*g, receiver.map(Box::new)), element, span));
        }
        let relation = self.relations[&id];
        let v = self.new_var("x", element.clone(), VarRole::Bound);
        let args = receiver.into_iter().chain([self.var_expr(v, span)]).collect();
        let filter = Box::new(expr(ExprKind::Read(relation, args), Ty::Bool, span));
        Some(expr(ExprKind::Collect { element: v, filter }, Ty::Set(Box::new(element)), span))
    }

    /// The participant whose static fact is meant.
    fn participant(&mut self, cx: &Ctx, ty: Option<Id>, receiver: Option<Expr>, span: Span) -> Option<Expr> {
        if receiver.is_some() {
            return receiver;
        }
        let ty = ty.expect("a finite entity");
        if !self.d.syms.is_abstract(ty) {
            let t = self.types[&ty];
            return Some(expr(ExprKind::Participant(t), Ty::Named(t), span));
        }
        if let Some(v) = cx.participant.filter(|v| self.fits(&self.m.var(*v).ty, &Ty::Named(self.types[&ty]))) {
            return Some(self.var_expr(v, span));
        }
        let message = format!(
            "`{}` is an abstract family; name one participant or quantify over them",
            self.d.syms.syms[ty].path
        );
        self.error(codes::NO_RECEIVER, span, message);
        None
    }

    // ---- Formulas ----

    pub fn formula(&mut self, cx: &Ctx, e: &ast::Expr) -> Option<Expr> {
        let e = self.expr(cx, e)?;
        self.boolean(e)
    }

    fn boolean(&mut self, e: Expr) -> Option<Expr> {
        if e.ty == Ty::Bool {
            return Some(e);
        }
        let message = format!("a formula of type Bool is needed here, but this is a {}", self.m.ty_text(&e.ty));
        self.error(codes::NOT_BOOLEAN, e.span, message);
        None
    }

    pub fn exprs(&mut self, cx: &Ctx, items: &[ast::Expr]) -> Option<Vec<Expr>> {
        // Visit all of them, so that every error is reported.
        let items: Vec<_> = items.iter().map(|e| self.expr(cx, e)).collect();
        items.into_iter().collect()
    }

    fn formulas(&mut self, cx: &Ctx, items: &[ast::Expr]) -> Option<Vec<Expr>> {
        let items: Vec<_> = items.iter().map(|e| self.formula(cx, e)).collect();
        items.into_iter().collect()
    }

    pub fn expr(&mut self, cx: &Ctx, e: &ast::Expr) -> Option<Expr> {
        use ast::ExprKind as A;
        let span = e.span;
        let boolean = |kind| Some(expr(kind, Ty::Bool, span));
        match &e.kind {
            A::Bool(b) => boolean(ExprKind::Bool(*b)),
            A::First => boolean(ExprKind::First),
            A::Empty => boolean(ExprKind::Empty),
            A::Ref(r) => {
                let res = self.reference(cx, r)?;
                self.value(res, r)
            }
            A::Call { callee, args } => {
                let res = self.reference(cx, callee)?;
                let args = self.exprs(cx, args);
                match res {
                    Res::Member { id, ty, receiver } if self.kind(id) != Kind::Method => {
                        self.read(cx, id, ty, receiver, args?, span)
                    }
                    Res::Member { .. } | Res::MethodVar(_) => {
                        let message = format!(
                            "`{callee}` is an action, which has no truth value; relate it to a call with `invokes`"
                        );
                        self.error(codes::NOT_A_VALUE, span, message);
                        None
                    }
                    Res::Inactive(id) => {
                        self.require_active(id, callee.span);
                        None
                    }
                    Res::Value(Expr { kind: ExprKind::Given(..) | ExprKind::Collect { .. }, .. }) => {
                        self.error(
                            codes::ARGUMENT_LIST,
                            span,
                            format!("`{callee}` is a given and takes no parentheses"),
                        );
                        None
                    }
                    _ => {
                        self.error(codes::NOT_A_VALUE, span, format!("`{callee}` is not a predicate"));
                        None
                    }
                }
            }
            A::Exists(p) => {
                let id = self.type_path(cx, p)?;
                if self.kind(id) == Kind::Enum {
                    self.error(
                        codes::BINDER,
                        span,
                        format!("`some {p}` asks for a live object, and an enum has no population"),
                    );
                    return None;
                }
                boolean(ExprKind::Exists(self.types[&id]))
            }
            A::Generated { effect, args } => {
                let id = self.effect_path(cx, effect)?;
                let args = self.exprs(cx, args)?;
                let params = self.effect_params(id)?;
                self.check_args(&effect.to_string(), &params, &args, span)?;
                let local = match cx.this {
                    This::Object(v) => Some(Box::new(self.var_expr(v, span))),
                    _ => None,
                };
                boolean(ExprKind::Generated { effect: self.effects[&id], args, local })
            }
            A::Not(inner) => {
                let inner = self.formula(cx, inner)?;
                boolean(ExprKind::Not(Box::new(inner)))
            }
            A::Observe(ast::Observer::New, inner) => {
                let inner = self.expr(cx, inner)?;
                if !self.m.is_ordinary(&inner.ty) {
                    let message = format!(
                        "`new` asks whether an ordinary object was introduced, not a {}",
                        self.m.ty_text(&inner.ty)
                    );
                    self.error(codes::TYPE_MISMATCH, span, message);
                    return None;
                }
                boolean(ExprKind::New(Box::new(inner)))
            }
            A::Observe(ast::Observer::Old, inner) => {
                let inner = self.expr(cx, inner)?;
                let ty = inner.ty.clone();
                Some(expr(ExprKind::Old(Box::new(inner)), ty, span))
            }
            A::Observe(o, inner) => {
                let inner = Box::new(self.formula(cx, inner)?);
                boolean(if *o == ast::Observer::Enters { ExprKind::Enters(inner) } else { ExprKind::Leaves(inner) })
            }
            A::Temporal(t, inner) => {
                let inner = self.formula(cx, inner)?;
                boolean(ExprKind::Temporal(*t, Box::new(inner)))
            }
            A::At { expr: inner, side, event } => {
                let v = cx.locals.iter().rev().find(|(n, _)| *n == event.text).map(|(_, v)| *v);
                let Some(v) = v.filter(|v| matches!(self.m.var(*v).ty, Ty::Step | Ty::Event(_))) else {
                    let message =
                        format!("`{}` after `{}` must be a step or event variable", event.text, side.keyword());
                    self.error(codes::UNRESOLVED_NAME, event.span, message);
                    return None;
                };
                let inner = self.formula(cx, inner)?;
                boolean(ExprKind::At(*side, v, Box::new(inner)))
            }
            A::Compare { op, left, right } => {
                let (left, right) = (self.expr(cx, left), self.expr(cx, right));
                self.compare(*op, left?, right?, span)
            }
            A::Invokes { caller, callee } => {
                let caller = self.pattern(cx, caller, Verb::Invokes, false, Dormant::Rejected);
                let callee = self.pattern(cx, callee, Verb::Invokes, false, Dormant::Rejected);
                boolean(ExprKind::Invokes(Box::new(caller?), Box::new(callee?)))
            }
            A::And(items) => boolean(ExprKind::And(self.formulas(cx, items)?)),
            A::Or(items) => boolean(ExprKind::Or(self.formulas(cx, items)?)),
            A::If { consequent, condition } => {
                let (p, g) = (self.formula(cx, consequent), self.formula(cx, condition));
                boolean(ExprKind::Implies(Box::new(g?), Box::new(p?)))
            }
            A::Quantified { quantifier, domain, body } => self.quantified(cx, *quantifier, domain, body, span),
        }
    }

    fn value(&mut self, res: Res, r: &ast::Ref) -> Option<Expr> {
        let (code, message) = match res {
            Res::Value(mut e) => {
                e.span = r.span;
                return Some(e);
            }
            Res::Type(id) => match self.d.syms.entity(id) {
                Some(e) if e.is_finite && !e.is_abstract => {
                    let t = self.types[&id];
                    return Some(expr(ExprKind::Participant(t), Ty::Named(t), r.span));
                }
                _ => (codes::NOT_A_VALUE, format!("`{r}` is a type, not a value")),
            },
            Res::Member { id, .. } if self.kind(id) != Kind::Method => {
                (codes::ARGUMENT_LIST, format!("`{r}` is a predicate; read it with parentheses, as in `{r}()`"))
            }
            Res::Inactive(id) => {
                self.require_active(id, r.span);
                return None;
            }
            _ => (codes::NOT_A_VALUE, format!("`{r}` does not denote a value")),
        };
        self.error(code, r.span, message);
        None
    }

    fn compare(&mut self, op: CompareOp, left: Expr, right: Expr, span: Span) -> Option<Expr> {
        let boolean = |kind| expr(kind, Ty::Bool, span);
        let (l, r) = (self.m.ty_text(&left.ty), self.m.ty_text(&right.ty));
        let related = |s: &Self, a: &Ty, b: &Ty| s.fits(a, b) || s.fits(b, a);
        if op == CompareOp::Contains {
            let fine = matches!(&left.ty, Ty::Set(t) if related(self, t, &right.ty));
            if !fine {
                self.error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!("incompatible types: `contains` needs a set and an element, not {l} and {r}"),
                );
                return None;
            }
            return Some(boolean(ExprKind::Contains(Box::new(left), Box::new(right))));
        }
        if !related(self, &left.ty, &right.ty) {
            self.error(codes::TYPE_MISMATCH, span, format!("incompatible types: {l} and {r} are never equal"));
            return None;
        }
        let eq = boolean(ExprKind::Eq(Box::new(left), Box::new(right)));
        Some(if op == CompareOp::Eq { eq } else { boolean(ExprKind::Not(Box::new(eq))) })
    }

    fn quantified(
        &mut self,
        cx: &Ctx,
        q: Quantifier,
        domain: &ast::Domain,
        body: &ast::Expr,
        span: Span,
    ) -> Option<Expr> {
        use ast::DomainKind as K;
        let mut cx = cx.clone();
        let boolean = |kind| Some(expr(kind, Ty::Bool, span));
        if q == Quantifier::Unique && !matches!(domain.kind, K::Binder(_)) {
            self.error(codes::BINDER, domain.span, "`unique` applies only to a binder such as `T(x)`".into());
            return None;
        }
        match &domain.kind {
            K::Binder(b) => {
                let ty = self.element(&cx, &b.element)?;
                let v = self.bind(&mut cx, &b.name, ty, VarRole::Bound);
                let body = self.formula(&cx, body)?;
                boolean(ExprKind::Quantified(q, v, Box::new(body)))
            }
            K::Receiver => {
                let owner = Some(cx.heir.unwrap_or(cx.scope)).filter(|_| cx.is_static());
                let owner = owner.filter(|o| self.d.syms.entity(*o).is_some_and(|e| !e.is_finite));
                let Some(owner) = owner else {
                    let message = "`self` as a binder ranges over the receivers of the enclosing entity, so it needs a static formula inside one";
                    self.error(codes::BINDER, domain.span, message.into());
                    return None;
                };
                let v = self.new_var("self", Ty::Named(self.types[&owner]), VarRole::Receiver);
                cx.this = This::Object(v);
                let body = self.formula(&cx, body)?;
                boolean(ExprKind::Quantified(q, v, Box::new(body)))
            }
            K::Method { name, owner } => {
                let domain = match owner {
                    None => MethodDomain::All,
                    Some(r) => match self.reference(&cx, r)? {
                        Res::Value(e) if self.id_of(&e.ty).is_some_and(|t| self.kind(t) == Kind::Entity) => {
                            MethodDomain::Receiver(Box::new(e))
                        }
                        Res::Type(id) | Res::Space(id) if self.owners.contains_key(&id) && self.d.active[id] => {
                            MethodDomain::Owner(self.owners[&id])
                        }
                        Res::Type(id) | Res::Space(id) | Res::Inactive(id) if !self.d.active[id] => {
                            self.require_active(id, r.span);
                            return None;
                        }
                        _ => {
                            self.error(codes::BINDER, r.span, format!("`{r}` does not own actions"));
                            return None;
                        }
                    },
                };
                let v = self.bind(&mut cx, name, Ty::Method, VarRole::Bound);
                let body = self.formula(&cx, body)?;
                boolean(ExprKind::ForMethod { quantifier: q, method: v, domain, body: Box::new(body) })
            }
            K::Step { name, pattern } => {
                let pattern = self.pattern(&cx, pattern, Verb::Invokes, false, Dormant::Rejected)?;
                let v = self.bind(&mut cx, name, Ty::Step, VarRole::Bound);
                let body = self.formula(&cx, body)?;
                boolean(ExprKind::ForStep { quantifier: q, step: v, pattern: Box::new(pattern), body: Box::new(body) })
            }
            K::Event { name, effect, params } => {
                let id = self.effect_path(&cx, effect)?;
                let types = self.effect_params(id)?;
                if types.len() != params.len() {
                    self.count(&effect.to_string(), types.len(), params.len(), domain.span);
                    return None;
                }
                let effect = self.effects[&id];
                let v = self.bind(&mut cx, name, Ty::Event(effect), VarRole::Bound);
                let payload = params.iter().zip(types).map(|(p, t)| self.bind(&mut cx, p, t, VarRole::Bound)).collect();
                let body = self.formula(&cx, body)?;
                boolean(ExprKind::ForEvent { quantifier: q, event: v, effect, payload, body: Box::new(body) })
            }
        }
    }

    fn count(&mut self, what: &str, wanted: usize, found: usize, span: Span) {
        let message = format!(
            "`{what}` takes {wanted} argument{}, but {found} {} given",
            if wanted == 1 { "" } else { "s" },
            if found == 1 { "is" } else { "are" }
        );
        self.error(codes::ARGUMENT_COUNT, span, message);
    }

    pub fn check_args(&mut self, what: &str, params: &[Ty], args: &[Expr], span: Span) -> Option<()> {
        if params.len() != args.len() {
            self.count(what, params.len(), args.len(), span);
            return None;
        }
        let mut fine = Some(());
        for (p, a) in params.iter().zip(args) {
            fine = self.check_arg(p, a).and(fine);
        }
        fine
    }

    fn check_arg(&mut self, param: &Ty, arg: &Expr) -> Option<()> {
        if self.fits(&arg.ty, param) {
            return Some(());
        }
        let message =
            format!("incompatible types: {} is needed here, not {}", self.m.ty_text(param), self.m.ty_text(&arg.ty));
        self.error(codes::TYPE_MISMATCH, arg.span, message);
        None
    }

    fn read(
        &mut self,
        cx: &Ctx,
        id: Id,
        ty: Option<Id>,
        receiver: Option<Expr>,
        args: Vec<Expr>,
        span: Span,
    ) -> Option<Expr> {
        let relation = self.relations[&id];
        let name = self.d.syms.syms[id].name.to_string();
        let receiver = match self.m.relation(relation).scope {
            RelationScope::Instance if receiver.is_none() => {
                self.error(
                    codes::NO_RECEIVER,
                    span,
                    format!("`{name}` belongs to an object; name the object instead of the type"),
                );
                return None;
            }
            RelationScope::Instance => receiver,
            RelationScope::Participant => Some(self.participant(cx, ty, receiver, span)?),
            RelationScope::Static | RelationScope::Model => {
                if self.d.syms.is_abstract(id) && self.kind(self.d.syms.container(id)) == Kind::Entity {
                    let message = format!("`{name}` is abstract and static, so it is defined only once its type has a selected implementation");
                    self.error(codes::ROLE_UNRESOLVED, span, message);
                    return None;
                }
                None
            }
        };
        let params = self.param_types(id, ty)?;
        self.check_args(&name, &params, &args, span)?;
        let args = receiver.into_iter().chain(args).collect();
        Some(expr(ExprKind::Read(relation, args), Ty::Bool, span))
    }

    // ---- Selectors ----

    pub fn pattern(
        &mut self,
        cx: &Ctx,
        p: &ast::Pattern,
        verb: Verb,
        actor: bool,
        dormant: Dormant,
    ) -> Option<Pattern> {
        self.named = None;
        let kind = match &p.kind {
            ast::PatternKind::Any => PatternKind::Any,
            ast::PatternKind::Environment => PatternKind::Environment,
            ast::PatternKind::Members(r) => match self.reference(cx, r)? {
                Res::Value(e) if self.is_given(&e) => return self.no_given(r),
                Res::Value(e) if self.id_of(&e.ty).is_some_and(|t| self.kind(t) == Kind::Entity) => {
                    PatternKind::ReceiverMembers(e)
                }
                Res::Space(id) | Res::Type(id) if self.owners.contains_key(&id) => {
                    PatternKind::Members(self.owners[&id])
                }
                Res::Space(id) | Res::Inactive(id) => self.inactive(id, r.span, dormant)?,
                _ => {
                    self.error(codes::CALL_TARGET, p.span, format!("`{r}` has no members to select"));
                    return None;
                }
            },
            ast::PatternKind::Ref { target, args } => {
                let args = args.as_deref();
                match self.reference(cx, target)? {
                    Res::Value(e) if self.is_given(&e) => return self.no_given(target),
                    Res::Value(Expr { kind: ExprKind::Var(v), .. })
                        if args.is_none() && matches!(target.root, Root::Receiver) =>
                    {
                        PatternKind::Receiver(v)
                    }
                    Res::Value(_) => {
                        self.error(
                            codes::CALL_TARGET,
                            p.span,
                            format!("`{target}` is a value; select its members with `{target}.*`"),
                        );
                        return None;
                    }
                    Res::Space(id) | Res::Type(id) if args.is_none() && self.owners.contains_key(&id) => {
                        PatternKind::Owner(self.owners[&id])
                    }
                    Res::Space(id) | Res::Inactive(id) if !self.d.active[id] => {
                        self.inactive(id, target.span, dormant)?
                    }
                    Res::MethodVar(v) if args.is_none() => PatternKind::Variable(v),
                    Res::Effect(id) => {
                        let params = self.effect_params(id)?;
                        let args = self.arg_patterns(cx, target, &params, args)?;
                        PatternKind::Effect { effect: self.effects[&id], args }
                    }
                    Res::Member { id, ty, receiver } => {
                        let params = self.param_types(id, ty)?;
                        let args = self.arg_patterns(cx, target, &params, args)?;
                        if self.kind(id) == Kind::Method {
                            let owner = ty.unwrap_or_else(|| self.d.syms.container(id));
                            let slot = self.m.method(self.methods[&(owner, self.d.syms.syms[id].name)]).slot;
                            let within = ty.filter(|_| receiver.is_none()).map(|t| self.types[&t]);
                            PatternKind::Method { slot, within, receiver, args }
                        } else {
                            let relation = self.relations[&id];
                            let within = ty.filter(|_| receiver.is_none()).map(|t| self.types[&t]);
                            let own = match (receiver, self.m.relation(relation).scope) {
                                (Some(e), _) => Some(Arg::Is(e)),
                                (None, RelationScope::Instance | RelationScope::Participant) => Some(Arg::Any),
                                _ => None,
                            };
                            let rest = args.unwrap_or_else(|| params.iter().map(|_| Arg::Any).collect());
                            PatternKind::Relation { relation, within, args: own.into_iter().chain(rest).collect() }
                        }
                    }
                    _ => {
                        self.error(codes::CALL_TARGET, p.span, format!("`{target}` cannot be selected this way"));
                        return None;
                    }
                }
            }
        };
        self.check_category(&kind, verb, actor, p.span)?;
        let role = self.role_of(cx, p, &kind);
        let matches = self.expand(&kind, role, verb, actor);
        let mut text = self.m.pattern_text(&kind);
        if let (Some(role), PatternKind::Owner(_) | PatternKind::Members(_)) = (role, &kind) {
            text += &format!(" as {}", self.m.owner(role).path);
        }
        Some(Pattern { kind, role, matches, text, span: p.span })
    }

    /// The role that a pattern names, if `kind` has its implementation instead.
    fn role_of(&self, cx: &Ctx, p: &ast::Pattern, kind: &PatternKind) -> Option<OwnerId> {
        let (ast::PatternKind::Members(r) | ast::PatternKind::Ref { target: r, .. }) = &p.kind else { return None };
        let (role, by) = match (&r.root, cx.this) {
            (Root::Receiver, This::Model(by)) => (self.d.syms.container(cx.scope), by),
            (Root::Receiver, _) => return None,
            _ => self.named?,
        };
        let by_type = |t: &TypeId| self.types.get(&by) == Some(t);
        let is_it = match kind {
            PatternKind::Owner(o) | PatternKind::Members(o) => self.owners.get(&by) == Some(o),
            PatternKind::Method { within: Some(t), .. } => by_type(t),
            PatternKind::Method { slot, within: None, .. } => self.owners.get(&by) == Some(&self.m.slot(*slot).owner),
            _ => false,
        };
        (is_it && role != by).then(|| self.owners.get(&role).copied()).flatten()
    }

    fn is_given(&self, e: &Expr) -> bool {
        matches!(e.kind, ExprKind::Given(..) | ExprKind::Collect { .. })
    }

    fn no_given(&mut self, r: &ast::Ref) -> Option<Pattern> {
        let message =
            format!("`{r}` is a given: local shorthand, not something access can be granted to or bounded on");
        self.error(codes::GIVEN_POLICY, r.span, message);
        None
    }

    fn inactive(&mut self, id: Id, span: Span, dormant: Dormant) -> Option<PatternKind> {
        if dormant == Dormant::Rejected {
            self.require_active(id, span);
            return None;
        }
        let message =
            format!("`{}` is not active in this design, so this pattern matches nothing", self.d.syms.syms[id].path);
        self.warn(codes::DORMANT_PATTERN, span, message);
        Some(PatternKind::Inactive)
    }

    fn arg_patterns(
        &mut self,
        cx: &Ctx,
        what: &ast::Ref,
        params: &[Ty],
        args: Option<&[Target]>,
    ) -> Option<Option<Vec<Arg>>> {
        let Some(args) = args else { return Some(None) };
        if args.len() != params.len() {
            self.count(&what.to_string(), params.len(), args.len(), what.span);
            return None;
        }
        let mut out = vec![];
        for (p, a) in params.iter().zip(args) {
            out.push(match &a.kind {
                TargetKind::Any => Arg::Any,
                TargetKind::Expr(e) => {
                    let e = self.expr(cx, e)?;
                    self.check_arg(p, &e)?;
                    Arg::Is(e)
                }
            });
        }
        Some(Some(out))
    }

    /// Check that a selector fits the verb it is used with.
    fn check_category(&mut self, kind: &PatternKind, verb: Verb, actor: bool, span: Span) -> Option<()> {
        use PatternKind::*;
        let entity = |o: &OwnerId| match self.m.owner(*o).kind {
            OwnerKind::Entity(t) => self.m.entity(t),
            _ => None,
        };
        let problem = match (kind, verb) {
            (Any | Inactive, _) => None,
            (Environment, _) if actor => None,
            (Environment, _) => Some("`environment` acts, and nothing can be done to it".into()),
            (Method { .. } | Variable(_), _) if actor || verb == Verb::Invokes => None,
            (Owner(_) | Members(_) | Receiver(_) | ReceiverMembers(_), _)
                if actor || verb == Verb::Invokes =>
            {
                None
            }
            (_, _) if actor => Some("an actor is an action, an entity, a model or a namespace".to_string()),
            // What can change is said where it is asked, see `changeable` in `clauses.rs`.
            (Relation { .. }, Verb::Changes) => None,
            (Owner(o), Verb::Creates) if entity(o).is_some_and(|e| e.is_finite) => {
                Some("a finite entity has no instances to create".into())
            }
            (Owner(o), Verb::Creates) if entity(o).is_some() => None,
            (Receiver(_) | Members(_) | Owner(_), Verb::Creates) => None,
            (Effect { .. }, Verb::Generates) => None,
            (Owner(o) | Members(o), Verb::Generates) if entity(o).is_none() => None,
            (_, Verb::Changes) => Some("only a `~` attribute or state can change".into()),
            (ReceiverMembers(_), Verb::Creates) => Some(
                "an entity contains no types of its own that could be created; `creates self` is about objects of its family"
                    .into(),
            ),
            (_, Verb::Creates) => Some("`creates` applies to entity types".into()),
            (_, Verb::Invokes) => Some("`invokes` applies to actions".into()),
            (_, Verb::Generates) => Some("`generates` applies to effects".into()),
        };
        match problem {
            None => Some(()),
            Some(p) => {
                let code = match verb {
                    Verb::Invokes | Verb::Generates => codes::CALL_TARGET,
                    _ => codes::POLICY_TARGET,
                };
                self.error(code, span, p);
                None
            }
        }
    }

    /// The declarations a selector covers in this design.
    pub fn expand(&self, kind: &PatternKind, role: Option<OwnerId>, verb: Verb, actor: bool) -> Matches {
        let m = &self.m;
        let mut out = self.expansion(kind, verb, actor);
        // The members that a bound model has besides its implementation are still its members (D98).
        if let (PatternKind::Owner(_) | PatternKind::Members(_), Some(role)) = (kind, m.role_model(role)) {
            out.add(self.expansion(&PatternKind::Owner(role), verb, actor));
        }
        out.methods.retain(|x| m.method(*x).ty.is_none_or(|t| m.is_there(t)));
        out.types.retain(|t| m.is_there(*t));
        out.open_owners.retain(|o| !matches!(m.owner(*o).kind, OwnerKind::Entity(t) if !m.is_there(t)));
        out
    }

    fn expansion(&self, kind: &PatternKind, verb: Verb, actor: bool) -> Matches {
        use PatternKind::*;
        let m = &self.m;
        let mut out = Matches::default();
        let family = |t: TypeId| (0..m.types.len()).map(|i| TypeId(i as u32)).filter(move |x| m.is_subtype(*x, t));
        // A group is an entity family, a lexical scope, or everything.
        enum Group {
            All,
            Family(TypeId),
            Scope(OwnerId),
        }
        let of_type = |ty: &Ty| match ty {
            Ty::Named(t) => Group::Family(*t),
            _ => unreachable!("receivers are objects"),
        };
        let group = match kind {
            Any | Variable(_) => Group::All,
            Environment => {
                out.external = true;
                return out;
            }
            Receiver(v) => of_type(&m.var(*v).ty),
            ReceiverMembers(e) => of_type(&e.ty),
            Owner(o) | Members(o) => match m.owner(*o).kind {
                OwnerKind::Entity(t) => Group::Family(t),
                _ => Group::Scope(*o),
            },
            Method { slot, within, receiver, .. } => {
                let within = within.or(receiver.as_ref().and_then(|e| match e.ty {
                    Ty::Named(t) => Some(t),
                    _ => None,
                }));
                let fits =
                    |id: &&MethodId| within.is_none_or(|w| m.method(**id).ty.is_some_and(|t| m.is_subtype(t, w)));
                out.methods = m.slot(*slot).implementations.iter().filter(fits).copied().collect();
                return out;
            }
            Relation { relation, .. } => {
                out.relations = vec![*relation];
                return out;
            }
            Effect { effect, .. } => {
                out.effects = vec![*effect];
                return out;
            }
            Inactive => return out,
        };
        let in_scope = |o: OwnerId| match group {
            Group::All => true,
            Group::Family(t) => matches!(m.owner(o).kind, OwnerKind::Entity(x) if m.is_subtype(x, t)),
            Group::Scope(s) => m.is_within(o, s),
        };
        if actor || verb == Verb::Invokes {
            // What a model contains is what is declared there and what its objects can do (D95).
            let object_in_scope = |t: TypeId| match group {
                Group::Scope(s) => m.entity(t).is_some_and(|e| m.is_within(e.scope, s)),
                _ => false,
            };
            let methods = m.methods.iter().filter(|x| match group {
                Group::Family(t) => x.ty.is_some_and(|x| m.is_subtype(x, t)),
                _ => {
                    let on_object =
                        matches!(x.receiver, crate::core::Receiver::Instance(_)) && x.ty.is_some_and(object_in_scope);
                    in_scope(x.declared_by) || on_object
                }
            });
            out.methods = methods.map(|x| x.id).collect();
            if !matches!(kind, Variable(_)) {
                let open = m.owners.iter().filter(|o| o.active && o.method_seal.is_none() && in_scope(o.id));
                let owns_methods = |o: &&crate::core::Owner| match o.kind {
                    OwnerKind::File => false,
                    OwnerKind::Model => true,
                    OwnerKind::Entity(t) => m.entity(t).is_some_and(|e| !e.is_finite),
                };
                out.open_owners = open.filter(owns_methods).map(|o| o.id).collect();
            }
            out.external = actor && matches!(kind, Any);
            return out;
        }
        match verb {
            Verb::Creates => {
                let ordinary = |t: &TypeId| m.entity(*t).is_some_and(|e| !e.is_finite);
                out.types = match group {
                    Group::Family(t) => family(t).filter(ordinary).collect(),
                    _ => (0..m.types.len())
                        .map(|i| TypeId(i as u32))
                        .filter(ordinary)
                        .filter(|t| in_scope(m.entity(*t).expect("entity").scope))
                        .collect(),
                };
            }
            Verb::Generates => out.effects = m.effects.iter().filter(|e| in_scope(e.owner)).map(|e| e.id).collect(),
            Verb::Changes => unreachable!("a change is one of a named relation"),
            Verb::Invokes => unreachable!("handled above"),
        }
        out
    }

    /// Whether everything `p` selects is also selected by `q`, judged by form.
    pub fn inside(&self, p: &Pattern, q: &Pattern) -> bool {
        use PatternKind::*;
        if p.text == q.text || matches!(q.kind, Any) {
            return true;
        }
        let m = &self.m;
        let ty = |e: &Expr| match e.ty {
            Ty::Named(t) => Some(t),
            _ => None,
        };
        let same = |a: &Expr, b: &Expr| m.expr_text(a) == m.expr_text(b);
        // The narrowest owner that a pattern is confined to.
        let base = |k: &PatternKind| -> Option<OwnerId> {
            let of = |t: Option<TypeId>| t.and_then(|t| m.entity(t)).map(|e| e.scope);
            match k {
                Owner(o) | Members(o) => Some(*o),
                Receiver(v) => of(match m.var(*v).ty {
                    Ty::Named(t) => Some(t),
                    _ => None,
                }),
                ReceiverMembers(e) => of(ty(e)),
                Method { slot, within, receiver, .. } => {
                    of(receiver.as_ref().and_then(ty).or(*within)).or(Some(m.slot(*slot).owner))
                }
                Relation { relation, within, args } => {
                    let receiver = match (m.relation(*relation).scope, args.first()) {
                        (RelationScope::Instance | RelationScope::Participant, Some(Arg::Is(e))) => ty(e),
                        _ => None,
                    };
                    of(receiver.or(*within)).or(Some(m.relation(*relation).owner))
                }
                Effect { effect, .. } => Some(m.effect(*effect).owner),
                Any | Environment | Variable(_) | Inactive => None,
            }
        };
        let owner_within = |a: OwnerId, b: OwnerId| match (m.owner(a).kind, m.owner(b).kind) {
            (OwnerKind::Entity(x), OwnerKind::Entity(y)) => m.is_subtype(x, y),
            _ => m.is_within(a, b),
        };
        let args_inside = |a: &[Arg], b: &[Arg]| {
            a.len() == b.len()
                && a.iter().zip(b).all(|(a, b)| match (a, b) {
                    (_, Arg::Any) => true,
                    (Arg::Is(a), Arg::Is(b)) => same(a, b),
                    _ => false,
                })
        };
        match (&p.kind, &q.kind) {
            (Inactive, _) => true,
            (_, Owner(o) | Members(o)) => base(&p.kind).is_some_and(|b| owner_within(b, *o)),
            (Method { receiver: Some(a), .. }, ReceiverMembers(b)) => same(a, b),
            (Method { slot: a, args: x, receiver: r, .. }, Method { slot: b, args: y, receiver: s, .. }) => {
                a == b
                    && match (r, s) {
                        (Some(r), Some(s)) => same(r, s),
                        (_, None) => matches!((base(&p.kind), base(&q.kind)), (Some(a), Some(b)) if owner_within(a, b)),
                        (None, Some(_)) => false,
                    }
                    && match (x, y) {
                        (_, None) => true,
                        (Some(x), Some(y)) => args_inside(x, y),
                        (None, Some(y)) => y.iter().all(|a| matches!(a, Arg::Any)),
                    }
            }
            (Relation { relation: a, args: x, .. }, Relation { relation: b, args: y, .. }) => {
                a == b
                    && args_inside(x, y)
                    && matches!((base(&p.kind), base(&q.kind)), (Some(a), Some(b)) if owner_within(a, b))
            }
            (Effect { effect: a, args: x }, Effect { effect: b, args: y }) => {
                a == b
                    && match (x, y) {
                        (_, None) => true,
                        (Some(x), Some(y)) => args_inside(x, y),
                        (None, Some(y)) => y.iter().all(|a| matches!(a, Arg::Any)),
                    }
            }
            _ => false,
        }
    }
}
