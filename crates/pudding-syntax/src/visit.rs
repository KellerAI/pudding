//! Read-only traversal. Override the hooks you need and call the matching `walk_*` to descend.
//!
//! Every [`Ref`] in formulas, selectors, frames and calls reaches [`Visitor::reference`]; every
//! declaration path (types, roles, effects, populations) reaches [`Visitor::path`].

use crate::ast::*;

pub trait Visitor {
    fn decl(&mut self, d: &Decl) {
        walk_decl(self, d)
    }
    fn clause(&mut self, c: &Clause) {
        walk_clause(self, c)
    }
    fn claim(&mut self, c: &Claim) {
        self.expr(&c.formula)
    }
    fn policy(&mut self, p: &Policy) {
        walk_policy(self, p)
    }
    fn expr(&mut self, e: &Expr) {
        walk_expr(self, e)
    }
    fn pattern(&mut self, p: &Pattern) {
        walk_pattern(self, p)
    }
    fn element(&mut self, e: &Element) {
        if let ElementKind::Path(p) = &e.kind {
            self.path(p)
        }
    }
    fn reference(&mut self, _r: &Ref) {}
    fn path(&mut self, _p: &Path) {}
    fn note(&mut self, _n: &Note) {}
}

pub fn walk_file<V: Visitor + ?Sized>(v: &mut V, f: &File) {
    f.decls.iter().for_each(|d| v.decl(d));
}

pub fn walk_decl<V: Visitor + ?Sized>(v: &mut V, d: &Decl) {
    match &d.kind {
        DeclKind::Import(i) => v.path(&i.path),
        DeclKind::Entity(e) => e.parent.iter().for_each(|p| v.path(p)),
        DeclKind::Effect(e) => params(v, &e.params),
        DeclKind::Attribute(a) => {
            params(v, &a.params);
            if let Some(Definition::Derived(e)) = &a.definition {
                v.expr(e)
            }
        }
        DeclKind::Given(g) => {
            v.element(&g.binder.element);
            g.filter.iter().for_each(|e| v.expr(e))
        }
        DeclKind::State(s) => {
            params(v, &s.params);
            s.filter.iter().for_each(|e| v.expr(e))
        }
        DeclKind::Method(m) => {
            params(v, &m.params);
            m.returns.iter().for_each(|t| ty(v, t));
            m.body.iter().flatten().for_each(|c| v.clause(c))
        }
        DeclKind::Claim(c) => v.claim(c),
        DeclKind::Policy(p) => v.policy(p),
        DeclKind::Includes(p) | DeclKind::RequiresImplementation(p) => v.path(p),
        DeclKind::Uses { implementation, role } => {
            v.path(role);
            v.path(implementation)
        }
        DeclKind::Closes(i) | DeclKind::ClosedMembers { inventory: i, .. } => {
            if let InventoryKind::Descendants(p) = &i.kind {
                v.path(p)
            }
        }
        DeclKind::ClosedActions(a) => {
            v.pattern(&a.target);
            for e in &a.entries {
                v.pattern(&e.actor);
                v.pattern(&e.target);
                e.notes.iter().for_each(|n| v.note(n));
            }
            a.pass_notes.iter().for_each(|n| v.note(n))
        }
        DeclKind::Checks { claim, without } => {
            v.path(claim);
            v.path(without)
        }
        DeclKind::Model(_) | DeclKind::Enum(_) | DeclKind::Pass => {}
    }
    d.members().iter().for_each(|m| v.decl(m));
    d.notes.iter().for_each(|n| v.note(n));
}

fn params<V: Visitor + ?Sized>(v: &mut V, params: &[Param]) {
    for p in params {
        if let ParamKind::Typed { ty: t, .. } = &p.kind {
            ty(v, t)
        }
    }
}
fn ty<V: Visitor + ?Sized>(v: &mut V, t: &Type) {
    match &t.kind {
        TypeKind::Element(e) | TypeKind::Set(e) => v.element(e),
    }
}

pub fn walk_policy<V: Visitor + ?Sized>(v: &mut V, p: &Policy) {
    fn selector<V: Visitor + ?Sized>(v: &mut V, s: &Selector) {
        v.pattern(&s.pattern);
        s.except.iter().for_each(|p| v.pattern(p));
    }
    for rule in &p.rules {
        if let Subject::Selector(s) = &rule.subject {
            selector(v, s)
        }
        selector(v, &rule.target);
        rule.at.iter().for_each(|r| v.reference(r));
        rule.notes.iter().for_each(|n| v.note(n));
    }
}

pub fn walk_clause<V: Visitor + ?Sized>(v: &mut V, c: &Clause) {
    fn call<V: Visitor + ?Sized>(v: &mut V, c: &Call) {
        v.reference(&c.callee);
        c.args.iter().chain(&c.condition).for_each(|e| v.expr(e));
    }
    match &c.kind {
        ClauseKind::Claim(c) => v.claim(c),
        ClauseKind::Policy(p) => v.policy(p),
        ClauseKind::Pass => {}
        ClauseKind::AcceptsIf(e) | ClauseKind::RejectsIf(e) => v.expr(e),
        ClauseKind::Returns(r) => {
            match &r.kind {
                ReturnKind::Some { element, .. } => v.element(element),
                ReturnKind::All(b) => v.element(&b.element),
            }
            r.filter.iter().chain(&r.case).for_each(|e| v.expr(e))
        }
        ClauseKind::Changes(locations) => {
            for l in locations {
                match &l.kind {
                    LocationKind::Attribute { target, args } => {
                        v.reference(target);
                        targets(v, args)
                    }
                    LocationKind::New(p) => v.path(p),
                    LocationKind::NewResult => {}
                }
            }
        }
        ClauseKind::Invokes(i) => {
            call(v, &i.call);
            i.otherwise.iter().for_each(|c| call(v, c))
        }
        ClauseKind::Generates(c) => call(v, c),
        ClauseKind::Only { allowed, among, .. } => allowed.iter().chain(among).for_each(|p| v.pattern(p)),
        ClauseKind::OnlyWhile { pattern, condition, .. } => {
            v.pattern(pattern);
            v.expr(condition)
        }
        ClauseKind::Never { patterns, .. } => patterns.iter().for_each(|p| v.pattern(p)),
    }
    c.notes.iter().for_each(|n| v.note(n));
}

fn targets<V: Visitor + ?Sized>(v: &mut V, targets: &[Target]) {
    for t in targets {
        if let TargetKind::Expr(e) = &t.kind {
            v.expr(e)
        }
    }
}

pub fn walk_pattern<V: Visitor + ?Sized>(v: &mut V, p: &Pattern) {
    match &p.kind {
        PatternKind::Any | PatternKind::Environment => {}
        PatternKind::Members(r) => v.reference(r),
        PatternKind::Ref { target, args } => {
            v.reference(target);
            targets(v, args.as_deref().unwrap_or(&[]))
        }
    }
}

pub fn walk_expr<V: Visitor + ?Sized>(v: &mut V, e: &Expr) {
    match &e.kind {
        ExprKind::Bool(_) | ExprKind::First | ExprKind::Empty => {}
        ExprKind::Ref(r) => v.reference(r),
        ExprKind::Call { callee, args } => {
            v.reference(callee);
            args.iter().for_each(|a| v.expr(a))
        }
        ExprKind::Exists(p) => v.path(p),
        ExprKind::Generated { effect, args } => {
            v.path(effect);
            args.iter().for_each(|a| v.expr(a))
        }
        ExprKind::Not(e) | ExprKind::Observe(_, e) | ExprKind::Temporal(_, e) | ExprKind::At { expr: e, .. } => {
            v.expr(e)
        }
        ExprKind::Compare { left, right, .. } => {
            v.expr(left);
            v.expr(right)
        }
        ExprKind::Invokes { caller, callee } => {
            v.pattern(caller);
            v.pattern(callee)
        }
        ExprKind::And(items) | ExprKind::Or(items) => items.iter().for_each(|e| v.expr(e)),
        ExprKind::If { consequent, condition } => {
            v.expr(consequent);
            v.expr(condition)
        }
        ExprKind::Quantified { domain, body, .. } => {
            match &domain.kind {
                DomainKind::Binder(b) => v.element(&b.element),
                DomainKind::Receiver | DomainKind::Method { owner: None, .. } => {}
                DomainKind::Method { owner: Some(r), .. } => v.reference(r),
                DomainKind::Step { pattern, .. } => v.pattern(pattern),
                DomainKind::Event { effect, .. } => v.path(effect),
            }
            v.expr(body)
        }
    }
}
