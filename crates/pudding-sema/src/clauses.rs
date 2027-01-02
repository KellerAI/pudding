//! Elaborates method contracts, claims, policies, inventories, dependency checks and annotations.

use crate::authority::{Authority, ConditionWrite, Selected};
use crate::codes;
use crate::core::*;
use crate::design::Design;
use crate::elab::{Elab, Reading, Unplaced};
use crate::formula::{expr, Ctx, Dormant, Res, This, FILE_SCOPE};
use crate::symbols::{join, Id, Kind};
use crate::text::patterns;
use pudding_syntax::ast::{
    self, CheckKind, ClauseKind, Decl, DeclKind, LocationKind, Note, NoteKind, ReturnKind, Root, ValueKind,
};
use pudding_syntax::visit;
use pudding_util::{Diagnostic, Span};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// Numbers the clauses of each kind in one body, from 1.
#[derive(Default)]
struct Counter(HashMap<&'static str, usize>);
impl Counter {
    fn next(&mut self, owner: &str, kind: &'static str) -> String {
        let n = self.0.entry(kind).or_default();
        *n += 1;
        format!("{owner}#{kind}[{n}]")
    }
}

/// Where a policy or inventory is written.
struct Place<'a> {
    /// Prefix of ids.
    path: String,
    issuer: Id,
    scope: PolicyScope,
    binders: Vec<VarId>,
    condition: Option<Expr>,
    cx: &'a Ctx,
}

pub(crate) fn assumption(notes: &[Note]) -> Option<String> {
    notes.iter().find_map(|n| match &n.kind {
        NoteKind::Assumption(s) => Some(s.value.clone()),
        _ => None,
    })
}

impl<'a> Elab<'a> {
    /// Path for ids of things written directly in a scope. File-level policies of the entry have
    /// no owner name; they count under `root`.
    fn id_path(&self, scope: Id) -> String {
        let path = &self.d.syms.syms[scope].path;
        if !path.is_empty() {
            return path.clone();
        }
        let mut name = "root".to_string();
        while self.d.syms.member(scope, &name).is_some() {
            name.insert(0, '_');
        }
        name
    }

    // ---- Contracts ----

    pub fn contracts(&mut self) {
        for index in 0..self.m.methods.len() {
            let chain = self.chains[index].clone();
            let owner = self.method_owner[index];
            let mut whole = Contract::default();
            let mut bindings: Vec<(String, Span)> = vec![];
            for (i, decl) in chain.iter().enumerate() {
                if i > 0 {
                    self.m.methods[index].parent_contract = Some(Box::new(whole.clone()));
                }
                let own = self.contract(MethodId(index as u32), owner, *decl, &mut bindings);
                whole.accepts.extend(own.accepts);
                whole.rejects.extend(own.rejects);
                whole.ensures.extend(own.ensures);
                whole.requires.extend(own.requires);
                whole.returns.extend(own.returns);
                whole.frames.extend(own.frames);
                whole.calls.extend(own.calls);
                whole.emissions.extend(own.emissions);
                whole.bounds.extend(own.bounds);
                whole.restrictions.extend(own.restrictions);
                whole.policies.extend(own.policies);
            }
            self.binding_order(&whole);
            self.m.methods[index].contract = whole;
        }
        self.call_cycles();
    }

    fn contract(&mut self, method: MethodId, owner: Id, decl: Id, bindings: &mut Vec<(String, Span)>) -> Contract {
        let mut out = Contract::default();
        let DeclKind::Method(m) = self.decl(decl) else { return out };
        let author = self.d.syms.container(decl);
        let path = self.d.syms.syms[decl].path.clone();
        let mut cx = self.context(decl, Some(owner));
        let core = self.m.method(method).clone();
        cx.this = match core.receiver {
            Receiver::Instance(v) => This::Object(v),
            Receiver::Model => This::Model(owner),
            Receiver::Static => {
                cx.make_static();
                cx.this
            }
        };
        cx.reserved = core
            .params
            .iter()
            .map(|p| self.m.var(*p).name.clone())
            .chain(bindings.iter().map(|b| b.0.clone()))
            .collect();
        let names = m.params.iter().filter_map(|p| match &p.kind {
            ast::ParamKind::Typed { name, .. } => Some(name),
            ast::ParamKind::Receiver => None,
        });
        for (name, var) in names.zip(&core.params) {
            self.check_fresh(&cx, name);
            cx.locals.push((name.text.clone(), *var));
        }
        let Some(body) = &m.body else { return out };
        let mut exit = cx.clone();
        exit.result = core.result;
        let mut order: Vec<(usize, Clause<RequiredCall>)> = vec![];
        self.bind_calls(&mut cx, body, bindings);
        exit.locals = cx.locals.clone();
        exit.reserved = cx.reserved.clone();

        let author_id = self.owners[&author];
        let mut counter = Counter::default();
        let mut policies = Counter::default();
        for (position, c) in body.iter().enumerate() {
            let note = assumption(&c.notes);
            let clause = |id: String, text: String| (id, text);
            macro_rules! push {
                ($list:expr, $id:expr, $text:expr, $body:expr) => {{
                    let (id, text) = clause($id, $text);
                    self.read_as(&id);
                    $list.push(Clause {
                        id,
                        author: author_id,
                        text,
                        assumption: note.clone(),
                        span: c.header,
                        body: $body,
                    })
                }};
            }
            match &c.kind {
                ClauseKind::Pass => {}
                ClauseKind::Claim(claim) => {
                    let kind = claim.kind.keyword();
                    if let Some(access) = &claim.access {
                        let message = format!(
                            "`{}` on a claim: claims have no access boundary, neither `guarded` nor `private`",
                            access.kind.keyword()
                        );
                        self.error(codes::ACCESS_MODIFIER, access.span, message);
                    }
                    if claim.is_static {
                        self.error(
                            codes::STATIC_MODIFIER,
                            c.header,
                            "`static` has no meaning on an action clause".into(),
                        );
                    }
                    let mut id = counter.next(&path, kind);
                    if let Some(name) = &claim.name {
                        id = join(&path, &name.text);
                        let repeated = body.iter().take(position).any(|b| match &b.kind {
                            ClauseKind::Claim(b) => b.name.as_ref().is_some_and(|n| n.text == name.text),
                            _ => false,
                        });
                        if repeated {
                            self.error(
                                codes::DUPLICATE_NAME,
                                name.span,
                                format!("claim `{}` is declared twice in this action", name.text),
                            );
                        }
                    }
                    let Some(e) = self.formula(&exit, &claim.formula) else { continue };
                    let text = format!("{kind} {}", self.m.expr_text(&e));
                    match claim.kind {
                        ClaimKind::Ensures => push!(out.ensures, id, text, e),
                        ClaimKind::Requires => push!(out.requires, id, text, e),
                    }
                }
                ClauseKind::AcceptsIf(e) => {
                    let id = counter.next(&path, "accepts");
                    let Some(e) = self.formula(&cx, e) else { continue };
                    push!(out.accepts, id, format!("accepts if {}", self.m.expr_text(&e)), e)
                }
                ClauseKind::RejectsIf(e) => {
                    let id = counter.next(&path, "rejects");
                    let Some(e) = self.formula(&cx, e) else { continue };
                    push!(out.rejects, id, format!("rejects if {}", self.m.expr_text(&e)), e)
                }
                ClauseKind::Returns(r) => {
                    let id = counter.next(&path, "returns");
                    let Some(case) = self.return_case(&cx, core.result, r, c.header) else { continue };
                    let element = self.m.var(case.element);
                    let ty = self.m.ty_text(&element.ty);
                    let mut text = match case.all {
                        true => format!("returns all {ty}({})", element.name),
                        false => format!("returns some {}: {ty}", element.name),
                    };
                    text += &format!(" where {}", self.m.expr_text(&case.filter));
                    if let Some(g) = &case.condition {
                        text += &format!(" if {}", self.m.expr_text(g));
                    }
                    push!(out.returns, id, text, case)
                }
                ClauseKind::Changes(locations) => {
                    let id = counter.next(&path, "changes");
                    let list: Vec<_> = locations.iter().map(|l| self.location(&cx, core.result, l)).collect();
                    let Some(list) = list.into_iter().collect::<Option<Vec<Location>>>() else { continue };
                    let text = match list.is_empty() {
                        true => "changes nothing".into(),
                        false => format!(
                            "changes only {}",
                            list.iter().map(|l| self.m.location_text(l)).collect::<Vec<_>>().join(", ")
                        ),
                    };
                    push!(out.frames, id, text, list)
                }
                ClauseKind::Invokes(i) => {
                    let id = counter.next(&path, "invokes");
                    let binding =
                        i.binds.as_ref().and_then(|b| cx.locals.iter().find(|(n, _)| *n == b.text)).map(|b| b.1);
                    let primary = self.call(&cx, &i.call).map(|c| c.0);
                    let backup = i.otherwise.as_ref().map(|c| self.call(&cx, c));
                    let Some(primary) = primary else { continue };
                    let backup = match backup {
                        Some(None) => continue,
                        Some(Some((backup, result))) => {
                            let primary_result =
                                self.m.method(primary.candidates[0]).result.map(|r| self.m.var(r).ty.clone());
                            if binding.is_some() && result != primary_result {
                                let message = "`binds` needs the same result type from the call and its backup";
                                self.error(codes::BINDING, c.header, message.into());
                            }
                            Some(backup)
                        }
                        None => None,
                    };
                    let mut needs = vec![];
                    for arm in std::iter::once(&primary).chain(&backup) {
                        let parts = arm.receiver.iter().chain(&arm.args).chain(&arm.condition);
                        parts.for_each(|e| {
                            e.walk(&mut |e| match &e.kind {
                                ExprKind::Var(v) if self.m.var(*v).role == VarRole::Binding && !needs.contains(v) => {
                                    needs.push(*v)
                                }
                                _ => {}
                            })
                        });
                    }
                    let mut text = binding.map(|b| format!("binds {}: ", self.m.var(b).name)).unwrap_or_default();
                    text += if i.fallible { "invokes fallible " } else { "invokes " };
                    text += &self.m.call_text(&primary);
                    if let Some(b) = &backup {
                        text += &format!(" otherwise {}", self.m.call_text(b));
                    }
                    let body = RequiredCall { binding, primary, backup, fallible: i.fallible, needs };
                    self.read_as(&id);
                    let clause = Clause { id, author: author_id, text, assumption: note.clone(), span: c.header, body };
                    order.push((position, clause))
                }
                ClauseKind::Generates(call) => {
                    let id = counter.next(&path, "generates");
                    let Some(emission) = self.emission(&exit, call) else { continue };
                    let args: Vec<_> = emission.args.iter().map(|a| self.m.expr_text(a)).collect();
                    let mut text = format!("generates {}({})", self.m.effect(emission.effect).path, args.join(", "));
                    if let Some(g) = &emission.condition {
                        text += &format!(" while {}", self.m.expr_text(g));
                    }
                    push!(out.emissions, id, text, emission)
                }
                ClauseKind::Only { verb, allowed, among } => {
                    let kind = if *verb == ContractVerb::Invokes { "invokes-only" } else { "generates-only" };
                    let id = counter.next(&path, kind);
                    let (allowed, among) = (self.bounds(&cx, *verb, allowed), self.bounds(&cx, *verb, among));
                    let (Some(allowed), Some(among)) = (allowed, among) else { continue };
                    for p in &allowed {
                        if !among.is_empty() && !among.iter().any(|q| self.inside(p, q)) {
                            let message = format!("`{}` is outside the `among` scope {}", p.text, patterns(&among));
                            self.error(codes::OUTSIDE_AMONG, p.span, message);
                        }
                    }
                    let mut text = format!("{} only {}", verb.keyword(), patterns(&allowed));
                    if !among.is_empty() {
                        text += &format!(" among {}", patterns(&among));
                    }
                    push!(out.bounds, id, text, Bound::Only { verb: *verb, allowed, among })
                }
                ClauseKind::OnlyWhile { verb, pattern, condition } => {
                    let calls = *verb == ContractVerb::Invokes;
                    let id = counter.next(&path, if calls { "invokes-only-while" } else { "generates-only-while" });
                    let pattern = self.bounds(&cx, *verb, std::slice::from_ref(pattern));
                    let condition = self.formula(&cx, condition);
                    let (Some(pattern), Some(condition)) = (pattern.and_then(|mut p| p.pop()), condition) else {
                        continue;
                    };
                    let what = "the condition of every attempt, whenever it is made,";
                    if self.known_at_entry(std::iter::once(&condition), what).is_none() {
                        continue;
                    }
                    let text =
                        format!("{} {} only while {}", verb.keyword(), pattern.text, self.m.expr_text(&condition));
                    push!(out.restrictions, id, text, Restriction { verb: *verb, pattern, condition })
                }
                ClauseKind::Never { verb, patterns: list } => {
                    let kind = if *verb == ContractVerb::Invokes { "never-invokes" } else { "never-generates" };
                    let id = counter.next(&path, kind);
                    let Some(list) = self.bounds(&cx, *verb, list) else { continue };
                    push!(
                        out.bounds,
                        id,
                        format!("never {} {}", verb.keyword(), patterns(&list)),
                        Bound::Never { verb: *verb, patterns: list }
                    )
                }
                ClauseKind::Policy(p) => {
                    let binders = match core.receiver {
                        Receiver::Instance(v) => vec![v],
                        _ => vec![],
                    };
                    let place = Place {
                        path: path.clone(),
                        issuer: author,
                        scope: PolicyScope::Method(core.slot),
                        binders,
                        condition: None,
                        cx: &cx,
                    };
                    out.policies.extend(self.policy(&place, p, &c.notes, &mut policies));
                }
            }
        }
        out.calls = order.into_iter().map(|o| o.1).collect();
        out
    }

    /// Declare the variables of `binds` clauses. A callee's receiver may itself be a binding, so
    /// types become known in dependency order.
    fn bind_calls(&mut self, cx: &mut Ctx, body: &'a [ast::Clause], seen: &mut Vec<(String, Span)>) {
        let mut pending: Vec<(&ast::Ident, &ast::Invocation, Span)> = vec![];
        for c in body {
            let ClauseKind::Invokes(i) = &c.kind else { continue };
            let Some(name) = &i.binds else { continue };
            if let Some((_, first)) = seen.iter().find(|(n, _)| *n == name.text) {
                let message = format!(
                    "`{}` is already bound in this contract, by `binds` here or in an inherited clause",
                    name.text
                );
                let diag = Diagnostic::error(codes::BINDING, name.span, message).with_related(*first, "first binding");
                self.diags.push(diag);
                continue;
            }
            seen.push((name.text.clone(), name.span));
            pending.push((name, i, c.header));
        }
        while !pending.is_empty() {
            let names: Vec<String> = pending.iter().map(|p| p.0.text.clone()).collect();
            let ready = pending.iter().position(|(_, i, _)| match &i.call.callee.root {
                Root::Name(n) => !names.contains(&n.text),
                _ => true,
            });
            let Some(ready) = ready else {
                let message = "these bindings need each other in a cycle, so none can be made first";
                self.error(codes::BINDING_CYCLE, pending[0].2, message.into());
                return;
            };
            let (name, i, span) = pending.remove(ready);
            let Some((id, ty, _)) = self.callee(cx, &i.call.callee) else { continue };
            match self.result_type(id, ty) {
                Some(result) => {
                    self.bind(cx, name, result, VarRole::Binding);
                }
                None => {
                    let message = format!(
                        "`binds {}` needs a call that returns a value, but `{}` returns none",
                        name.text, i.call.callee
                    );
                    self.error(codes::BINDING, span, message)
                }
            }
        }
    }

    /// The method a call names: declaration, entity type it was found through, and receiver.
    fn callee(&mut self, cx: &Ctx, r: &ast::Ref) -> Option<(Id, Option<Id>, Option<Expr>)> {
        match self.reference(cx, r)? {
            Res::Member { id, ty, receiver } if self.kind(id) == Kind::Method => {
                if receiver.is_none() && ty.is_some() && !self.d.syms.is_static(id) {
                    let message = format!("`{r}` is an instance action; a call needs an object, not a type");
                    self.error(codes::CALL_TARGET, r.span, message);
                    return None;
                }
                if receiver.is_none() && self.d.syms.is_abstract(id) && self.d.syms.is_static(id) {
                    let message = format!("`{r}` is abstract and static, so its type needs a selected implementation");
                    self.error(codes::ROLE_UNRESOLVED, r.span, message);
                    return None;
                }
                Some((id, ty, receiver))
            }
            Res::Inactive(id) => {
                self.require_active(id, r.span);
                None
            }
            _ => {
                self.error(codes::CALL_TARGET, r.span, format!("`{r}` is not an action"));
                None
            }
        }
    }

    /// A required call and its result type.
    fn call(&mut self, cx: &Ctx, c: &ast::Call) -> Option<(Call, Option<Ty>)> {
        let callee = self.callee(cx, &c.callee);
        let args = self.exprs(cx, &c.args);
        let condition = c.condition.as_ref().map(|e| self.formula(cx, e));
        let (id, ty, receiver) = callee?;
        let args = args?;
        let params = self.param_types(id, ty)?;
        self.check_args(&c.callee.to_string(), &params, &args, c.span)?;
        let condition = match condition {
            Some(e) => Some(e?),
            None => None,
        };
        let owner = ty.unwrap_or_else(|| self.d.syms.container(id));
        let own = self.methods[&(owner, self.d.syms.syms[id].name)];
        let slot = self.m.method(own).slot;
        let mut candidates = vec![own];
        if let (Some(_), Some(t)) = (&receiver, self.types.get(&owner)) {
            candidates = self
                .m
                .slot(slot)
                .implementations
                .iter()
                .copied()
                .filter(|i| {
                    let ty = self.m.method(*i).ty.expect("an entity action");
                    let there = self.m.entity(ty).is_some_and(|e| !e.is_abstract || e.unknown_descendants);
                    self.m.is_subtype(ty, *t) && there
                })
                .collect();
            if candidates.is_empty() {
                candidates.push(own);
            }
        }
        self.dispatch_accepts(&candidates, &args)?;
        let result = self.result_type(id, ty);
        Some((Call { slot, receiver, args, condition, candidates }, result))
    }

    /// An implementation may bind roles more narrowly than the type a call goes through. Every
    /// argument must fit each implementation that the call can reach.
    fn dispatch_accepts(&mut self, candidates: &[MethodId], args: &[Expr]) -> Option<()> {
        for c in candidates {
            let m = self.m.method(*c);
            for (p, a) in m.params.iter().zip(args) {
                let param = &self.m.var(*p).ty;
                if !self.fits(&a.ty, param) {
                    let (given, wanted) = (self.m.ty_text(&a.ty), self.m.ty_text(param));
                    let message = format!(
                        "incompatible types: this call can reach `{}`, which takes {wanted}, not {given}",
                        m.path
                    );
                    self.error(codes::TYPE_MISMATCH, a.span, message);
                    return None;
                }
            }
        }
        Some(())
    }

    fn emission(&mut self, cx: &Ctx, c: &ast::Call) -> Option<Emission> {
        let id = match self.reference(cx, &c.callee)? {
            Res::Effect(id) => id,
            Res::Inactive(id) => return self.require_active(id, c.callee.span).and(None),
            _ => {
                self.error(codes::CALL_TARGET, c.callee.span, format!("`{}` is not an effect", c.callee));
                return None;
            }
        };
        let args = self.exprs(cx, &c.args)?;
        let params = self.effect_params(id)?;
        self.check_args(&c.callee.to_string(), &params, &args, c.span)?;
        let condition = match &c.condition {
            Some(e) => Some(self.formula(cx, e)?),
            None => None,
        };
        Some(Emission { effect: self.effects[&id], args, condition })
    }

    fn return_case(&mut self, cx: &Ctx, result: Option<VarId>, r: &'a ast::Returns, span: Span) -> Option<ReturnCase> {
        let mut inner = cx.clone();
        let (all, name, element) = match &r.kind {
            ReturnKind::Some { name, element } => (false, name, element),
            ReturnKind::All(b) => (true, &b.name, &b.element),
        };
        let Some(result) = result else {
            self.error(
                codes::RETURN_CLAUSE,
                span,
                "a return clause needs an action whose header says `returns T`".into(),
            );
            return None;
        };
        let ty = self.element(cx, element)?;
        let given = if all { Ty::Set(Box::new(ty.clone())) } else { ty.clone() };
        let wanted = self.m.var(result).ty.clone();
        if !self.fits(&given, &wanted) {
            let message = format!(
                "this clause returns a {}, but the action returns a {}",
                self.m.ty_text(&given),
                self.m.ty_text(&wanted)
            );
            self.error(codes::RETURN_CLAUSE, span, message);
            return None;
        }
        let element = self.bind(&mut inner, name, ty, VarRole::Bound);
        let filter = match &r.filter {
            Some(e) => self.formula(&inner, e),
            None => Some(expr(ExprKind::Bool(true), Ty::Bool, span)),
        };
        let condition = match &r.case {
            Some(e) => Some(self.formula(cx, e)?),
            None => None,
        };
        Some(ReturnCase { all, element, filter: filter?, condition })
    }

    fn location(&mut self, cx: &Ctx, result: Option<VarId>, l: &ast::Location) -> Option<Location> {
        match &l.kind {
            LocationKind::New(p) => {
                let id = self.type_path(cx, p)?;
                if self.d.syms.entity(id).is_none_or(|e| e.is_finite) {
                    self.error(
                        codes::FRAME_TARGET,
                        l.span,
                        format!("`changes only new {p}`: only ordinary objects are introduced"),
                    );
                    return None;
                }
                Some(Location::New(self.types[&id]))
            }
            LocationKind::NewResult => match result.map(|r| self.m.var(r).ty.clone()) {
                Some(ty) if self.m.is_ordinary(&ty) => Some(Location::NewResult),
                _ => {
                    self.error(
                        codes::FRAME_TARGET,
                        l.span,
                        "`changes only new(result)` needs an action that returns an ordinary object".into(),
                    );
                    None
                }
            },
            LocationKind::Attribute { target, args } => {
                let pattern = ast::Pattern {
                    kind: ast::PatternKind::Ref { target: target.clone(), args: Some(args.clone()) },
                    span: l.span,
                };
                let p = self.pattern(cx, &pattern, Verb::Changes, false, Dormant::Rejected)?;
                self.fixed_at_entry(&p, "a frame target")?;
                let PatternKind::Relation { relation, args, .. } = p.kind else {
                    self.error(
                        codes::FRAME_TARGET,
                        l.span,
                        format!("`changes only {target}`: not a mutable attribute or state"),
                    );
                    return None;
                };
                let r = self.m.relation(relation);
                if !r.mutable || matches!(r.definition, Definition::Derived(_)) {
                    let message = format!(
                        "`changes only {target}`: `{}` is {}, so nothing can change it",
                        r.path,
                        if r.mutable { "derived" } else { "stable" }
                    );
                    self.error(codes::FRAME_TARGET, l.span, message);
                    return None;
                }
                Some(Location::Relation { relation, args })
            }
        }
    }

    fn bounds(&mut self, cx: &Ctx, verb: ContractVerb, list: &[ast::Pattern]) -> Option<Vec<Pattern>> {
        let verb = if verb == ContractVerb::Invokes { Verb::Invokes } else { Verb::Generates };
        let list: Vec<_> = list
            .iter()
            .map(|p| {
                let p = self.pattern(cx, p, verb, false, Dormant::Rejected)?;
                self.fixed_at_entry(&p, "a bound")?;
                Some(p)
            })
            .collect();
        list.into_iter().collect()
    }

    /// Restrictions bind their subjects at entry, before any call returns.
    fn fixed_at_entry(&mut self, p: &Pattern, what: &str) -> Option<()> {
        let mut all = vec![];
        p.for_each_expr(&mut |e| all.push(e));
        self.known_at_entry(all.into_iter(), &format!("{what} is fixed at entry, so it"))
    }

    /// Nothing that only a later return provides.
    fn known_at_entry<'e>(&mut self, all: impl Iterator<Item = &'e Expr>, what: &str) -> Option<()> {
        let mut late = None;
        for e in all {
            e.walk(&mut |e| match &e.kind {
                ExprKind::Var(v) if matches!(self.m.var(*v).role, VarRole::Binding | VarRole::Result) => {
                    late = Some((*v, e.span))
                }
                _ => {}
            })
        }
        let Some((v, span)) = late else { return Some(()) };
        let message = format!("{what} cannot mention `{}`, which is known only later", self.m.var(v).name);
        self.error(codes::LATE_VALUE, span, message);
        None
    }

    /// Report bindings that need each other.
    fn binding_order(&mut self, c: &Contract) {
        let mut waiting: Vec<_> = c.calls.iter().filter(|c| c.body.binding.is_some()).collect();
        loop {
            let open: HashSet<VarId> = waiting.iter().filter_map(|c| c.body.binding).collect();
            let before = waiting.len();
            waiting.retain(|c| c.body.needs.iter().any(|n| open.contains(n)));
            if waiting.is_empty() {
                return;
            }
            if waiting.len() == before {
                let message = "this call needs its own result, directly or through a cycle of bindings";
                self.error(codes::BINDING_CYCLE, waiting[0].span, message.into());
                return;
            }
        }
    }

    /// Required calls, backups included, must not lead back to their method after dispatch.
    fn call_cycles(&mut self) {
        /// One arm of a required call and one of the actions that it can reach.
        struct Step {
            to: usize,
            span: Span,
            how: String,
        }
        fn visit(
            at: usize,
            edges: &[Vec<Step>],
            marks: &mut [u8],
            path: &mut Vec<(usize, usize)>,
            found: &mut Vec<Vec<(usize, usize)>>,
        ) {
            marks[at] = 1;
            for (i, step) in edges[at].iter().enumerate() {
                path.push((at, i));
                match marks[step.to] {
                    0 => visit(step.to, edges, marks, path, found),
                    1 => {
                        let first = path.iter().position(|(from, _)| *from == step.to).expect("it is being visited");
                        found.push(path[first..].to_vec());
                    }
                    _ => {}
                }
                path.pop();
            }
            marks[at] = 2;
        }
        let steps = |m: &Method| {
            let mut out = vec![];
            for c in &m.contract.calls {
                let arms = std::iter::once((&c.body.primary, false)).chain(c.body.backup.iter().map(|b| (b, true)));
                for (call, backup) in arms {
                    for t in &call.candidates {
                        let mut how = if backup { vec!["as the backup".to_string()] } else { vec![] };
                        if call.candidates.len() > 1 {
                            how.push(format!(
                                "one of {} actions that `{}` can reach",
                                call.candidates.len(),
                                self.m.call_text(call)
                            ));
                        }
                        let how = if how.is_empty() { String::new() } else { format!(" ({})", how.join(", ")) };
                        out.push(Step { to: t.index(), span: c.span, how });
                    }
                }
            }
            out
        };
        let edges: Vec<Vec<Step>> = self.m.methods.iter().map(steps).collect();
        let (mut marks, mut found) = (vec![0; edges.len()], vec![]);
        for i in 0..edges.len() {
            if marks[i] == 0 {
                visit(i, &edges, &mut marks, &mut vec![], &mut found);
            }
        }
        for path in found {
            let mut chain = format!("`{}`", self.m.methods[path[0].0].path);
            for (from, i) in &path {
                let step = &edges[*from][*i];
                chain += &format!(" requires `{}`{}", self.m.methods[step.to].path, step.how);
                if (*from, *i) != path[path.len() - 1] {
                    chain += ", which";
                }
            }
            let (from, i) = path[path.len() - 1];
            let message = format!(
                "required calls form a cycle: {chain}; v0.1 rejects every such cycle, whether or not an execution would go around it"
            );
            self.error(codes::CALL_CYCLE, edges[from][i].span, message);
        }
    }

    // ---- Claims ----

    pub fn claims(&mut self) {
        let scopes: Vec<Id> = (0..self.d.syms.syms.len()).filter(|i| self.d.active[*i]).collect();
        for scope in scopes {
            let kind = self.kind(scope);
            if !matches!(kind, Kind::File | Kind::Model | Kind::Entity | Kind::State | Kind::Effect) {
                continue;
            }
            let mut counter = Counter::default();
            for e in &self.d.syms.syms[scope].items {
                let DeclKind::Claim(claim) = &e.decl.kind else { continue };
                let anonymous = counter.next(&self.id_path(scope), claim.kind.keyword());
                let declaration = match &claim.name {
                    Some(n) => join(&self.d.syms.syms[scope].path, &n.text),
                    None => anonymous,
                };
                let owner = self.d.syms.container(scope);
                let decl: &'a Decl = e.decl;
                let state: Option<&'a Decl> = self.d.syms.syms[scope].decl.filter(|_| kind == Kind::State);
                let readings = self.readings(owner, claim.is_static, |v| {
                    visit::walk_decl(v, decl);
                    state.iter().for_each(|s| visit::walk_decl(v, s));
                });
                for r in readings {
                    self.claim(scope, owner, decl, claim, declaration.clone(), r);
                }
            }
        }
    }

    fn claim(&mut self, scope: Id, owner: Id, decl: &'a Decl, claim: &'a ast::Claim, declaration: String, r: Reading) {
        let (mut cx, receiver) = self.member_context(owner, r.heir, claim.is_static);
        let mut binders: Vec<VarId> = receiver.into_iter().collect();
        let mut member = None;
        let core_scope = match self.kind(scope) {
            Kind::File => ClaimScope::File,
            Kind::Model => ClaimScope::Model,
            Kind::Entity if claim.is_static => ClaimScope::Static,
            Kind::Entity => ClaimScope::Entity,
            Kind::Effect => {
                let effect = self.effects[&scope];
                binders = self.m.effect(effect).params.clone();
                cx.locals = binders.iter().map(|p| (self.m.var(*p).name.clone(), *p)).collect();
                cx.this = This::None("an effect has no receiver; name its payload");
                ClaimScope::Effect(effect)
            }
            _ => {
                if claim.is_static {
                    self.error(
                        codes::STATIC_MODIFIER,
                        decl.header,
                        "a state's claims concern its members and cannot be static".into(),
                    );
                }
                let (relation, membership) = self.membership(&mut cx, scope, r.heir, &mut binders, decl.header);
                member = Some(membership);
                ClaimScope::State(relation)
            }
        };
        let Some(mut formula) = self.formula(&cx, &claim.formula) else { return };
        if let Some(member) = member {
            formula = expr(ExprKind::Implies(Box::new(member), Box::new(formula)), Ty::Bool, claim.formula.span);
        }
        let text = format!("{} {}", claim.kind.keyword(), self.m.expr_text(&formula));
        self.read_as(&declaration);
        self.m.claims.push(Claim {
            id: format!("{declaration}{}", r.suffix),
            declaration,
            kind: claim.kind,
            owner: self.owners[&owner],
            scope: core_scope,
            binders,
            covers: r.covers,
            formula,
            // Settled once all definitions are known.
            timing: Timing::World,
            mutable: claim.name.as_ref().is_some_and(|n| n.mutable),
            assumption: assumption(&decl.notes),
            text,
            span: decl.header,
        });
    }

    /// Bind a state's parameters and read its membership, as realized for the heir.
    fn membership(&mut self, cx: &mut Ctx, state: Id, heir: Id, binders: &mut Vec<VarId>, span: Span) -> (RelId, Expr) {
        let declared = self.relations[&state];
        if let DeclKind::State(s) = self.decl(state) {
            binders.extend(self.bind_params(cx, state, heir, &s.params));
        }
        let own = self.lookup(heir, self.d.syms.syms[state].name).and_then(|i| self.relations.get(&i).copied());
        let args = binders.iter().map(|b| self.var_expr(*b, span)).collect();
        (declared, expr(ExprKind::Read(own.unwrap_or(declared), args), Ty::Bool, span))
    }

    // ---- Policies and inventories ----

    pub fn policies(&mut self) {
        let mut scopes: Vec<Id> = (0..self.d.syms.syms.len()).filter(|i| self.d.active[*i]).collect();
        // A selected model keeps the policies of its lexical containers.
        scopes.extend(self.d.scopes(self.d.root).skip(1));
        // An included model keeps those of the models around it, whose gates still count. Files
        // apply their policies only when selected.
        for id in 0..self.d.syms.syms.len() {
            if self.d.active[id] && self.kind(id) == Kind::Model {
                scopes.extend(self.d.scopes(id).skip(1).filter(|s| self.kind(*s) == Kind::Model));
            }
        }
        scopes.sort();
        scopes.dedup();
        for scope in scopes {
            let kind = self.kind(scope);
            let owner = self.d.syms.container(scope);
            let policy_scope = match kind {
                Kind::File => PolicyScope::File,
                Kind::Model => PolicyScope::Model,
                Kind::Entity => PolicyScope::Entity,
                Kind::State => PolicyScope::State(self.relations[&scope]),
                Kind::Effect => PolicyScope::Effect(self.effects[&scope]),
                _ => continue,
            };
            let relevant = |d: &Decl| matches!(d.kind, DeclKind::Policy(_) | DeclKind::ClosedActions(_));
            if !self.d.syms.syms[scope].items.iter().any(|e| relevant(e.decl)) {
                continue;
            }
            let heir = if kind == Kind::File { owner } else { Design::substitute(&self.d.env(owner), owner) };
            let (mut cx, receiver) = match kind {
                Kind::Effect => (self.context(scope, None), None),
                // `self` is every object of the family, whichever realization the design has chosen. What it
                // stands for is no question of roles (D98). Static slots are.
                Kind::Entity | Kind::State => {
                    let (mut cx, receiver) = self.member_context(owner, owner, false);
                    cx.heir = Some(heir);
                    (cx, receiver)
                }
                _ => self.member_context(owner, heir, false),
            };
            let mut binders: Vec<VarId> = receiver.into_iter().collect();
            let mut condition = None;
            match kind {
                Kind::State => {
                    condition =
                        Some(self.membership(&mut cx, scope, owner, &mut binders, self.d.syms.syms[scope].span).1)
                }
                Kind::Effect => cx.this = This::Effect(scope),
                Kind::File => cx.this = This::None(FILE_SCOPE),
                _ => {}
            }
            let place =
                Place { path: self.id_path(scope), issuer: owner, scope: policy_scope, binders, condition, cx: &cx };
            let mut counter = Counter::default();
            for e in &self.d.syms.syms[scope].items {
                match &e.decl.kind {
                    DeclKind::Policy(p) => {
                        let rules = self.policy(&place, p, &e.decl.notes, &mut counter);
                        self.m.policies.extend(rules);
                    }
                    DeclKind::ClosedActions(a) => {
                        let id = counter.next(&place.path, "closed");
                        self.inventory(&place, id, a, e.decl);
                    }
                    _ => {}
                }
            }
        }
    }

    fn policy(&mut self, place: &Place, p: &ast::Policy, group: &[Note], counter: &mut Counter) -> Vec<Policy> {
        let mut out = vec![];
        for rule in &p.rules {
            let id = counter.next(&place.path, p.kind.keyword());
            if let Some(mut policy) = self.rule(place, p.kind, id, rule) {
                policy.assumption = assumption(&rule.notes).or_else(|| assumption(group));
                out.push(policy);
            }
        }
        out
    }

    fn selector(&mut self, cx: &Ctx, s: &ast::Selector, verb: Verb, actor: bool) -> Option<Selector> {
        let mut pattern = self.pattern(cx, &s.pattern, verb, actor, Dormant::Allowed);
        let except: Vec<_> = s.except.iter().map(|p| self.pattern(cx, p, verb, actor, Dormant::Allowed)).collect();
        let except: Vec<Pattern> = except.into_iter().collect::<Option<_>>()?;
        if let Some(p) = &mut pattern {
            for e in &except {
                let (all, not) = (&mut p.matches, &e.matches);
                all.methods.retain(|x| !not.methods.contains(x));
                all.open_owners.retain(|x| !not.open_owners.contains(x));
                all.relations.retain(|x| !not.relations.contains(x));
                all.effects.retain(|x| !not.effects.contains(x));
                all.types.retain(|x| !not.types.contains(x));
                all.external &= !not.external;
            }
        }
        Some(Selector { pattern: pattern?, except })
    }

    /// In a state `self` is one object. With `creates self` it is the one that is introduced, which cannot
    /// be the one that acts as well (D96). An exception ties nobody.
    fn one_newcomer(&mut self, place: &Place, r: &ast::Rule, subject: &Subject, target: &Selector) -> Option<()> {
        let (PolicyScope::State(_), Verb::Creates, PatternKind::Receiver(v), Subject::Selector(who)) =
            (place.scope, r.verb, &target.pattern.kind, subject)
        else {
            return Some(());
        };
        let is_self = |e: &Expr| matches!(e.kind, ExprKind::Var(x) if x == *v);
        let acts = match &who.pattern.kind {
            PatternKind::Receiver(x) => x == v,
            PatternKind::ReceiverMembers(e) => is_self(e),
            PatternKind::Method { slot, receiver: Some(e), .. } => {
                let mut all = self.m.slot(*slot).implementations.iter();
                is_self(e) && all.any(|i| matches!(self.m.method(*i).receiver, Receiver::Instance(_)))
            }
            _ => false,
        };
        if !acts {
            return Some(());
        }
        let Ty::Named(t) = self.m.var(*v).ty else { return Some(()) };
        let family = self.m.ty(t).path.clone();
        let short = family.rsplit('.').next().unwrap_or(&family).to_string();
        let message = "in a state `self` is one object, which cannot be both the one that creates and the one created";
        let help = format!("write `creates {short}` for what an existing `{short}` in this state may create");
        self.diags.push(Diagnostic::error(codes::POLICY_TARGET, r.span, message.to_string()).with_help(&help));
        None
    }

    fn rule(&mut self, place: &Place, kind: PolicyKind, id: String, r: &ast::Rule) -> Option<Policy> {
        let in_method = matches!(place.scope, PolicyScope::Method(_));
        let subject = match &r.subject {
            ast::Subject::Tree if !in_method || kind == PolicyKind::Permits => {
                let message = "`tree` is available only in a `blocks` rule inside an action";
                self.error(codes::TREE_FORM, r.span, message.into());
                None
            }
            ast::Subject::Tree => Some(Subject::Tree),
            ast::Subject::Selector(s) => self.selector(place.cx, s, r.verb, true).map(Subject::Selector),
        };
        let target = self.selector(place.cx, &r.target, r.verb, false);
        let (subject, target) = (subject?, target?);
        let mut patterns: Vec<&Pattern> = std::iter::once(&target.pattern).chain(&target.except).collect();
        if let Subject::Selector(s) = &subject {
            patterns.extend(std::iter::once(&s.pattern).chain(&s.except));
        }
        for p in patterns {
            self.fixed_at_entry(p, "a policy")?;
        }
        self.one_newcomer(place, r, &subject, &target)?;
        let (subject, target) = (self.whole_entity(place, subject), self.whole_target(place, target));
        let mut gate = None;
        let mut unreachable = vec![];
        if kind == PolicyKind::Permits {
            let opened = self.gate(place, r, &target)?;
            gate = Some(opened.0);
            unreachable = opened.1;
        } else {
            if let Some(at) = &r.at {
                self.error(
                    codes::GATE_NOT_ON_PATH,
                    at.span,
                    "`at` names the gate a grant opens; `blocks` applies everywhere and takes none".into(),
                );
                return None;
            }
        }
        let dormant = |p: &Pattern| matches!(p.kind, PatternKind::Inactive);
        let subject_dormant = matches!(&subject, Subject::Selector(s) if dormant(&s.pattern));
        let who = match &subject {
            Subject::Tree => "tree".to_string(),
            Subject::Selector(s) => self.m.selector_text(s),
        };
        let mut text = format!("{} {who} {} {}", kind.keyword(), r.verb.keyword(), self.m.selector_text(&target));
        let named = match gate {
            Some(Gate::At(item)) => Some(item),
            Some(Gate::Declared(slot, _)) => Some(Item::Slot(slot)),
            _ => None,
        };
        if let (Some(item), Some(_)) = (named, &r.at) {
            text += &format!(" at {}", self.m.item_path(item));
        }
        if let Some(c) = &place.condition {
            text += &format!(" in {}", self.m.expr_text(c));
        }
        self.read_as(&id);
        Some(Policy {
            id,
            kind,
            issuer: self.owners[&place.issuer],
            scope: place.scope,
            binders: place.binders.clone(),
            condition: place.condition.clone(),
            dormant: subject_dormant || dormant(&target.pattern),
            subject,
            verb: r.verb,
            target,
            gate,
            unreachable,
            contribution: None,
            review: None,
            assumption: None,
            text,
            span: r.span,
        })
    }

    /// `self.*` in the body of an entity speaks of the entity as a whole, like `self` and like
    /// `Entity.*`: its static members are part of it (decision 8). For a value, such as `self` in a
    /// state, it means the members of that object. Only policies are read so.
    fn whole_entity(&self, place: &Place, subject: Subject) -> Subject {
        match subject {
            Subject::Selector(s) => Subject::Selector(self.whole_target(place, s)),
            tree => tree,
        }
    }

    fn whole_target(&self, place: &Place, mut s: Selector) -> Selector {
        if place.scope == PolicyScope::Entity {
            for p in std::iter::once(&mut s.pattern).chain(&mut s.except) {
                if let PatternKind::ReceiverMembers(Expr { kind: ExprKind::Var(v), .. }) = p.kind {
                    if place.binders.contains(&v) {
                        p.kind = PatternKind::Receiver(v);
                    }
                }
            }
        }
        s
    }

    /// The models that a model brings together: itself, those nested in it, and what they include. Being
    /// active, imported or selected for other reasons does not count.
    fn composition(&self, issuer: Id) -> BTreeSet<OwnerId> {
        let (mut found, mut open) = (BTreeSet::new(), vec![issuer]);
        while let Some(id) = open.pop() {
            if self.kind(id) != Kind::Model || !found.insert(self.owners[&id]) {
                continue;
            }
            open.extend(
                self.d.syms.syms[id].items.iter().filter_map(|e| e.sym).filter(|s| self.owners.contains_key(s)),
            );
            open.extend(self.d.included.get(&id).into_iter().flatten());
        }
        found
    }

    /// D41: whoever issues a rule must have a say over everything that it covers.
    pub fn issuers(&mut self) {
        self.off_paths();
        let ids: HashMap<OwnerId, Id> = self.owners.iter().map(|(id, o)| (*o, *id)).collect();
        let auth = Authority::new(&self.m);
        let mut composed: HashMap<OwnerId, BTreeSet<OwnerId>> = HashMap::new();
        let mut found = vec![];
        for p in auth.issued() {
            let parts = composed.entry(p.issuer).or_insert_with(|| self.composition(ids[&p.issuer]));
            if let Some((who, what)) = auth.unrelated(p, parts) {
                let code = if p.kind == PolicyKind::Permits { codes::INVALID_ISSUER } else { codes::THIRD_PARTY_BLOCK };
                let narrow = |m: &Model| {
                    let path = &m.owner(p.issuer).path;
                    format!(". Narrow the rule, for instance to targets in `{path}`, or issue it where both belong")
                };
                let (issuer, help) = match p.scope {
                    PolicyScope::Method(slot) => (
                        &self.m.slot(slot).path,
                        ". A rule in an action speaks for that action only; move it out".into(),
                    ),
                    PolicyScope::Effect(e) => (
                        &self.m.effect(e).path,
                        ". A rule in an effect speaks for that effect only; move it out".into(),
                    ),
                    _ => (&self.m.owner(p.issuer).path, narrow(&self.m)),
                };
                let message = format!(
                    "`{issuer}` has no say over {who} {} {what}: it controls neither, and does not compose both{help}",
                    p.verb.keyword()
                );
                found.push((code, p.span, message));
            }
        }
        for (code, span, message) in found {
            // Such a rule is invalid as a whole, so which gates it would open is no question any more.
            self.diags.retain(|d| d.code != codes::PARTIAL_GRANT || d.span != span);
            self.error(code, span, message);
        }
    }

    /// The gate named by `at` has to be on the way to everything that the rule covers, whatever object it
    /// is used on (D61, answer 4).
    fn off_paths(&mut self) {
        let auth = Authority::new(&self.m);
        let found: Vec<_> = auth.issued().filter_map(|p| Some((p.span, auth.off_path(p)?))).collect();
        let covers = |u: &Unplaced| auth.issued().any(|p| p.span == u.rule && auth.covers_something(p));
        let unplaced: Vec<_> = self.unplaced.iter().map(|u| (u.clone(), covers(u))).collect();
        for (u, covers) in unplaced {
            // A gate that has nothing to do with the target is the mistake, whoever could open it (D97).
            match (u.message, u.private) {
                (Some(message), _) if !covers => self.error(codes::GATE_NOT_ON_PATH, u.at, message),
                (_, Some(message)) if !found.iter().any(|(rule, _)| *rule == u.rule) => {
                    self.error(codes::INVALID_ISSUER, u.rule, message)
                }
                _ => {}
            }
        }
        for (span, (item, off)) in found {
            let message = format!("gate `{}` does not lie on the way to `{off}`", self.m.item_path(item));
            self.error(codes::GATE_NOT_ON_PATH, span, message);
        }
    }

    /// Nothing more is said about a rule that is invalid.
    fn is_rejected(&self, span: Span) -> bool {
        self.diags.iter().any(|d| d.is_error() && d.span == span)
    }

    fn for_policies(&mut self, mut f: impl FnMut(&mut Policy)) {
        self.m.policies.iter_mut().for_each(&mut f);
        self.m.methods.iter_mut().flat_map(|x| &mut x.contract.policies).for_each(f);
    }

    /// Warn about private gates between what a grant names and what it covers (D61, answer 6).
    pub fn closed_gates(&mut self) {
        let auth = Authority::new(&self.m);
        let mut found: HashMap<(String, Span), Vec<String>> = HashMap::new();
        let mut warnings = vec![];
        for p in auth.issued().filter(|p| !self.is_rejected(p.span)) {
            let closed = auth.closed(p, &self.named_boundaries(&p.target.pattern));
            if closed.is_empty() {
                continue;
            }
            let each = closed
                .iter()
                .map(|c| format!("`{}`, which only `{}` can, before {}", c.gate, c.controller, c.behind.join(", ")));
            let mut message = format!("this grant does not open private {}", each.collect::<Vec<_>>().join("; nor "));
            let kept = p.contribution.clone().unwrap_or_default();
            message += &match kept.opens.is_empty() {
                true => ". It contributes nothing else".to_string(),
                false => format!(". It still opens {}", kept.opens.join(", ")),
            };
            warnings.push(Diagnostic::warning(codes::PARTIAL_GRANT, p.span, message));
            found.insert((p.id.clone(), p.span), closed.into_iter().map(|c| c.gate).collect());
        }
        self.diags.extend(warnings);
        self.for_policies(|p| {
            if let Some(gates) = found.get(&(p.id.clone(), p.span)) {
                p.unreachable = gates.clone();
            }
        });
    }

    /// The gate of the declaration or collection that a pattern names, and those around it.
    fn named_boundaries(&self, p: &Pattern) -> Vec<(Item, OwnerId)> {
        let Some(item) = self.named_root(p) else { return vec![] };
        let (mut out, mut next) = match item {
            Item::Owner(o) => (vec![(item, o)], self.m.owner(o).parent),
            _ => {
                let declared = self.declaring(p).map(|m| m.declared_by).or(self.m.gate_of(item).0);
                (declared.map(|o| (item, o)).into_iter().collect(), declared)
            }
        };
        while let Some(o) = next {
            out.push((Item::Owner(o), o));
            next = self.m.owner(o).parent;
        }
        out
    }

    /// Say what rules come to, and warn where that is hardly what was meant (D61).
    pub fn reviews(&mut self) {
        const SHOWN: usize = 4;
        let listed = |all: Vec<String>| {
            let more = all.len().saturating_sub(SHOWN);
            let shown = all.into_iter().take(SHOWN).collect::<Vec<_>>().join("; ");
            if more > 0 {
                format!("{shown}; and {more} more")
            } else {
                shown
            }
        };
        let auth = Authority::new(&self.m);
        let mut found = vec![];
        let mut reviews: HashMap<(String, Span), (Review, Vec<MethodId>, Selected)> = HashMap::new();
        for p in auth.issued().filter(|p| !self.is_rejected(p.span)) {
            let writes = auth.condition_writes(p);
            if !writes.is_empty() {
                let one = |w: ConditionWrite| {
                    let path = w.path.iter().map(|r| format!("`{r}`")).collect::<Vec<_>>().join(" through ");
                    format!("{} may itself change {path}, on which it depends whether it {}", w.actor, w.action)
                };
                let what = if p.kind == PolicyKind::Permits { "grant" } else { "prohibition" };
                let message = format!(
                    "permission-condition-write: whom this {what} is about may change whether it applies: {}",
                    listed(writes.into_iter().map(one).collect())
                );
                found.push(Diagnostic::warning(codes::CONDITION_WRITE, p.span, message));
            }
            let (pairs, _) = auth.empty_exceptions(p);
            if !pairs.is_empty() {
                let one = |(who, what, unless): (String, String, Option<String>)| {
                    let unless = unless.map_or(String::new(), |c| format!(" unless {c}"));
                    format!("{who} still {} {what}{unless}", p.verb.keyword())
                };
                let message = format!(
                    "ineffective-exception: `except` takes these out of this grant only, and they are admitted as declared inside: {}; only `blocks` keeps them out",
                    listed(pairs.into_iter().map(one).collect())
                );
                found.push(Diagnostic::warning(codes::INEFFECTIVE_EXCEPTION, p.span, message));
            }
            let explained = |d: &&Diagnostic| {
                d.span == p.span && (d.code == codes::PARTIAL_GRANT || d.code == codes::REDUNDANT_GRANT)
            };
            let review = auth.review(p);
            if auth.is_ineffective(p) && !self.diags.iter().any(|d| explained(&d)) {
                let mut message =
                    "ineffective-grant: this grant opens no gate, whoever uses it. It covers ".to_string();
                message += &listed(review.covers.clone());
                if matches!(p.gate, Some(Gate::At(_) | Gate::Declared(..))) {
                    message += ". `at` limits it to one gate; without that it is for all that its issuer controls";
                }
                found.push(Diagnostic::warning(codes::INEFFECTIVE_GRANT, p.span, message));
            }
            let (actors, targets) = auth.selected(p);
            reviews.insert((p.id.clone(), p.span), (review, actors, targets));
        }
        self.diags.extend(found);
        self.for_policies(|p| {
            let Some((review, actors, targets)) = reviews.get(&(p.id.clone(), p.span)) else { return };
            p.review = Some(review.clone());
            // What is selected through an object, and not by where it is declared.
            if let Subject::Selector(s) = &mut p.subject {
                merge(&mut s.pattern.matches.methods, actors);
            }
            let all = &mut p.target.pattern.matches;
            merge(&mut all.methods, &targets.methods);
        });
    }

    /// What each grant contributes to. Needs everything else.
    pub fn contributions(&mut self) {
        let auth = Authority::new(&self.m);
        let of = |all: &[Policy]| -> Vec<Contribution> { all.iter().map(|p| auth.contribution(p)).collect() };
        let own = of(&self.m.policies);
        let inner: Vec<_> = self.m.methods.iter().map(|x| of(&x.contract.policies)).collect();
        let put = |all: &mut [Policy], found: Vec<Contribution>| {
            all.iter_mut().zip(found).for_each(|(p, c)| p.contribution = (p.kind == PolicyKind::Permits).then_some(c))
        };
        put(&mut self.m.policies, own);
        self.m.methods.iter_mut().zip(inner).for_each(|(x, c)| put(&mut x.contract.policies, c));
    }

    /// Warn about grants that look like restrictions and change nothing.
    pub fn redundant_grants(&mut self) {
        const SHOWN: usize = 4;
        let auth = Authority::new(&self.m);
        let mut found = vec![];
        for p in auth.issued() {
            let Some(others) = auth.redundant(p) else { continue };
            let mut names: Vec<String> = others.iter().map(|a| auth.actor_path(*a)).collect();
            names.sort();
            let more = names.len().saturating_sub(SHOWN);
            names.truncate(SHOWN);
            let mut message =
                "this grant changes nothing: whoever it names is declared inside and admitted anyway".to_string();
            if !names.is_empty() {
                message += &format!(". Without a grant that also goes for {}", names.join(", "));
            }
            if more > 0 {
                message += &format!(" and {more} more");
            }
            if !names.is_empty() {
                message += "; only `blocks` keeps them out";
            }
            found.push(Diagnostic::warning(codes::REDUNDANT_GRANT, p.span, message));
        }
        self.diags.extend(found);
    }

    /// The declaration a selector names as a whole, with the owner that directly declares it.
    /// A method counts as declared where the named type finds it, override or not.
    fn named_item(&self, p: &Pattern) -> Option<Item> {
        match &p.kind {
            PatternKind::Receiver(v) => match self.m.var(*v).ty {
                Ty::Named(t) => self.m.entity(t).map(|e| Item::Owner(e.scope)),
                _ => None,
            },
            PatternKind::Owner(o) => Some(Item::Owner(p.role.unwrap_or(*o))),
            PatternKind::Method { slot, .. } => Some(Item::Slot(*slot)),
            PatternKind::Effect { effect, .. } => Some(Item::Effect(*effect)),
            _ => None,
        }
    }

    /// The most derived declaration of the method a pattern selects, as seen from the named type.
    fn declaring(&self, p: &Pattern) -> Option<&Method> {
        let PatternKind::Method { slot, within, receiver, .. } = &p.kind else { return None };
        // As the role declares it. An override by the implementation has a gate of its own (D98).
        let role = p.role.and_then(|o| match self.m.owner(o).kind {
            OwnerKind::Entity(t) => Some(t),
            _ => None,
        });
        let ty = role.or(*within).or(receiver.as_ref().and_then(|e| match e.ty {
            Ty::Named(t) => Some(t),
            _ => None,
        }));
        let mut all = self.m.slot(*slot).implementations.iter().map(|i| self.m.method(*i));
        all.find(|m| m.ty == ty)
    }

    /// The gate that a grant opens. Checks that it lies on the way to every target and that this
    /// issuer may open it.
    fn gate(&mut self, place: &Place, r: &ast::Rule, target: &Selector) -> Option<(Gate, Vec<String>)> {
        let Some(at) = &r.at else { return self.path_gate(place, r, target) };
        self.named = None;
        let found = self.reference(place.cx, at)?;
        // The gate that is written is that of the role, not that of its implementation (D98).
        let role = match (&at.root, place.cx.this) {
            (Root::Receiver, This::Model(by)) => Some((place.issuer, by)),
            (Root::Receiver, _) => None,
            _ => self.named,
        };
        let as_written = |id: Id| role.filter(|(_, by)| *by == id).map_or(id, |(role, _)| role);
        let (item, declared) = match found {
            Res::Value(Expr { kind: ExprKind::Var(_), ty: Ty::Named(t), .. }) if matches!(at.root, Root::Receiver) => {
                (Item::Owner(self.m.entity(t)?.scope), None)
            }
            Res::Space(id) | Res::Type(id) if self.owners.contains_key(&as_written(id)) => {
                (Item::Owner(self.owners[&as_written(id)]), None)
            }
            Res::Effect(id) => (Item::Effect(self.effects[&id]), None),
            Res::Member { id, ty, .. } if self.kind(id) == Kind::Method => {
                let (owner, name) = (ty.unwrap_or_else(|| self.d.syms.container(id)), self.d.syms.syms[id].name);
                let own = self.methods.get(&(as_written(owner), name)).unwrap_or(&self.methods[&(owner, name)]);
                let m = self.m.method(*own);
                (Item::Slot(m.slot), Some((m.declared_by, m.access)))
            }
            // Said before anything about the way to the target: no way leads through a fact.
            Res::Member { .. } => {
                let message = format!("`{at}` states a fact. Facts have no gate, so a grant cannot open one `at` it");
                let help = "`at` names the action, effect, entity or model whose own gate the grant opens";
                self.diags.push(Diagnostic::error(codes::GATE_KIND, at.span, message).with_help(help));
                return None;
            }
            _ => {
                self.error(codes::GATE_NOT_ON_PATH, at.span, format!("`{at}` is not an active gate"));
                return None;
            }
        };
        // Overrides lie in the owners that declare them, not where the slot was introduced.
        let methods = target.pattern.matches.methods.iter().map(|m| self.m.method(*m));
        let mut destinations: Vec<(Item, Option<OwnerId>, String)> =
            methods.map(|m| (Item::Slot(m.slot), Some(m.declared_by), m.declaration.clone())).collect();
        let mut others = match self.named_item(&target.pattern) {
            // A collection stands for its members, unlike a declaration.
            Some(_) if is_collection(&target.pattern) => self.destinations(target),
            Some(item) if destinations.is_empty() => vec![item],
            _ => self.destinations(target),
        };
        others.extend(target.pattern.matches.open_owners.iter().map(|o| Item::Owner(*o)));
        if others.is_empty() && destinations.is_empty() {
            others.extend(self.named_root(&target.pattern));
        }
        let listed = !destinations.is_empty();
        for i in others.into_iter().filter(|i| !listed || !matches!(i, Item::Slot(_))) {
            destinations.push((i, self.m.gate_of(i).0, self.m.item_path(i).to_string()));
        }
        let on_path = |(d, owner, _): &&(Item, Option<OwnerId>, String)| {
            let mut next = *owner;
            while let Some(o) = next.filter(|o| Item::Owner(*o) != item) {
                next = self.m.owner(o).parent;
            }
            *d == item || next.is_some()
        };
        // What the rule really covers is known later, see `off_paths`.
        let later = target.pattern.matches != Matches::default();
        // Nothing is declared there. What its objects inherit may be there all the same.
        let message = destinations
            .iter()
            .find(|d| !later && !on_path(d))
            .map(|(_, _, off)| format!("gate `{}` does not lie on the way to `{off}`", self.m.item_path(item)));
        let private = self.closed_to(place, item, declared);
        if message.is_some() || private.is_some() {
            self.unplaced.push(Unplaced { rule: r.span, at: at.span, message, private });
        }
        let gate = match (item, declared) {
            (Item::Slot(slot), Some((by, _))) => Gate::Declared(slot, by),
            _ => Gate::At(item),
        };
        Some((gate, vec![]))
    }

    /// The declaration or the boundary of the collection that a pattern names, in either spelling.
    fn named_root(&self, p: &Pattern) -> Option<Item> {
        match &p.kind {
            PatternKind::Members(o) => Some(Item::Owner(p.role.unwrap_or(*o))),
            PatternKind::ReceiverMembers(Expr { ty: Ty::Named(t), .. }) => {
                self.m.entity(*t).map(|e| Item::Owner(e.scope))
            }
            _ => self.named_item(p),
        }
    }

    /// A grant without `at` (D50). What it names must be open to this issuer. Private gates that only
    /// the expansion leads to are left out with a warning.
    fn path_gate(&mut self, place: &Place, r: &ast::Rule, target: &Selector) -> Option<(Gate, Vec<String>)> {
        let named = self.named_root(&target.pattern);
        if let Some(item) = named {
            let declared = self.declaring(&target.pattern).map(|m| (m.declared_by, m.access));
            self.may_open(place, item, declared, r.span)?;
        }
        // What it leaves closed is found later, see `closed_gates`.
        Some((Gate::Path(named), vec![]))
    }

    fn destinations(&self, target: &Selector) -> Vec<Item> {
        let all = &target.pattern.matches;
        let mut out: Vec<Item> = all.methods.iter().map(|m| Item::Slot(self.m.method(*m).slot)).collect();
        out.extend(all.effects.iter().map(|e| Item::Effect(*e)));
        out.extend(all.types.iter().filter_map(|t| self.m.entity(*t)).map(|e| Item::Owner(e.scope)));
        out.sort();
        out.dedup();
        out
    }

    /// A private gate opens only from its own declaration: for an attribute or method, from the
    /// entity or model that directly declares it; for a model, entity or effect, from its own
    /// suite. State bodies speak for their entity; method bodies speak for nobody else.
    fn opens(&self, place: &Place, item: Item, declared: Option<(OwnerId, Access)>) -> bool {
        let (owner, own) = self.m.gate_of(item);
        let (owner, own) = declared.map_or((owner, own), |(o, a)| (Some(o), a));
        if own != Access::Private {
            return true;
        }
        let issuer = self.owners[&place.issuer];
        let direct =
            matches!(place.scope, PolicyScope::File | PolicyScope::Model | PolicyScope::Entity | PolicyScope::State(_));
        match item {
            Item::Owner(o) => direct && issuer == o,
            Item::Effect(e) => place.scope == PolicyScope::Effect(e),
            Item::Slot(_) => direct && owner == Some(issuer),
        }
    }

    fn may_open(&mut self, place: &Place, item: Item, declared: Option<(OwnerId, Access)>, span: Span) -> Option<()> {
        match self.closed_to(place, item, declared) {
            None => Some(()),
            Some(message) => {
                self.error(codes::INVALID_ISSUER, span, message);
                None
            }
        }
    }

    /// Why this issuer may not open a private gate.
    fn closed_to(&self, place: &Place, item: Item, declared: Option<(OwnerId, Access)>) -> Option<String> {
        if self.opens(place, item, declared) {
            return None;
        }
        let path = self.m.item_path(item);
        let who = match item {
            Item::Owner(_) | Item::Effect(_) => format!("only `{path}` itself can open it"),
            _ => {
                let owner = declared.map(|d| d.0).or(self.m.gate_of(item).0).expect("members have an owner");
                format!(
                    "only `{}`, which declares it, can grant access, directly in its own body",
                    self.m.owner(owner).path
                )
            }
        };
        Some(format!("`{path}` is private: {who}"))
    }

    /// Changes are listed for independent facts only (D73). What is derived changes with its sources, and
    /// what is abstract has tuples only where it is realized.
    fn changeable(&mut self, p: &Pattern) -> Option<()> {
        let PatternKind::Relation { relation, .. } = p.kind else { return Some(()) };
        let r = self.m.relation(relation);
        let why = match (&r.definition, r.mutable) {
            (_, false) => "it is stable, so it never changes",
            (Definition::Derived(_), _) => {
                "it is derived, so it changes with what its definition mentions; list the sources of that"
            }
            (Definition::Abstract, _) => {
                "it is abstract and has no tuples of its own; list the sources of the attribute that realizes it"
            }
            (Definition::Primitive(_), _) => return Some(()),
        };
        let message = format!("no inventory of changes for `{}`: {why}", r.path);
        self.error(codes::POLICY_TARGET, p.span, message);
        None
    }

    fn inventory(&mut self, place: &Place, id: String, a: &'a ast::ActionInventory, decl: &Decl) {
        let target = self.pattern(place.cx, &a.target, a.verb, false, Dormant::Rejected);
        let target = target.filter(|t| self.changeable(t).is_some());
        let mut rows = vec![];
        for e in &a.entries {
            if e.verb != a.verb {
                let message = format!(
                    "every row of this `closed` block says `{}`, like its header, not `{}`",
                    a.verb.keyword(),
                    e.verb.keyword()
                );
                self.error(codes::INVENTORY_ROW, e.header, message);
                continue;
            }
            let actor = self.pattern(place.cx, &e.actor, a.verb, true, Dormant::Rejected);
            let row = self.pattern(place.cx, &e.target, a.verb, false, Dormant::Rejected);
            let (Some(actor), Some(row), Some(target)) = (actor, row, &target) else { continue };
            if !self.inside(&row, target) {
                let message = format!("`{}` is outside the header `{}`", row.text, target.text);
                self.error(codes::INVENTORY_ROW, e.header, message);
            }
            rows.push(InventoryRow { actor, target: row, span: e.header });
        }
        let Some(target) = target else { return };
        let listed: Vec<_> =
            rows.iter().map(|r| format!("{} {} {}", r.actor.text, a.verb.keyword(), r.target.text)).collect();
        let listed = if listed.is_empty() { "nothing".to_string() } else { listed.join("; ") };
        self.read_as(&id);
        self.m.inventories.push(Inventory {
            id,
            owner: self.owners[&place.issuer],
            verb: a.verb,
            binders: place.binders.clone(),
            text: format!("closed * {} {}: {listed}", a.verb.keyword(), target.text),
            target,
            rows,
            assumption: assumption(&decl.notes)
                .or_else(|| assumption(&a.pass_notes))
                .or_else(|| a.entries.iter().find_map(|row| assumption(&row.notes))),
            span: decl.header,
        });
    }

    // ---- Dependency checks ----

    pub fn checks(&mut self) {
        for file in self.active(Kind::File) {
            for e in &self.d.syms.syms[file].items {
                let DeclKind::Checks { claim, without } = &e.decl.kind else { continue };
                let claim = self.claim_id(file, claim, ClaimKind::Requires);
                let without = self.claim_id(file, without, ClaimKind::Ensures);
                if let (Some(claim), Some(without)) = (claim, without) {
                    self.m.checks.push(Check { claim, without, span: e.decl.header });
                }
            }
        }
    }

    /// Resolve the path of a named claim, which may also be a clause of a method or state.
    fn claim_id(&mut self, scope: Id, p: &ast::Path, wanted: ClaimKind) -> Option<String> {
        let names: Vec<&str> = p.segments.iter().map(|s| s.text.as_str()).collect();
        let mut id = None;
        if let Some((mut at, mut used)) = self.d.syms.first(scope, &names) {
            while let Some(next) = names.get(used).and_then(|n| self.lookup(at, n)) {
                (at, used) = (next, used + 1);
            }
            let path = names[used..].iter().fold(self.d.syms.syms[at].path.clone(), |path, n| join(&path, n));
            id = Some(path);
        }
        let clauses = self.m.methods.iter().flat_map(|m| {
            let of = |list: &'_ [Clause<Expr>], kind| list.iter().map(|c| (c.id.clone(), kind)).collect::<Vec<_>>();
            [of(&m.contract.requires, ClaimKind::Requires), of(&m.contract.ensures, ClaimKind::Ensures)].concat()
        });
        let all = self.m.claims.iter().map(|c| (c.declaration.clone(), c.kind)).chain(clauses);
        let found = id.and_then(|id| all.into_iter().find(|(n, _)| *n == id));
        match found {
            Some((id, kind)) if kind == wanted => Some(id),
            Some((id, kind)) => {
                let message = format!(
                    "`{id}` is `{}`; `checks R without P` names a `requires` first and an `ensures` second",
                    kind.keyword()
                );
                self.error(codes::WRONG_KIND, p.span, message);
                None
            }
            None => {
                self.error(codes::UNRESOLVED_NAME, p.span, format!("no active claim is named `{p}`"));
                None
            }
        }
    }

    // ---- Annotations ----

    pub fn annotations(&mut self) {
        let mut scopes: Vec<Id> = (0..self.d.syms.syms.len()).filter(|i| self.d.active[*i]).collect();
        scopes.extend(self.d.scopes(self.d.root).skip(1));
        scopes.sort();
        scopes.dedup();
        for scope in scopes {
            if !matches!(self.kind(scope), Kind::File | Kind::Model | Kind::Entity | Kind::State | Kind::Effect) {
                continue;
            }
            let path = self.id_path(scope);
            let mut counter = Counter::default();
            for e in &self.d.syms.syms[scope].items {
                let d: &'a Decl = e.decl;
                let active = e.sym.map_or(self.d.active[scope], |s| self.d.active[s]);
                let policy = matches!(d.kind, DeclKind::Policy(_) | DeclKind::ClosedActions(_));
                if !active && !policy {
                    continue;
                }
                let own = e.sym.map(|s| self.d.syms.syms[s].path.clone());
                let target = match &d.kind {
                    DeclKind::Policy(p) => {
                        self.policy_notes(&path, p, &d.notes, &mut counter);
                        continue;
                    }
                    DeclKind::ClosedActions(a) => {
                        let id = counter.next(&path, "closed");
                        for (i, row) in a.entries.iter().enumerate() {
                            self.notes(&format!("{id}.row[{}]", i + 1), None, &row.notes);
                        }
                        self.notes(&id, None, &a.pass_notes);
                        id
                    }
                    DeclKind::Claim(c) => {
                        let anonymous = counter.next(&path, c.kind.keyword());
                        own.unwrap_or(anonymous)
                    }
                    DeclKind::Closes(i) | DeclKind::ClosedMembers { inventory: i, .. } => match &i.kind {
                        ast::InventoryKind::Methods => format!("{path}#closes-actions"),
                        ast::InventoryKind::Descendants(p) => {
                            let names: Vec<&str> = p.segments.iter().map(|s| s.text.as_str()).collect();
                            let family = self.d.raw(scope, &names).map(|f| self.d.syms.syms[f].path.clone());
                            format!("{}#closes-descendants", family.unwrap_or_default())
                        }
                    },
                    DeclKind::Method(m) => {
                        let own = own.expect("actions are named");
                        self.clause_notes(&own, m);
                        own
                    }
                    DeclKind::Import(_) => counter.next(&path, "imports"),
                    DeclKind::Includes(_) => counter.next(&path, "includes"),
                    DeclKind::Uses { .. } => counter.next(&path, "uses"),
                    DeclKind::RequiresImplementation(_) => counter.next(&path, "implementation"),
                    DeclKind::Checks { .. } => counter.next(&path, "checks"),
                    _ => own.unwrap_or_default(),
                };
                let constraint = matches!(&d.kind, DeclKind::Claim(c) if c.kind == ClaimKind::Ensures)
                    || matches!(
                        d.kind,
                        DeclKind::Closes(_) | DeclKind::ClosedMembers { .. } | DeclKind::ClosedActions(_)
                    )
                    || e.sym.is_some_and(|s| self.kind(s) == Kind::Entity && self.d.syms.is_final(s));
                self.assumption_target(&d.notes, constraint);
                self.notes(&target, e.sym, &d.notes);
            }
        }
    }

    fn assumption_target(&mut self, notes: &[Note], constraint: bool) {
        for n in notes.iter().filter(|n| !constraint && matches!(n.kind, NoteKind::Assumption(_))) {
            let message = "an assumption records reliance on an `ensures`, an action clause, a policy, an inventory \
                           or `final`; here it changes nothing";
            self.warn(codes::ASSUMPTION_TARGET, n.span, message.into());
        }
    }

    fn policy_notes(&mut self, path: &str, p: &ast::Policy, group: &[Note], counter: &mut Counter) {
        for rule in &p.rules {
            let id = counter.next(path, p.kind.keyword());
            self.notes(&id, None, &rule.notes);
            // An annotation on a grouped policy covers each of its rows.
            self.notes(&id, None, group);
        }
    }

    fn clause_notes(&mut self, path: &str, m: &'a ast::Method) {
        let (mut counter, mut policies) = (Counter::default(), Counter::default());
        for c in m.body.iter().flatten() {
            let kind = match &c.kind {
                ClauseKind::Pass => {
                    self.assumption_target(&c.notes, false);
                    self.notes(path, None, &c.notes);
                    continue;
                }
                ClauseKind::Policy(p) => {
                    self.policy_notes(path, p, &c.notes, &mut policies);
                    continue;
                }
                ClauseKind::Claim(claim) => claim.kind.keyword(),
                ClauseKind::AcceptsIf(_) => "accepts",
                ClauseKind::RejectsIf(_) => "rejects",
                ClauseKind::Returns(_) => "returns",
                ClauseKind::Changes(_) => "changes",
                ClauseKind::Invokes(_) => "invokes",
                ClauseKind::Generates(_) => "generates",
                ClauseKind::Only { verb: ContractVerb::Invokes, .. } => "invokes-only",
                ClauseKind::Only { .. } => "generates-only",
                ClauseKind::OnlyWhile { verb: ContractVerb::Invokes, .. } => "invokes-only-while",
                ClauseKind::OnlyWhile { .. } => "generates-only-while",
                ClauseKind::Never { verb: ContractVerb::Invokes, .. } => "never-invokes",
                ClauseKind::Never { .. } => "never-generates",
            };
            let mut id = counter.next(path, kind);
            if let ClauseKind::Claim(ast::Claim { name: Some(n), .. }) = &c.kind {
                id = join(path, &n.text);
            }
            self.assumption_target(&c.notes, !matches!(&c.kind, ClauseKind::Claim(c) if c.kind == ClaimKind::Requires));
            self.notes(&id, None, &c.notes);
        }
    }

    fn notes(&mut self, target: &str, sym: Option<Id>, notes: &[Note]) {
        if notes.is_empty() {
            return;
        }
        let of = |c: &Claim| (c.declaration == target).then(|| c.text.clone());
        let target_text = self.m.claims.iter().find_map(of).or_else(|| {
            self.m
                .methods
                .iter()
                .find_map(|m| clause_texts(&m.contract).find(|(id, _)| *id == target).map(|(_, t)| t.to_string()))
        });
        for n in notes {
            let kind = match &n.kind {
                NoteKind::Assumption(s) => AnnotationKind::Assumption(s.value.clone()),
                NoteKind::Evidence { exhaustive, check } => {
                    self.check_evidence(*exhaustive, check);
                    AnnotationKind::Evidence { exhaustive: *exhaustive, check: evidence(check) }
                }
                NoteKind::RequiresEvidence(any_of) => {
                    any_of.iter().for_each(|c| self.check_requirement(c));
                    let providers = sym.map(|s| self.providers(s)).unwrap_or_default();
                    AnnotationKind::RequiresEvidence { any_of: any_of.iter().map(evidence).collect(), providers }
                }
            };
            self.m.annotations.push(Annotation {
                target: target.to_string(),
                target_text: target_text.clone().unwrap_or_default(),
                kind,
                file: n.span.file,
                span: n.span,
            });
        }
    }

    /// Declarations that realize an abstract one.
    fn providers(&self, slot: Id) -> Vec<String> {
        let syms = self.d.syms;
        if !syms.is_abstract(slot) {
            return vec![];
        }
        let name = syms.syms[slot].name;
        let owner = syms.container(slot);
        let mut found: BTreeMap<Id, String> = BTreeMap::new();
        if self.kind(slot) == Kind::Entity {
            found.extend(self.d.concrete(slot).into_iter().map(|c| (c, syms.syms[c].path.clone())));
        } else {
            let entity = self.kind(owner) == Kind::Entity;
            let heirs = match entity {
                true => self.d.concrete(owner),
                false => {
                    self.active(Kind::Model).into_iter().filter(|m| self.d.realizes(*m).contains(&owner)).collect()
                }
            };
            for heir in heirs {
                if let Some(by) = self.lookup(heir, name).filter(|b| *b != slot) {
                    found.insert(by, syms.syms[by].path.clone());
                }
            }
        }
        found.into_values().collect()
    }

    fn check_evidence(&mut self, exhaustive: bool, c: &ast::Check) {
        let literal = |v: &ast::Value| !matches!(v.kind, ValueKind::Any | ValueKind::Rest);
        if let Some(v) = c.args.iter().find(|v| !literal(v)) {
            self.error(
                codes::EVIDENCE_FORM,
                v.span,
                "supplied evidence needs literal arguments; wildcards belong in `requires evidence`".into(),
            );
            return;
        }
        if exhaustive && c.kind == CheckKind::Citation {
            self.error(
                codes::EVIDENCE_FORM,
                c.span,
                "`exhaustive` applies to shell checks; a citation shows presence only".into(),
            );
        }
        self.check_form(c);
    }

    fn check_requirement(&mut self, c: &ast::Check) {
        if let Some(v) = c.args.iter().rev().skip(1).find(|v| v.kind == ValueKind::Rest) {
            self.error(
                codes::EVIDENCE_FORM,
                v.span,
                "`...` stands for the remaining arguments, so it comes last".into(),
            );
        } else if c.args.iter().all(|v| !matches!(v.kind, ValueKind::Any | ValueKind::Rest)) {
            self.check_form(c);
        }
    }

    fn check_form(&mut self, c: &ast::Check) {
        let text = |v: &ast::Value| matches!(&v.kind, ValueKind::String(_));
        let nonempty = |v: &ast::Value| matches!(&v.kind, ValueKind::String(s) if !s.is_empty());
        let problem = match (c.kind, c.args.as_slice()) {
            (CheckKind::Shell, [program, rest @ ..]) if nonempty(program) && rest.iter().all(text) => return,
            (CheckKind::Shell, _) => "a shell check needs a nonempty program and string arguments",
            (CheckKind::Citation, [file, line, rest @ ..])
                if nonempty(file)
                    && matches!(line.kind, ValueKind::Number(_))
                    && !rest.is_empty()
                    && rest.iter().all(nonempty) =>
            {
                return
            }
            (CheckKind::Citation, _) => "a citation needs a file, one line number and at least one nonempty text",
        };
        self.error(codes::EVIDENCE_FORM, c.span, problem.into());
    }
}

fn evidence(c: &ast::Check) -> EvidenceCheck {
    EvidenceCheck { kind: c.kind, args: c.args.iter().map(|v| v.kind.clone()).collect() }
}

/// Id and text of every clause of a contract.
pub(crate) fn clause_texts(c: &Contract) -> impl Iterator<Item = (&str, &str)> {
    fn of<T>(list: &[Clause<T>]) -> impl Iterator<Item = (&str, &str)> {
        list.iter().map(|c| (c.id.as_str(), c.text.as_str()))
    }
    of(&c.accepts)
        .chain(of(&c.rejects))
        .chain(of(&c.ensures))
        .chain(of(&c.requires))
        .chain(of(&c.returns))
        .chain(of(&c.frames))
        .chain(of(&c.calls))
        .chain(of(&c.emissions))
        .chain(of(&c.bounds))
        .chain(of(&c.restrictions))
}

/// One node on each cycle of a graph, with the label of the edge that closes it.
pub(crate) fn cycles<L: Copy>(edges: &[Vec<(usize, L)>]) -> Vec<(usize, L)> {
    fn visit<L: Copy>(at: usize, edges: &[Vec<(usize, L)>], marks: &mut [u8], found: &mut Vec<(usize, L)>) {
        marks[at] = 1;
        for (next, label) in &edges[at] {
            match marks[*next] {
                0 => visit(*next, edges, marks, found),
                1 => found.push((*next, *label)),
                _ => {}
            }
        }
        marks[at] = 2;
    }
    let (mut marks, mut found) = (vec![0; edges.len()], vec![]);
    for i in 0..edges.len() {
        if marks[i] == 0 {
            visit(i, edges, &mut marks, &mut found);
        }
    }
    found
}

/// Whether the pattern stands for the members of something, rather than for one declaration.
fn is_collection(p: &Pattern) -> bool {
    use PatternKind::*;
    matches!(p.kind, Any | Owner(_) | Members(_) | Receiver(_) | ReceiverMembers(_))
}

fn merge<T: Ord + Copy>(all: &mut Vec<T>, more: &[T]) {
    all.extend(more);
    all.sort();
    all.dedup();
}
