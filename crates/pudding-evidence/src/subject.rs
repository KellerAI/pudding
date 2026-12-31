//! What an annotation is about: a stable identity and the normalized content of its target.
//!
//! An id such as `Queue.submit#requires[2]` is for people. It counts clauses, so it moves when one
//! is inserted. A [`Subject`] identifies the same clause by its resolved owner, its kind and its
//! canonical text (Q11, D23). Named declarations are identified by name, so that a changed text
//! shows as a stale receipt instead of none.

use crate::SupportMap;
use pudding_sema::core::*;
use pudding_sema::Source;
use pudding_syntax::ast;
use pudding_syntax::visit::{walk_clause, walk_decl, walk_policy, Visitor};
use pudding_util::{Json, Span};
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq)]
pub struct Subject {
    /// For display. Not stable for anonymous clauses.
    pub id: String,
    /// Path of the declaration that contains an anonymous clause, otherwise the id.
    pub owner: String,
    /// `requires`, `closed`, `closed.row`, `method`, ….
    pub kind: String,
    pub anonymous: bool,
    /// Normalized claim, or the interface for the header of a declaration.
    pub text: String,
    /// What the text depends on in this design: definitions, expansions, members.
    pub resolved: String,
    /// Rows of an inventory with their expansion.
    pub rows: Vec<Json>,
}

/// Identity across edits. Never holds an ordinal.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ClaimKey {
    pub owner: String,
    /// Empty for named declarations.
    pub kind: String,
    /// Normalized claim of an anonymous clause; empty for named declarations.
    pub text: String,
}

impl Subject {
    pub fn key(&self) -> ClaimKey {
        ClaimKey::new(&self.owner, &self.kind, self.anonymous, &self.text)
    }
}

impl ClaimKey {
    pub(crate) fn new(owner: &str, kind: &str, anonymous: bool, text: &str) -> ClaimKey {
        let of = |s: &str| if anonymous { s.to_string() } else { String::new() };
        ClaimKey { owner: owner.to_string(), kind: of(kind), text: of(text) }
    }
}

/// The subject of an annotation or claim id. `note` is the position of the annotation, needed
/// only for declarations that leave no trace in Core, such as imports.
pub fn describe(model: &Model, sources: &[Source], id: &str, note: Option<Span>) -> Subject {
    let id = bare(id);
    let anonymous = id.contains('[');
    let (owner, kind) = match id.split_once('#') {
        Some((owner, clause)) if anonymous => (owner.to_string(), without_ordinals(clause)),
        _ => (id.to_string(), String::new()),
    };
    let mut s =
        Subject { id: id.into(), owner, kind, anonymous, text: String::new(), resolved: String::new(), rows: vec![] };
    let found = claim(model, id, &mut s)
        || clause(model, id, &mut s)
        || inventory(model, id, &mut s)
        || policy(model, id, &mut s)
        || declaration(model, id, &mut s);
    if !found {
        // Never fall back to the ordinal alone: an unknown text must not match another clause.
        let header = note.and_then(|n| header_of(sources, n));
        s.text = header.unwrap_or_else(|| format!("unidentified {id}"));
    }
    // A receipt from other rules speaks for another meaning of the source.
    s.resolved += &format!("\nrules: {}", pudding_sema::SEMANTICS);
    s
}

/// Id without the `@Heir` of a copy.
pub fn bare(id: &str) -> &str {
    id.split_once('@').map_or(id, |(d, _)| d)
}

fn without_ordinals(clause: &str) -> String {
    let mut out = String::new();
    let mut inside = false;
    for c in clause.chars() {
        match c {
            '[' => inside = true,
            ']' => inside = false,
            c if !inside => out.push(c),
            _ => {}
        }
    }
    out
}

fn joined(parts: BTreeSet<String>) -> String {
    parts.into_iter().collect::<Vec<_>>().join("\n")
}

fn paths(model: &Model, types: &[TypeId]) -> String {
    types.iter().map(|t| model.ty(*t).path.as_str()).collect::<Vec<_>>().join(", ")
}

fn claim(model: &Model, id: &str, s: &mut Subject) -> bool {
    let (mut texts, mut context) = (BTreeSet::new(), BTreeSet::new());
    let mut reach = Reach::new(model);
    for c in model.claims_named(id) {
        texts.insert(c.text.clone());
        let covers = &c.covers;
        let unknown = if covers.unknown { " and unknown descendants" } else { "" };
        context.insert(format!(
            "{:?} in {}: {}{unknown}",
            c.timing,
            model.owner(c.owner).path,
            paths(model, &covers.concrete)
        ));
        if let ClaimScope::State(r) = c.scope {
            reach.relation(r);
        }
        reach.expr(&c.formula);
    }
    if texts.is_empty() {
        return false;
    }
    if s.kind.is_empty() {
        s.kind = "claim".into();
    }
    s.text = joined(texts);
    context.extend(reach.definitions());
    s.resolved = joined(context);
    true
}

fn clause(model: &Model, id: &str, s: &mut Subject) -> bool {
    let (mut texts, mut context) = (BTreeSet::new(), BTreeSet::new());
    let mut reach = Reach::new(model);
    for m in &model.methods {
        for c in clauses(&m.contract).into_iter().filter(|c| c.id == id) {
            texts.insert(c.text.to_string());
            context.insert(method_text(model, m));
            c.parts.iter().for_each(|p| reach.part(p));
        }
    }
    if texts.is_empty() {
        return false;
    }
    if s.kind.is_empty() {
        s.kind = "claim".into();
    }
    s.text = joined(texts);
    context.extend(reach.definitions());
    s.resolved = joined(context);
    true
}

fn matches_text(model: &Model, m: &Matches) -> String {
    let mut out: BTreeSet<String> = BTreeSet::new();
    out.extend(m.methods.iter().map(|x| format!("action {}", model.method(*x).path)));
    out.extend(m.open_owners.iter().map(|x| format!("unknown actions of {}", model.owner(*x).path)));
    out.extend(m.relations.iter().map(|x| format!("relation {}", model.relation(*x).path)));
    out.extend(m.effects.iter().map(|x| format!("effect {}", model.effect(*x).path)));
    out.extend(m.types.iter().map(|x| format!("type {}", model.ty(*x).path)));
    if m.external {
        out.insert("external actors".into());
    }
    out.into_iter().collect::<Vec<_>>().join(", ")
}

fn inventory(model: &Model, id: &str, s: &mut Subject) -> bool {
    if let Some(seal) = model.seals.iter().find(|x| x.id == id) {
        s.kind = "seal".into();
        s.text = seal.text.clone();
        let names: BTreeSet<String> = match &seal.kind {
            SealKind::Methods { slots, .. } => slots.iter().map(|x| model.slot(*x).path.clone()).collect(),
            // There is no list. What it says is all in the header.
            SealKind::Final { .. } | SealKind::Bound { .. } => BTreeSet::new(),
            SealKind::Descendants { concrete, .. } => concrete.iter().map(|x| model.ty(*x).path.clone()).collect(),
        };
        s.rows = names.iter().map(|n| Json::from(n.as_str())).collect();
        s.resolved = joined(names);
        return true;
    }
    let (block, row) = match id.split_once(".row[") {
        Some((block, n)) => (block, n.trim_end_matches(']').parse::<usize>().ok()),
        None => (id, None),
    };
    let Some(i) = model.inventories.iter().find(|x| x.id == block) else { return false };
    let text = |r: &InventoryRow| format!("{} {} {}", r.actor.text, i.verb.keyword(), r.target.text);
    let expansion = |r: &InventoryRow| {
        format!(
            "{}: [{}] -> [{}]",
            text(r),
            matches_text(model, &r.actor.matches),
            matches_text(model, &r.target.matches)
        )
    };
    let json = |r: &InventoryRow| {
        let methods = r.actor.matches.methods.iter().map(|m| model.method(*m).path.as_str());
        Json::obj([
            ("actor", r.actor.text.as_str().into()),
            ("verb", i.verb.keyword().into()),
            ("target", r.target.text.as_str().into()),
            ("actions", Json::arr(methods)),
            ("resolved", expansion(r).into()),
        ])
    };
    match row {
        Some(n) => {
            let Some(r) = n.checked_sub(1).and_then(|n| i.rows.get(n)) else { return false };
            s.text = format!("closed * {} {}: row {}", i.verb.keyword(), i.target.text, text(r));
            s.resolved = expansion(r);
            s.rows = vec![json(r)];
        }
        None => {
            s.text = i.text.clone();
            let mut all: BTreeSet<String> = i.rows.iter().map(expansion).collect();
            all.insert(format!("target {}", matches_text(model, &i.target.matches)));
            s.resolved = joined(all);
            s.rows = i.rows.iter().map(json).collect();
        }
    }
    true
}

fn policy(model: &Model, id: &str, s: &mut Subject) -> bool {
    let mut texts = BTreeSet::new();
    let mut context = BTreeSet::new();
    for p in model.policies.iter().chain(model.methods.iter().flat_map(|m| &m.contract.policies)).filter(|p| p.id == id)
    {
        texts.insert(p.text.clone());
        context.insert(format!("issued by {}", model.owner(p.issuer).path));
        if let pudding_sema::core::Subject::Selector(x) = &p.subject {
            context.insert(format!("actors {}", matches_text(model, &x.pattern.matches)));
        }
        context.insert(format!("targets {}", matches_text(model, &p.target.pattern.matches)));
        if let Some(c) = &p.condition {
            context.insert(format!("while {}", model.expr_text(c)));
        }
        // What the grant means, not only what it says: a mark on another declaration can change it.
        if let Some(c) = &p.contribution {
            context.insert(format!("opens {}", c.opens.join(", ")));
            context.insert(format!("scope {:?}, gate {}", p.scope, gate_text(model, p.gate)));
            context.insert(format!("not opened {}", p.unreachable.join(", ")));
            context.insert(format!("dormant {}", p.dormant));
        }
        if let Some(r) = &p.review {
            context.insert(format!("covers {}", r.covers.join(", ")));
        }
    }
    if texts.is_empty() {
        return false;
    }
    s.text = joined(texts);
    s.resolved = joined(context);
    true
}

fn items_text(model: &Model, items: &[Item]) -> String {
    items.iter().map(|i| model.item_path(*i)).collect::<Vec<_>>().join(", ")
}

fn gate_text(model: &Model, gate: Option<Gate>) -> String {
    match gate {
        None => "none".into(),
        Some(Gate::Declared(slot, by)) => format!("at {} of {}", model.slot(slot).path, model.owner(by).path),
        Some(Gate::At(i)) => format!("at {}", model.item_path(i)),
        Some(Gate::Path(i)) => format!("path to {}", items_text(model, i.as_slice())),
    }
}

fn gate(a: Access) -> &'static str {
    match a {
        Access::Open => "",
        Access::Guarded => "guarded ",
        Access::Private => "private ",
    }
}

fn marked(path: &str, mutable: bool) -> String {
    match path.rsplit_once('.') {
        _ if !mutable => path.into(),
        Some((owner, name)) => format!("{owner}.~{name}"),
        None => format!("~{path}"),
    }
}

fn named(model: &Model, v: VarId) -> String {
    let v = model.var(v);
    format!("{}: {}", v.name, model.ty_text(&v.ty))
}

fn method_text(model: &Model, m: &Method) -> String {
    let mut params: Vec<String> = m.params.iter().map(|p| named(model, *p)).collect();
    let place = match m.receiver {
        Receiver::Instance(_) => {
            params.insert(0, "self".into());
            ""
        }
        Receiver::Static => "static ",
        Receiver::Model => "",
    };
    let result = m.result.map(|r| format!(" returns {}", model.ty_text(&model.var(r).ty))).unwrap_or_default();
    let kind = if m.is_abstract { "abstract " } else { "" };
    format!("{}{place}{kind}action {}({}){result}", gate(m.access), m.path, params.join(", "))
}

fn relation_text(model: &Model, r: &Relation) -> String {
    let kind = match r.kind {
        RelationKind::Attribute => "attribute",
        RelationKind::State => "state",
        RelationKind::View => "given",
    };
    let names = match &r.definition {
        Definition::Derived(cases) => cases.first().map(|c| c.params.clone()).unwrap_or_default(),
        _ => vec![],
    };
    let param = |(i, ty): (usize, &Ty)| match names.get(i) {
        Some(v) => named(model, *v),
        None => model.ty_text(ty),
    };
    let params: Vec<String> = r.params.iter().enumerate().map(param).collect();
    format!("{kind} {}({})", marked(&r.path, r.mutable), params.join(", "))
}

fn definition_text(model: &Model, r: &Relation) -> String {
    match &r.definition {
        Definition::Primitive(why) => {
            why.as_ref().map_or("primitive".into(), |w| format!("opaque {}", Json::from(w.as_str())))
        }
        Definition::Abstract => "abstract".into(),
        Definition::Derived(cases) => {
            let case = |c: &Case| match c.covers.concrete.is_empty() {
                true => model.expr_text(&c.body),
                false => format!("{} for {}", model.expr_text(&c.body), paths(model, &c.covers.concrete)),
            };
            cases.iter().map(case).collect::<Vec<_>>().join("; ")
        }
    }
}

fn given_text(model: &Model, g: &Given) -> String {
    let case = |c: &Selection| {
        let e = model.var(c.element);
        format!("some unique {}({}) where {}", model.ty_text(&e.ty), e.name, model.expr_text(&c.filter))
    };
    format!("given {}: {}", marked(&g.path, g.mutable), g.cases.iter().map(case).collect::<Vec<_>>().join("; "))
}

fn declaration(model: &Model, id: &str, s: &mut Subject) -> bool {
    let mut reach = Reach::new(model);
    let mut context = BTreeSet::new();
    if let Some(r) = model.relations.iter().find(|r| r.path == id) {
        s.kind = "relation".into();
        s.text = format!("{} := {}", relation_text(model, r), definition_text(model, r));
        reach.relation(r.id);
    } else if let Some(g) = model.givens.iter().find(|g| g.path == id) {
        s.kind = "given".into();
        s.text = given_text(model, g);
        reach.given(g.id);
    } else if let Some(m) =
        model.methods.iter().find(|m| m.path == id).or(model.methods.iter().find(|m| m.declaration == id))
    {
        // The interface only: a header check says nothing about the clauses in the body.
        s.kind = "action".into();
        s.text = method_text(model, m);
        context.extend(m.lineage.iter().map(|o| format!("declared in {}", model.owner(*o).path)));
    } else if let Some(e) = model.effects.iter().find(|e| e.path == id) {
        s.kind = "effect".into();
        let params: Vec<String> = e.params.iter().map(|p| named(model, *p)).collect();
        s.text = format!("{}effect {}({})", gate(e.access), e.path, params.join(", "));
    } else if let Some(t) = model.types.iter().find(|t| t.path == id) {
        match &t.kind {
            TypeKind::Enum(variants) => {
                s.kind = "enum".into();
                s.text = format!("{}enum {}: {}", gate(t.access), t.path, variants.join(", "));
            }
            TypeKind::Entity(e) => {
                s.kind = "entity".into();
                let parent = e.parent.map(|p| format!("({})", model.ty(p).path)).unwrap_or_default();
                let is_final = model.seals.iter().any(|s| s.kind == SealKind::Final { family: t.id });
                let kind = if is_final { "final " } else { ["", "abstract "][usize::from(e.is_abstract)] };
                s.text = format!("{}{kind}entity {}{parent}", gate(t.access), t.path);
                context.extend(members(model, e.scope));
                context.extend(model.methods.iter().filter(|m| m.ty == Some(t.id)).map(|m| method_text(model, m)));
                let bound = e.realizations.iter();
                context
                    .extend(bound.map(|(a, b)| format!("{} is {}", model.relation(*a).path, model.relation(*b).path)));
            }
        }
    } else if let Some(o) = model.owners.iter().find(|o| o.path == id && !id.is_empty()) {
        s.kind = "model".into();
        s.text = format!("{}model {}", gate(o.access), o.path);
        context.extend(members(model, o.id));
        context.extend(model.methods.iter().filter(|m| m.owner == o.id).map(|m| method_text(model, m)));
    } else {
        return false;
    }
    context.extend(reach.definitions());
    s.resolved = joined(context);
    true
}

fn members(model: &Model, owner: OwnerId) -> Vec<String> {
    let relations = model.relations.iter().filter(|r| r.owner == owner).map(|r| relation_text(model, r));
    let givens = model.givens.iter().filter(|g| g.owner == owner).map(|g| given_text(model, g));
    let effects = model.effects.iter().filter(|e| e.owner == owner).map(|e| format!("effect {}", e.path));
    relations.chain(givens).chain(effects).collect()
}

/// Source text of the declaration or clause that carries the note at `span`, spaces normalized.
fn header_of(sources: &[Source], span: Span) -> Option<String> {
    struct Find {
        note: Span,
        header: Option<Span>,
    }
    impl Find {
        fn look(&mut self, notes: &[ast::Note], header: Span) {
            if notes.iter().any(|n| n.span == self.note) {
                self.header = Some(header);
            }
        }
    }
    impl Visitor for Find {
        fn decl(&mut self, d: &ast::Decl) {
            self.look(&d.notes, d.header);
            walk_decl(self, d);
        }
        fn clause(&mut self, c: &ast::Clause) {
            self.look(&c.notes, c.header);
            walk_clause(self, c);
        }
        fn policy(&mut self, p: &ast::Policy) {
            walk_policy(self, p);
        }
    }
    let source = sources.get(span.file.0 as usize)?;
    let file = pudding_syntax::parse(&source.text, span.file).ast?;
    let mut find = Find { note: span, header: None };
    file.decls.iter().for_each(|d| find.decl(d));
    let header = find.header?;
    let text = source.text.get(header.start as usize..header.end as usize)?;
    Some(text.split_whitespace().collect::<Vec<_>>().join(" "))
}

// ---- Contract clauses ----

pub(crate) struct ClauseInfo<'a> {
    pub id: &'a str,
    pub text: &'a str,
    parts: Vec<Part<'a>>,
}
enum Part<'a> {
    Expr(&'a Expr),
    Relation(RelId),
}

pub(crate) fn clauses(c: &Contract) -> Vec<ClauseInfo<'_>> {
    fn add<'a, T>(out: &mut Vec<ClauseInfo<'a>>, list: &'a [Clause<T>], parts: impl Fn(&'a T, &mut Vec<Part<'a>>)) {
        for c in list {
            let mut found = vec![];
            parts(&c.body, &mut found);
            out.push(ClauseInfo { id: &c.id, text: &c.text, parts: found });
        }
    }
    fn args<'a>(list: &'a [Arg], out: &mut Vec<Part<'a>>) {
        out.extend(list.iter().filter_map(|a| match a {
            Arg::Is(e) => Some(Part::Expr(e)),
            Arg::Any => None,
        }));
    }
    let mut out = vec![];
    for list in [&c.accepts, &c.rejects, &c.ensures, &c.requires] {
        add(&mut out, list, |e, p| p.push(Part::Expr(e)));
    }
    add(&mut out, &c.returns, |r, p| p.extend(std::iter::once(&r.filter).chain(&r.condition).map(Part::Expr)));
    add(&mut out, &c.frames, |list, p| {
        for l in list {
            if let Location::Relation { relation, args: a } = l {
                p.push(Part::Relation(*relation));
                args(a, p);
            }
        }
    });
    add(&mut out, &c.calls, |r, p| {
        for call in std::iter::once(&r.primary).chain(&r.backup) {
            p.extend(call.receiver.iter().chain(&call.args).chain(&call.condition).map(Part::Expr));
        }
    });
    add(&mut out, &c.emissions, |e, p| p.extend(e.args.iter().chain(&e.condition).map(Part::Expr)));
    add(&mut out, &c.bounds, |b, p| {
        let (a, b): (&[Pattern], &[Pattern]) = match b {
            Bound::Only { allowed, among, .. } => (allowed, among),
            Bound::Never { patterns, .. } => (patterns, &[]),
        };
        for pattern in a.iter().chain(b) {
            if let PatternKind::Relation { relation, .. } = &pattern.kind {
                p.push(Part::Relation(*relation));
            }
            pattern.for_each_expr(&mut |e| p.push(Part::Expr(e)));
        }
    });
    add(&mut out, &c.restrictions, |r, p| {
        if let PatternKind::Relation { relation, .. } = &r.pattern.kind {
            p.push(Part::Relation(*relation));
        }
        r.pattern.for_each_expr(&mut |e| p.push(Part::Expr(e)));
        p.push(Part::Expr(&r.condition));
    });
    out
}

// ---- Definitions a formula rests on ----

struct Reach<'a> {
    model: &'a Model,
    relations: BTreeSet<RelId>,
    givens: BTreeSet<GivenId>,
}

impl<'a> Reach<'a> {
    fn new(model: &'a Model) -> Reach<'a> {
        Reach { model, relations: BTreeSet::new(), givens: BTreeSet::new() }
    }
    fn part(&mut self, p: &Part) {
        match p {
            Part::Expr(e) => self.expr(e),
            Part::Relation(r) => self.relation(*r),
        }
    }
    fn expr(&mut self, e: &Expr) {
        e.walk(&mut |e| match &e.kind {
            ExprKind::Read(r, _) => self.relation(*r),
            ExprKind::Given(g, _) => self.given(*g),
            _ => {}
        });
    }
    fn relation(&mut self, id: RelId) {
        if !self.relations.insert(id) {
            return;
        }
        let model = self.model;
        match &model.relation(id).definition {
            Definition::Primitive(_) => {}
            Definition::Derived(cases) => cases.iter().for_each(|c| self.expr(&c.body)),
            Definition::Abstract => {
                for t in &model.types {
                    if let TypeKind::Entity(e) = &t.kind {
                        e.realizations.iter().filter(|(a, _)| *a == id).for_each(|(_, by)| self.relation(*by));
                    }
                }
            }
        }
    }
    fn given(&mut self, id: GivenId) {
        if self.givens.insert(id) {
            let model = self.model;
            model.given(id).cases.iter().for_each(|c| self.expr(&c.filter));
        }
    }
    fn definitions(&self) -> Vec<String> {
        let relation = |r: &RelId| {
            let r = self.model.relation(*r);
            format!("{} := {}", relation_text(self.model, r), definition_text(self.model, r))
        };
        let given = |g: &GivenId| given_text(self.model, self.model.given(*g));
        self.relations.iter().map(relation).chain(self.givens.iter().map(given)).collect()
    }
}

// ---- Scope ----

/// Ids of annotations, claims and declarations that a selection takes in.
pub(crate) struct Selected {
    /// `None` selects everything.
    ids: Option<BTreeSet<String>>,
    pub unknown: Vec<String>,
}

impl Selected {
    pub fn has(&self, id: &str) -> bool {
        let Some(ids) = &self.ids else { return true };
        let block = id.split_once(".row[").map_or(id, |(b, _)| b);
        ids.contains(bare(block))
    }
    pub fn add(&mut self, id: &str) {
        if let Some(ids) = &mut self.ids {
            ids.insert(bare(id).to_string());
        }
    }
    pub fn is_everything(&self) -> bool {
        self.ids.is_none()
    }
}

pub(crate) fn known_ids(model: &Model) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    out.extend(model.owners.iter().filter(|o| o.active).map(|o| o.path.clone()));
    out.extend(model.types.iter().map(|t| t.path.clone()));
    out.extend(model.relations.iter().map(|r| r.path.clone()));
    out.extend(model.givens.iter().map(|g| g.path.clone()));
    out.extend(model.effects.iter().map(|e| e.path.clone()));
    out.extend(model.claims.iter().map(|c| c.declaration.clone()));
    out.extend(model.inventories.iter().map(|i| i.id.clone()));
    out.extend(model.seals.iter().map(|x| x.id.clone()));
    out.extend(model.policies.iter().map(|p| p.id.clone()));
    for m in &model.methods {
        out.extend([m.path.clone(), m.declaration.clone()]);
        out.extend(clauses(&m.contract).iter().map(|c| c.id.to_string()));
        out.extend(m.contract.policies.iter().map(|p| p.id.clone()));
    }
    out.extend(model.annotations.iter().map(|a| a.target.clone()));
    out.remove("");
    out
}

/// Everything the wanted ids need: what is declared beneath them, the supports of claims, the
/// definitions they read and the headers of the declarations around them.
pub(crate) fn select(model: &Model, wanted: &[String], supports: &SupportMap) -> Selected {
    if wanted.is_empty() {
        return Selected { ids: None, unknown: vec![] };
    }
    let known = known_ids(model);
    let mut unknown = vec![];
    let mut work: Vec<String> = vec![];
    for id in wanted {
        let id = bare(id);
        if !known.contains(id) {
            unknown.push(id.to_string());
            continue;
        }
        let beneath =
            |k: &&String| k.strip_prefix(id).is_some_and(|rest| rest.is_empty() || rest.starts_with(['.', '#']));
        work.extend(known.iter().filter(beneath).cloned());
        // Inherited clauses and claims carry the id of their author.
        for m in &model.methods {
            if m.path == id || model.owner(m.owner).path == id {
                work.extend([m.declaration.clone()]);
                work.extend(clauses(&m.contract).iter().map(|c| c.id.to_string()));
            }
        }
        let ty = model.types.iter().find(|t| t.path == id).map(|t| t.id);
        let inherited = model.claims.iter().filter(|c| ty.is_some_and(|t| c.covers.concrete.contains(&t)));
        work.extend(inherited.map(|c| c.declaration.clone()));
    }
    let mut ids = BTreeSet::new();
    while let Some(id) = work.pop() {
        for (claim, used) in supports {
            if *claim == id || bare(claim) == id {
                work.extend(used.verified.iter().flatten().cloned());
            }
        }
        let id = bare(&id).to_string();
        if !ids.insert(id.clone()) {
            continue;
        }
        let mut reach = Reach::new(model);
        for c in model.claims_named(&id) {
            reach.expr(&c.formula);
            match c.scope {
                ClaimScope::State(r) => reach.relation(r),
                ClaimScope::Given(g) => reach.given(g),
                ClaimScope::Effect(e) => work.push(model.effect(e).path.clone()),
                _ => {}
            }
        }
        for m in &model.methods {
            for c in clauses(&m.contract).iter().filter(|c| c.id == id) {
                c.parts.iter().for_each(|p| reach.part(p));
                work.push(m.declaration.clone());
            }
        }
        if let Some(r) = model.relations.iter().find(|r| r.path == id) {
            reach.relation(r.id);
        }
        if let Some(g) = model.givens.iter().find(|g| g.path == id) {
            reach.given(g.id);
        }
        work.extend(reach.relations.iter().map(|r| model.relation(*r).path.clone()));
        for g in &reach.givens {
            let path = &model.given(*g).path;
            work.extend([path.clone(), format!("{path}#given")]);
        }
        // Headers of the declarations around it.
        let path = id.split_once('#').map_or(id.as_str(), |(o, _)| o);
        if path != id && known.contains(path) {
            work.push(path.to_string());
        }
        let outer = path.rsplit_once('.').map(|(o, _)| o.to_string());
        work.extend(outer.filter(|o| known.contains(o)));
    }
    Selected { ids: Some(ids), unknown }
}
