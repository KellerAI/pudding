//! Core as JSON. Declarations are named by canonical path and variables by name. There are no
//! source positions, so layout, comments and import aliases do not change the result.

use crate::core::*;
use pudding_syntax::ast::{CheckKind, ValueKind};
use pudding_util::Json;

fn s(text: impl Into<String>) -> Json {
    Json::Str(text.into())
}

fn list<T>(items: &[T], f: impl Fn(&T) -> Json) -> Json {
    Json::Array(items.iter().map(f).collect())
}

fn opt<T>(item: Option<T>, f: impl Fn(T) -> Json) -> Json {
    item.map_or(Json::Null, f)
}

impl Access {
    pub fn word(self) -> &'static str {
        match self {
            Access::Open => "open",
            Access::Guarded => "guarded",
            Access::Private => "private",
        }
    }
}

impl Timing {
    pub fn word(self) -> &'static str {
        match self {
            Timing::Stable => "stable",
            Timing::World => "world",
            Timing::Start => "start",
            Timing::Arrival => "arrival",
            Timing::StartOrArrival => "start_or_arrival",
            Timing::Step => "step",
            Timing::Behavior => "behavior",
            Timing::Attempt => "attempt",
        }
    }
}

impl RoleOrigin {
    pub fn word(self) -> &'static str {
        match self {
            RoleOrigin::Uses => "uses",
            RoleOrigin::Default => "default",
        }
    }
}

impl Model {
    /// The whole model. Equal designs give equal text, whatever aliases their imports use.
    pub fn to_json(&self) -> Json {
        Json::obj([
            ("root", s(&self.root_name)),
            ("files", list(&self.files, |f| s(f))),
            ("owners", list(&self.owners, |o| self.owner_json(o))),
            ("types", list(&self.types, |t| self.type_json(t))),
            ("relations", list(&self.relations, |r| self.relation_json(r))),
            ("givens", list(&self.givens, |g| self.given_json(g))),
            ("effects", list(&self.effects, |e| self.effect_json(e))),
            ("slots", list(&self.slots, |x| self.slot_json(x))),
            ("actions", list(&self.methods, |m| self.method_json(m))),
            ("claims", list(&self.claims, |c| self.claim_json(c))),
            ("policies", list(&self.policies, |p| self.policy_json(p))),
            ("inventories", list(&self.inventories, |i| self.inventory_json(i))),
            ("seals", list(&self.seals, |x| self.seal_json(x))),
            ("checks", list(&self.checks, |c| Json::obj([("claim", s(&c.claim)), ("without", s(&c.without))]))),
            ("annotations", list(&self.annotations, |a| self.annotation_json(a))),
            ("roles", list(&self.roles, |r| self.role_json(r))),
        ])
    }

    fn owner_path(&self, o: OwnerId) -> Json {
        s(&self.owner(o).path)
    }
    fn type_path(&self, t: TypeId) -> Json {
        s(&self.ty(t).path)
    }
    fn method_path(&self, m: MethodId) -> Json {
        s(&self.method(m).path)
    }
    fn relation_path(&self, r: RelId) -> Json {
        s(&self.relation(r).path)
    }
    fn var_json(&self, v: VarId) -> Json {
        Json::obj([("name", s(&self.var(v).name)), ("type", s(self.ty_text(&self.var(v).ty)))])
    }
    fn seal_id(&self, i: usize) -> Json {
        s(&self.seals[i].id)
    }

    fn owner_json(&self, o: &Owner) -> Json {
        Json::obj([
            ("path", s(&o.path)),
            ("parent", opt(o.parent, |p| self.owner_path(p))),
            (
                "kind",
                s(match o.kind {
                    OwnerKind::File => "file",
                    OwnerKind::Model => "model",
                    OwnerKind::Entity(_) => "entity",
                }),
            ),
            ("access", s(o.access.word())),
            ("file", s(&self.files[o.file.0 as usize])),
            ("active", Json::Bool(o.active)),
            ("abstract", Json::Bool(o.is_abstract)),
            ("action_seal", opt(o.method_seal, |i| self.seal_id(i))),
        ])
    }

    fn type_json(&self, t: &TypeDef) -> Json {
        let mut out = Json::obj([
            ("path", s(&t.path)),
            ("scope", self.owner_path(t.parent_scope)),
            ("access", s(t.access.word())),
        ]);
        match &t.kind {
            TypeKind::Enum(variants) => out.set("variants", list(variants, |v| s(v))),
            TypeKind::Entity(e) => {
                out.set("abstract", e.is_abstract);
                out.set("finite", e.is_finite);
                out.set("parent", opt(e.parent, |p| self.type_path(p)));
                out.set("concrete", list(&e.concrete, |c| self.type_path(*c)));
                out.set("unknown_descendants", e.unknown_descendants);
                out.set("descendant_seals", list(&e.descendant_seals, |i| self.seal_id(*i)));
                out.set("selected", opt(e.selected, |t| self.type_path(t)));
                let pair = |(slot, by): &(RelId, RelId)| {
                    Json::obj([("slot", self.relation_path(*slot)), ("by", self.relation_path(*by))])
                };
                out.set("realizations", list(&e.realizations, pair));
            }
        }
        out
    }

    fn covers_json(&self, c: &Covers) -> Json {
        Json::obj([("concrete", list(&c.concrete, |t| self.type_path(*t))), ("unknown", Json::Bool(c.unknown))])
    }

    fn scope_word(scope: RelationScope) -> Json {
        s(match scope {
            RelationScope::Instance => "instance",
            RelationScope::Participant => "participant",
            RelationScope::Static => "static",
            RelationScope::Model => "model",
        })
    }

    fn relation_json(&self, r: &Relation) -> Json {
        let kind = match r.kind {
            RelationKind::Attribute => "attribute",
            RelationKind::State => "state",
            RelationKind::View => "view",
        };
        let definition = match &r.definition {
            Definition::Primitive(text) => Json::obj([("kind", s("primitive")), ("text", opt(text.as_ref(), s))]),
            Definition::Abstract => Json::obj([("kind", s("abstract"))]),
            Definition::Derived(cases) => {
                let case = |c: &Case| {
                    Json::obj([
                        ("covers", self.covers_json(&c.covers)),
                        ("params", list(&c.params, |p| self.var_json(*p))),
                        ("body", self.expr_json(&c.body)),
                    ])
                };
                Json::obj([("kind", s("derived")), ("cases", list(cases, case))])
            }
        };
        Json::obj([
            ("path", s(&r.path)),
            ("kind", s(kind)),
            ("owner", self.owner_path(r.owner)),
            ("scope", Self::scope_word(r.scope)),
            ("params", list(&r.params, |t| s(self.ty_text(t)))),
            ("mutable", Json::Bool(r.mutable)),
            ("two_state", Json::Bool(r.two_state)),
            ("behavioral", Json::Bool(r.behavioral)),
            ("definition", definition),
        ])
    }

    fn given_json(&self, g: &Given) -> Json {
        let case = |c: &Selection| {
            Json::obj([
                ("covers", self.covers_json(&c.covers)),
                ("receiver", opt(c.receiver, |v| self.var_json(v))),
                ("element", self.var_json(c.element)),
                ("filter", self.expr_json(&c.filter)),
            ])
        };
        Json::obj([
            ("path", s(&g.path)),
            ("owner", self.owner_path(g.owner)),
            ("scope", Self::scope_word(g.scope)),
            ("mutable", Json::Bool(g.mutable)),
            ("type", s(self.ty_text(&g.ty))),
            ("cases", list(&g.cases, case)),
        ])
    }

    fn effect_json(&self, e: &Effect) -> Json {
        Json::obj([
            ("path", s(&e.path)),
            ("owner", self.owner_path(e.owner)),
            ("access", s(e.access.word())),
            ("params", list(&e.params, |p| self.var_json(*p))),
        ])
    }

    fn slot_json(&self, x: &Slot) -> Json {
        Json::obj([
            ("path", s(&x.path)),
            ("owner", self.owner_path(x.owner)),
            ("implementations", list(&x.implementations, |m| self.method_path(*m))),
        ])
    }

    fn method_json(&self, m: &Method) -> Json {
        let receiver = match m.receiver {
            Receiver::Instance(v) => self.var_json(v),
            Receiver::Static => s("static"),
            Receiver::Model => s("model"),
        };
        Json::obj([
            ("path", s(&m.path)),
            ("slot", s(&self.slot(m.slot).path)),
            ("owner", self.owner_path(m.owner)),
            ("declared_by", self.owner_path(m.declared_by)),
            ("declaration", s(&m.declaration)),
            ("lineage", list(&m.lineage, |o| self.owner_path(*o))),
            ("receiver", receiver),
            ("params", list(&m.params, |p| self.var_json(*p))),
            ("result", opt(m.result, |v| s(self.ty_text(&self.var(v).ty)))),
            ("access", s(m.access.word())),
            ("abstract", Json::Bool(m.is_abstract)),
            ("contract", self.contract_json(&m.contract)),
            ("parent_contract", opt(m.parent_contract.as_ref(), |c| self.contract_json(c))),
        ])
    }

    fn clause_json<T>(&self, c: &Clause<T>, body: Json) -> Json {
        Json::obj([
            ("id", s(&c.id)),
            ("author", self.owner_path(c.author)),
            ("text", s(&c.text)),
            ("assumption", opt(c.assumption.as_ref(), s)),
            ("body", body),
        ])
    }

    fn contract_json(&self, c: &Contract) -> Json {
        let formula = |x: &Clause<Expr>| self.clause_json(x, self.expr_json(&x.body));
        let returns = |x: &Clause<ReturnCase>| {
            let b = &x.body;
            let body = Json::obj([
                ("all", Json::Bool(b.all)),
                ("element", self.var_json(b.element)),
                ("filter", self.expr_json(&b.filter)),
                ("condition", opt(b.condition.as_ref(), |e| self.expr_json(e))),
            ]);
            self.clause_json(x, body)
        };
        let location = |l: &Location| match l {
            Location::Relation { relation, args } => {
                Json::obj([("relation", self.relation_path(*relation)), ("args", self.args_json(args))])
            }
            Location::NewResult => s("new(result)"),
            Location::New(t) => Json::obj([("new", self.type_path(*t))]),
        };
        let call = |c: &Call| {
            Json::obj([
                ("slot", s(&self.slot(c.slot).path)),
                ("receiver", opt(c.receiver.as_ref(), |e| self.expr_json(e))),
                ("args", list(&c.args, |e| self.expr_json(e))),
                ("while", opt(c.condition.as_ref(), |e| self.expr_json(e))),
                ("candidates", list(&c.candidates, |m| self.method_path(*m))),
            ])
        };
        let calls = |x: &Clause<RequiredCall>| {
            let b = &x.body;
            let body = Json::obj([
                ("binding", opt(b.binding, |v| self.var_json(v))),
                ("fallible", Json::Bool(b.fallible)),
                ("primary", call(&b.primary)),
                ("backup", opt(b.backup.as_ref(), call)),
                ("needs", list(&b.needs, |v| s(&self.var(*v).name))),
            ]);
            self.clause_json(x, body)
        };
        let emission = |x: &Clause<Emission>| {
            let body = Json::obj([
                ("effect", s(&self.effect(x.body.effect).path)),
                ("args", list(&x.body.args, |e| self.expr_json(e))),
                ("while", opt(x.body.condition.as_ref(), |e| self.expr_json(e))),
            ]);
            self.clause_json(x, body)
        };
        let patterns = |list_: &[Pattern]| list(list_, |p| self.pattern_json(p));
        let bound = |x: &Clause<Bound>| {
            let body = match &x.body {
                Bound::Only { verb, allowed, among } => {
                    Json::obj([("verb", s(verb.keyword())), ("only", patterns(allowed)), ("among", patterns(among))])
                }
                Bound::Never { verb, patterns: p } => Json::obj([("verb", s(verb.keyword())), ("never", patterns(p))]),
            };
            self.clause_json(x, body)
        };
        let restriction = |x: &Clause<Restriction>| {
            let body = Json::obj([
                ("verb", s(x.body.verb.keyword())),
                ("pattern", self.pattern_json(&x.body.pattern)),
                ("onlyWhile", self.expr_json(&x.body.condition)),
            ]);
            self.clause_json(x, body)
        };
        Json::obj([
            ("accepts", list(&c.accepts, formula)),
            ("rejects", list(&c.rejects, formula)),
            ("ensures", list(&c.ensures, formula)),
            ("requires", list(&c.requires, formula)),
            ("returns", list(&c.returns, returns)),
            ("frames", list(&c.frames, |x| self.clause_json(x, list(&x.body, location)))),
            ("calls", list(&c.calls, calls)),
            ("emissions", list(&c.emissions, emission)),
            ("bounds", list(&c.bounds, bound)),
            ("restrictions", list(&c.restrictions, restriction)),
            ("policies", list(&c.policies, |p| self.policy_json(p))),
        ])
    }

    fn claim_json(&self, c: &Claim) -> Json {
        let scope = match c.scope {
            ClaimScope::File => s("file"),
            ClaimScope::Model => s("model"),
            ClaimScope::Entity => s("entity"),
            ClaimScope::Static => s("static"),
            ClaimScope::State(r) => Json::obj([("state", self.relation_path(r))]),
            ClaimScope::Effect(e) => Json::obj([("effect", s(&self.effect(e).path))]),
            ClaimScope::Given(g) => Json::obj([("given", s(&self.given(g).path))]),
        };
        Json::obj([
            ("id", s(&c.id)),
            ("declaration", s(&c.declaration)),
            ("kind", s(c.kind.keyword())),
            ("owner", self.owner_path(c.owner)),
            ("scope", scope),
            ("binders", list(&c.binders, |v| self.var_json(*v))),
            ("covers", self.covers_json(&c.covers)),
            ("timing", s(c.timing.word())),
            ("mutable", Json::Bool(c.mutable)),
            ("assumption", opt(c.assumption.as_ref(), s)),
            ("text", s(&c.text)),
            ("formula", self.expr_json(&c.formula)),
        ])
    }

    fn item_json(&self, i: &Item) -> Json {
        s(self.item_path(*i))
    }

    fn policy_json(&self, p: &Policy) -> Json {
        let scope = match p.scope {
            PolicyScope::File => s("file"),
            PolicyScope::Model => s("model"),
            PolicyScope::Entity => s("entity"),
            PolicyScope::State(r) => Json::obj([("state", self.relation_path(r))]),
            PolicyScope::Effect(e) => Json::obj([("effect", s(&self.effect(e).path))]),
            PolicyScope::Method(m) => Json::obj([("action", s(&self.slot(m).path))]),
        };
        let mut out = Json::obj([
            ("id", s(&p.id)),
            ("kind", s(p.kind.keyword())),
            ("issuer", self.owner_path(p.issuer)),
            ("scope", scope),
            ("binders", list(&p.binders, |v| self.var_json(*v))),
            ("condition", opt(p.condition.as_ref(), |e| self.expr_json(e))),
            (
                "subject",
                match &p.subject {
                    Subject::Tree => s("tree"),
                    Subject::Selector(x) => self.selector_json(x),
                },
            ),
            ("verb", s(p.verb.keyword())),
            ("target", self.selector_json(&p.target)),
            (
                "gate",
                opt(p.gate.as_ref(), |g| match g {
                    Gate::At(i) => self.item_json(i),
                    Gate::Declared(s, _) => self.item_json(&Item::Slot(*s)),
                    Gate::Path(named) => Json::obj([("path_to", opt(named.as_ref(), |i| self.item_json(i)))]),
                }),
            ),
            ("unreachable", list(&p.unreachable, |x| s(x))),
            ("dormant", Json::Bool(p.dormant)),
            ("text", s(&p.text)),
        ]);
        if let Some(c) = &p.contribution {
            out.set("opens", list(&c.opens, |x| s(x)));
        }
        if let Some(r) = &p.review {
            out.set("covers", list(&r.covers, |x| s(x)));
            out.set("same_object", list(&r.tied, |x| s(x)));
            out.set("any_object", list(&r.untied, |x| s(x)));
            out.set("uncertain_exceptions", list(&r.unsure, |x| s(x)));
        }
        out
    }

    fn selector_json(&self, x: &Selector) -> Json {
        Json::obj([("pattern", self.pattern_json(&x.pattern)), ("except", list(&x.except, |p| self.pattern_json(p)))])
    }

    fn args_json(&self, args: &[Arg]) -> Json {
        list(args, |a| match a {
            Arg::Any => s("*"),
            Arg::Is(e) => self.expr_json(e),
        })
    }

    fn pattern_json(&self, p: &Pattern) -> Json {
        use PatternKind::*;
        let args = |a: &Option<Vec<Arg>>| opt(a.as_ref(), |a| self.args_json(a));
        let kind = match &p.kind {
            Any => s("any"),
            Environment => s("environment"),
            Receiver(v) => Json::obj([("receiver", self.var_json(*v))]),
            Owner(o) => Json::obj([("owner", self.owner_path(*o))]),
            Members(o) => Json::obj([("members", self.owner_path(*o))]),
            ReceiverMembers(e) => Json::obj([("receiver_members", self.expr_json(e))]),
            Method { slot, within, receiver, args: a } => Json::obj([
                ("action", s(&self.slot(*slot).path)),
                ("within", opt(*within, |t| self.type_path(t))),
                ("receiver", opt(receiver.as_ref(), |e| self.expr_json(e))),
                ("args", args(a)),
            ]),
            Relation { relation, within, args } => Json::obj([
                ("relation", self.relation_path(*relation)),
                ("within", opt(*within, |t| self.type_path(t))),
                ("args", self.args_json(args)),
            ]),
            Effect { effect, args: a } => Json::obj([("effect", s(&self.effect(*effect).path)), ("args", args(a))]),
            Variable(v) => Json::obj([("variable", s(&self.var(*v).name))]),
            Inactive => s("inactive"),
        };
        Json::obj([("text", s(&p.text)), ("kind", kind), ("matches", self.matches_json(&p.matches))])
    }

    fn matches_json(&self, m: &Matches) -> Json {
        Json::obj([
            ("actions", list(&m.methods, |x| self.method_path(*x))),
            ("open_owners", list(&m.open_owners, |x| self.owner_path(*x))),
            ("relations", list(&m.relations, |x| self.relation_path(*x))),
            ("effects", list(&m.effects, |x| s(&self.effect(*x).path))),
            ("types", list(&m.types, |x| self.type_path(*x))),
            ("external", Json::Bool(m.external)),
        ])
    }

    fn inventory_json(&self, i: &Inventory) -> Json {
        let row = |r: &InventoryRow| {
            Json::obj([("actor", self.pattern_json(&r.actor)), ("target", self.pattern_json(&r.target))])
        };
        Json::obj([
            ("id", s(&i.id)),
            ("owner", self.owner_path(i.owner)),
            ("verb", s(i.verb.keyword())),
            ("binders", list(&i.binders, |v| self.var_json(*v))),
            ("target", self.pattern_json(&i.target)),
            ("rows", list(&i.rows, row)),
            ("text", s(&i.text)),
        ])
    }

    fn seal_json(&self, x: &Seal) -> Json {
        let kind = match &x.kind {
            SealKind::Methods { owner, slots } => {
                Json::obj([("actions_of", self.owner_path(*owner)), ("slots", list(slots, |i| s(&self.slot(*i).path)))])
            }
            SealKind::Final { family } => Json::obj([("final", self.type_path(*family))]),
            SealKind::Bound { family, by } => {
                Json::obj([("role", self.type_path(*family)), ("implementation", self.type_path(*by))])
            }
            SealKind::Descendants { family, concrete } => Json::obj([
                ("descendants_of", self.type_path(*family)),
                ("concrete", list(concrete, |t| self.type_path(*t))),
            ]),
        };
        Json::obj([("id", s(&x.id)), ("owner", self.owner_path(x.owner)), ("kind", kind), ("text", s(&x.text))])
    }

    fn annotation_json(&self, a: &Annotation) -> Json {
        let value = |v: &ValueKind| match v {
            ValueKind::String(t) => s(t),
            ValueKind::Any => Json::obj([("wildcard", s("*"))]),
            ValueKind::Rest => Json::obj([("wildcard", s("..."))]),
            other => Json::obj([("literal", s(literal(other)))]),
        };
        let check = |c: &EvidenceCheck| {
            let kind = if c.kind == CheckKind::Shell { "shell" } else { "citation" };
            Json::obj([("kind", s(kind)), ("args", list(&c.args, value))])
        };
        let kind = match &a.kind {
            AnnotationKind::Assumption(t) => Json::obj([("assumption", s(t))]),
            AnnotationKind::Evidence { exhaustive, check: c } => {
                Json::obj([("evidence", check(c)), ("exhaustive", Json::Bool(*exhaustive))])
            }
            AnnotationKind::RequiresEvidence { any_of, providers } => {
                Json::obj([("requires_evidence", list(any_of, check)), ("providers", list(providers, |p| s(p)))])
            }
        };
        Json::obj([
            ("target", s(&a.target)),
            ("target_text", s(&a.target_text)),
            ("file", s(&self.files[a.file.0 as usize])),
            ("kind", kind),
        ])
    }

    fn role_json(&self, r: &RoleChoice) -> Json {
        Json::obj([
            ("scope", self.owner_path(r.scope)),
            ("role", s(&r.role)),
            ("implementation", s(&r.implementation)),
            ("origin", s(r.origin.word())),
        ])
    }

    // ---- Expressions ----

    /// One object per node with its operator in `op`.
    pub fn expr_json(&self, e: &Expr) -> Json {
        use ExprKind::*;
        let f = |e: &Expr| self.expr_json(e);
        let op = |name: &str, rest: Vec<(&str, Json)>| Json::obj(std::iter::once(("op", s(name))).chain(rest));
        let one = |name: &str, e: &Expr| op(name, vec![("arg", f(e))]);
        let many = |name: &str, items: &[Expr]| op(name, vec![("args", list(items, f))]);
        let var = |v: &VarId| self.var_json(*v);
        match &e.kind {
            Bool(b) => Json::Bool(*b),
            Variant(..) => op("variant", vec![("value", s(self.expr_text(e)))]),
            Participant(t) => op("participant", vec![("type", self.type_path(*t))]),
            Var(v) => op("var", vec![("name", s(&self.var(*v).name))]),
            Read(r, args) => op("read", vec![("relation", self.relation_path(*r)), ("args", list(args, f))]),
            Given(g, receiver) => {
                op("given", vec![("given", s(&self.given(*g).path)), ("receiver", opt(receiver.as_ref(), |e| f(e)))])
            }
            First => op("first", vec![]),
            Empty => op("empty", vec![]),
            Exists(t) => op("exists", vec![("type", self.type_path(*t))]),
            Not(e) => one("not", e),
            And(items) => many("and", items),
            Or(items) => many("or", items),
            Implies(g, p) => op("implies", vec![("if", f(g)), ("then", f(p))]),
            Eq(a, b) => op("eq", vec![("left", f(a)), ("right", f(b))]),
            Contains(a, b) => op("contains", vec![("set", f(a)), ("element", f(b))]),
            Collect { element, filter } => op("collect", vec![("var", var(element)), ("where", f(filter))]),
            Quantified(q, v, body) => op(q_word(*q), vec![("var", var(v)), ("body", f(body))]),
            Old(e) => one("old", e),
            New(e) => one("new", e),
            Enters(e) => one("enters", e),
            Leaves(e) => one("leaves", e),
            Generated { effect, args, local } => op(
                "generated",
                vec![
                    ("effect", s(&self.effect(*effect).path)),
                    ("args", list(args, f)),
                    ("local", opt(local.as_ref(), |e| f(e))),
                ],
            ),
            Temporal(t, e) => one(t.keyword(), e),
            ForStep { quantifier, step, pattern, body } => op(
                "step",
                vec![
                    ("quantifier", s(q_word(*quantifier))),
                    ("name", s(&self.var(*step).name)),
                    ("of", self.pattern_json(pattern)),
                    ("body", f(body)),
                ],
            ),
            ForEvent { quantifier, event, effect, payload, body } => op(
                "event",
                vec![
                    ("quantifier", s(q_word(*quantifier))),
                    ("name", s(&self.var(*event).name)),
                    ("effect", s(&self.effect(*effect).path)),
                    ("payload", list(payload, var)),
                    ("body", f(body)),
                ],
            ),
            ForMethod { quantifier, method, domain, body } => op(
                "action",
                vec![
                    ("quantifier", s(q_word(*quantifier))),
                    ("name", s(&self.var(*method).name)),
                    (
                        "in",
                        match domain {
                            MethodDomain::All => Json::Null,
                            MethodDomain::Owner(o) => Json::obj([("owner", self.owner_path(*o))]),
                            MethodDomain::Receiver(e) => Json::obj([("receiver", f(e))]),
                        },
                    ),
                    ("body", f(body)),
                ],
            ),
            At(side, v, e) => op(side.keyword(), vec![("name", s(&self.var(*v).name)), ("arg", f(e))]),
            Invokes(a, b) => op("invokes", vec![("caller", self.pattern_json(a)), ("callee", self.pattern_json(b))]),
        }
    }
}

fn q_word(q: Quantifier) -> &'static str {
    match q {
        Quantifier::All => "all",
        Quantifier::Some => "some",
        Quantifier::Unique => "unique",
    }
}

fn literal(v: &ValueKind) -> String {
    match v {
        ValueKind::Number(n) => n.to_string(),
        _ => format!("{v:?}").to_lowercase(),
    }
}
