//! Dependence on the world and on behavior.
//!
//! Runs once all formulas are resolved. It rejects circular definitions, fills [`Flags`] on every
//! expression, compares `~` with free state dependence, and checks that each place holds only
//! formulas it can evaluate: a `where` sees one world, a guard sees the entry, and nothing that
//! generates behavior may ask about behavior.

use crate::clauses::cycles;
use crate::codes;
use crate::core::*;
use pudding_util::{Diagnostic, Span};

/// What reading a definition brings along, besides its marker.
#[derive(Clone, Copy, Default)]
struct Summary {
    two_state: bool,
    behavioral: bool,
    search: bool,
    /// Uses `first`, which is about committed boundaries only.
    first: bool,
    /// Uses `generated`, which is about a committed step or a successful return.
    delivery: bool,
}

impl Summary {
    fn join(&mut self, o: Summary) {
        self.two_state |= o.two_state;
        self.behavioral |= o.behavioral;
        self.search |= o.search;
        self.first |= o.first;
        self.delivery |= o.delivery;
    }
}

struct Checker<'a> {
    /// The model as resolved. Flags are written to the working copy.
    m: &'a Model,
    relations: Vec<Summary>,
    givens: Vec<Summary>,
    diags: &'a mut Vec<Diagnostic>,
}

/// Where a formula stands, for the rules on what it may observe.
#[derive(Clone, Copy)]
struct Place<'a> {
    /// Used in messages: "the `where` of `Job.Held`".
    what: &'a str,
    pair: bool,
    behavior: bool,
    /// It is evaluated at committed boundaries, so `first` has a meaning.
    first: bool,
    /// Something has ended there, a step or an invocation, so `generated` has a meaning.
    delivery: bool,
}

impl<'a> Place<'a> {
    fn one_world(what: &'a str) -> Self {
        Place { what, pair: false, behavior: false, first: false, delivery: false }
    }
    /// During an invocation: its entry is known, what it will have delivered is not.
    fn method(what: &'a str) -> Self {
        Place { pair: true, ..Place::one_world(what) }
    }
    /// At the successful return of an invocation (D53).
    fn exit(what: &'a str) -> Self {
        Place { delivery: true, ..Place::method(what) }
    }
}

pub(crate) fn check(m: &mut Model, diags: &mut Vec<Diagnostic>) {
    let resolved = m.clone();
    let mut c = Checker {
        m: &resolved,
        relations: vec![Summary::default(); m.relations.len()],
        givens: vec![Summary::default(); m.givens.len()],
        diags,
    };
    c.definitions(m);
    c.claims(m);
    for method in &mut m.methods {
        let receiver = match method.receiver {
            Receiver::Instance(v) => Some(v),
            _ => None,
        };
        c.contract(&mut method.contract, receiver);
        if let Some(parent) = &mut method.parent_contract {
            c.contract(parent, receiver);
        }
    }
    m.policies.iter_mut().for_each(|p| c.policy(p));
    for i in &mut m.inventories {
        c.pattern(&mut i.target, "an inventory");
        for r in &mut i.rows {
            c.pattern(&mut r.actor, "an inventory");
            c.pattern(&mut r.target, "an inventory");
        }
    }
}

impl Checker<'_> {
    fn error(&mut self, code: &'static str, span: Span, message: String) {
        self.diags.push(Diagnostic::error(code, span, message));
    }

    /// The definitions that a read may evaluate, after dispatch on the receiver's type. For unknown
    /// types that is the abstract relation itself.
    fn targets(&self, relation: RelId, args: &[Expr]) -> Vec<RelId> {
        let family = match (&self.m.relation(relation).definition, args.first().map(|a| &a.ty)) {
            (Definition::Abstract, Some(Ty::Named(t))) => self.m.entity(*t),
            _ => None,
        };
        let Some(family) = family else { return vec![relation] };
        let mut found: Vec<_> = family.concrete.iter().map(|c| self.m.realization(relation, *c)).collect();
        let open = |t: &&TypeDef| self.m.entity(t.id).is_some_and(|e| e.unknown_descendants);
        let Some(Ty::Named(t)) = args.first().map(|a| &a.ty) else { return vec![relation] };
        let below = self.m.types.iter().filter(|x| self.m.is_subtype(x.id, *t));
        found.extend(below.filter(open).map(|x| self.m.realization(relation, x.id)));
        if found.is_empty() {
            found.push(relation);
        }
        found.sort();
        found.dedup();
        found
    }

    fn node(&self, given: GivenId) -> usize {
        self.m.relations.len() + given.index()
    }

    fn uses(&self, e: &Expr) -> Vec<(usize, Span)> {
        let mut out = vec![];
        e.walk(&mut |e| match &e.kind {
            ExprKind::Read(r, args) => out.extend(self.targets(*r, args).into_iter().map(|t| (t.index(), e.span))),
            ExprKind::Given(g, _) => out.push((self.node(*g), e.span)),
            _ => {}
        });
        out
    }

    // ---- Definitions ----

    fn definitions(&mut self, m: &mut Model) {
        let mut edges: Vec<Vec<(usize, Span)>> = vec![];
        for r in &self.m.relations {
            edges.push(match &r.definition {
                Definition::Derived(cases) => cases.iter().flat_map(|c| self.uses(&c.body)).collect(),
                _ => vec![],
            });
        }
        for g in &self.m.givens {
            edges.push(g.cases.iter().flat_map(|c| self.uses(&c.filter)).collect());
        }
        for (at, span) in cycles(&edges) {
            let path = match at.checked_sub(self.m.relations.len()) {
                None => &self.m.relations[at].path,
                Some(g) => &self.m.givens[g].path,
            };
            self.error(
                codes::DEFINITION_CYCLE,
                span,
                format!("the definition of `{path}` depends on itself in a cycle"),
            );
        }
        // Dependencies first.
        fn visit(at: usize, edges: &[Vec<(usize, Span)>], seen: &mut [bool], order: &mut Vec<usize>) {
            if !std::mem::replace(&mut seen[at], true) {
                edges[at].iter().for_each(|(next, _)| visit(*next, edges, seen, order));
                order.push(at);
            }
        }
        let (mut seen, mut order) = (vec![false; edges.len()], vec![]);
        (0..edges.len()).for_each(|i| visit(i, &edges, &mut seen, &mut order));
        for at in order {
            match at.checked_sub(self.m.relations.len()) {
                None => self.relation(&mut m.relations[at]),
                Some(g) => self.given(&mut m.givens[g]),
            }
        }
        // An abstract relation is whatever realizes it.
        for t in &self.m.types {
            for (slot, by) in self.m.entity(t.id).iter().flat_map(|e| &e.realizations) {
                let sum = self.relations[by.index()];
                m.relations[slot.index()].two_state |= sum.two_state;
                m.relations[slot.index()].behavioral |= sum.behavioral;
            }
        }
    }

    fn relation(&mut self, r: &mut Relation) {
        let Definition::Derived(cases) = &mut r.definition else { return };
        let (mut state, mut sum) = (false, Summary::default());
        for c in cases {
            state |= self.infer(&mut c.body).state;
            if r.kind == RelationKind::View {
                state |= c.params.last().is_some_and(|v| self.m.is_ordinary(&self.m.var(*v).ty));
            }
            sum.join(self.summary(&c.body));
            let what = match r.kind {
                RelationKind::Attribute => continue,
                RelationKind::State => format!("the `where` of state `{}`", r.path),
                RelationKind::View => format!("the `where` of given `{}`", r.path),
            };
            self.place(&c.body, Place::one_world(&what));
        }
        self.marker(r.mutable, state, &r.path, r.span);
        r.two_state = sum.two_state;
        r.behavioral = sum.behavioral;
        self.relations[r.id.index()] = sum;
    }

    fn given(&mut self, g: &mut Given) {
        let mut state = self.m.is_ordinary(&g.ty);
        let mut sum = Summary::default();
        for c in &mut g.cases {
            state |= self.infer(&mut c.filter).state;
            sum.join(self.summary(&c.filter));
            self.place(&c.filter, Place::one_world(&format!("the `where` of given `{}`", g.path)));
        }
        self.marker(g.mutable, state, &g.path, g.span);
        g.two_state = sum.two_state;
        g.behavioral = sum.behavioral;
        self.givens[g.id.index()] = sum;
    }

    /// Compare the declared marker with free state dependence.
    fn marker(&mut self, declared: bool, depends: bool, path: &str, span: Span) {
        let name = path.rsplit('.').next().unwrap_or(path);
        match (declared, depends) {
            (false, true) => self.error(
                codes::MISSING_MARKER,
                span,
                format!("`{path}` depends on the world, so it must be declared as `~{name}`"),
            ),
            (true, false) => self.error(
                codes::EXTRA_MARKER,
                span,
                format!("`{path}` does not depend on the world, so `~` must be dropped"),
            ),
            _ => {}
        }
    }

    // ---- Claims, contracts, policies ----

    fn claims(&mut self, m: &mut Model) {
        for c in &mut m.claims {
            self.infer(&mut c.formula);
            let place = match (c.scope, c.kind) {
                (ClaimScope::Effect(_), _) => Place::one_world("a requirement on an effect"),
                (ClaimScope::Given(_), _) => continue,
                (_, ClaimKind::Ensures) => Place { first: true, ..Place::exit("an `ensures`") },
                _ => Place { what: "", pair: true, behavior: true, first: true, delivery: true },
            };
            self.place(&c.formula, place);
            // The marker speaks for the written formula, not for the membership of its state.
            let written = match c.scope {
                ClaimScope::State(_) => c.formula.guard().1,
                _ => &c.formula,
            };
            if !c.declaration.contains('#') {
                self.marker(c.mutable, written.flags.state, &c.declaration, c.span);
            }
            c.timing = timing(c);
        }
    }

    fn contract(&mut self, c: &mut Contract, receiver: Option<VarId>) {
        for g in &mut c.accepts {
            self.guard(&mut g.body, "`accepts if`");
        }
        for g in &mut c.rejects {
            self.guard(&mut g.body, "`rejects if`");
        }
        for (list, kind, behavior) in
            [(&mut c.ensures, "an action's `ensures`", false), (&mut c.requires, "an action's `requires`", true)]
        {
            for p in list {
                self.infer(&mut p.body);
                self.place(&p.body, Place { behavior, ..Place::exit(kind) });
                self.never_new(&p.body, receiver);
            }
        }
        for r in &mut c.returns {
            self.within(&mut r.body.filter, Place::method("the `where` of a return clause"));
            if let Some(e) = &mut r.body.condition {
                self.guard(e, "the `if` of a return clause");
            }
        }
        for f in c.frames.iter_mut().flat_map(|f| &mut f.body) {
            if let Location::Relation { args, .. } = f {
                self.args(args, "a frame");
            }
        }
        for call in c.calls.iter_mut().flat_map(|c| std::iter::once(&mut c.body.primary).chain(&mut c.body.backup)) {
            for e in call.receiver.iter_mut().chain(&mut call.args) {
                self.within(e, Place::method("a required call"));
            }
            if let Some(e) = &mut call.condition {
                self.within(e, Place::method("`while`"));
            }
        }
        for e in &mut c.emissions {
            for a in &mut e.body.args {
                self.within(a, Place::method("a required effect"));
            }
            if let Some(e) = &mut e.body.condition {
                self.within(e, Place::method("`while`"));
            }
        }
        for b in &mut c.bounds {
            let (Bound::Only { allowed: a, .. } | Bound::Never { patterns: a, .. }) = &mut b.body;
            a.iter_mut().for_each(|p| self.pattern(p, "a bound"));
            if let Bound::Only { among, .. } = &mut b.body {
                among.iter_mut().for_each(|p| self.pattern(p, "a bound"));
            }
        }
        for r in &mut c.restrictions {
            self.pattern(&mut r.body.pattern, "a bound");
            self.within(&mut r.body.condition, Place::method("`only while`"));
        }
        c.policies.iter_mut().for_each(|p| self.policy(p));
    }

    fn within(&mut self, e: &mut Expr, place: Place) {
        self.infer(e);
        self.place(e, place);
    }

    /// Entry guards see the entry world and call bindings. A binding may be fresh, so it can be
    /// compared but not looked into.
    fn guard(&mut self, e: &mut Expr, what: &str) {
        self.within(e, Place::one_world(what));
        let mut found = vec![];
        e.walk(&mut |e| {
            let looks = |a: &Expr| match a.kind {
                ExprKind::Var(v) => self.m.var(v).role == VarRole::Binding && self.m.is_ordinary(&a.ty),
                _ => false,
            };
            let hit = match &e.kind {
                ExprKind::Read(_, args) => args.iter().any(looks),
                ExprKind::Given(_, Some(receiver)) => looks(receiver),
                _ => false,
            };
            if hit {
                found.push(e.span);
            }
        });
        for span in found {
            let message = format!(
                "{what} is evaluated at entry, where the result of a call may not exist yet; compare the value instead"
            );
            self.error(codes::ENTRY_READ, span, message);
        }
    }

    fn never_new(&mut self, e: &Expr, receiver: Option<VarId>) {
        let mut found = vec![];
        e.walk(&mut |e| match &e.kind {
            ExprKind::New(x) if matches!(x.kind, ExprKind::Var(v) if Some(v) == receiver) => found.push(e.span),
            _ => {}
        });
        for span in found {
            let message = "`new(self)` is always false here: the receiver of an instance action already lives at entry";
            self.diags.push(Diagnostic::warning(codes::NEVER_NEW, span, message));
        }
    }

    fn policy(&mut self, p: &mut Policy) {
        if let Some(c) = &mut p.condition {
            self.infer(c);
        }
        let mut selectors = vec![&mut p.target];
        if let Subject::Selector(s) = &mut p.subject {
            selectors.push(s);
        }
        for s in selectors {
            std::iter::once(&mut s.pattern).chain(&mut s.except).for_each(|p| self.pattern(p, "a policy"));
        }
    }

    fn pattern(&mut self, p: &mut Pattern, what: &str) {
        for e in pattern_exprs(p) {
            self.within(e, Place::one_world(what));
        }
    }

    fn args(&mut self, args: &mut [Arg], what: &str) {
        for a in args {
            if let Arg::Is(e) = a {
                self.within(e, Place::one_world(what));
            }
        }
    }

    // ---- Expressions ----

    fn read_summary(&self, e: &Expr) -> Summary {
        match &e.kind {
            ExprKind::Read(r, args) => {
                let mut sum = Summary::default();
                self.targets(*r, args).iter().for_each(|t| sum.join(self.relations[t.index()]));
                sum
            }
            ExprKind::Given(g, _) => self.givens[g.index()],
            _ => Summary::default(),
        }
    }

    fn summary(&self, e: &Expr) -> Summary {
        let (mut first, mut delivery) = (false, false);
        e.walk(&mut |e| {
            let read = self.read_summary(e);
            first |= matches!(e.kind, ExprKind::First) || read.first;
            delivery |= matches!(e.kind, ExprKind::Generated { .. }) || read.delivery;
        });
        let flags = e.flags;
        Summary { two_state: flags.two_state, behavioral: flags.behavioral, search: flags.search, first, delivery }
    }

    /// Fill the flags of an expression bottom up and check forms that are wrong anywhere.
    fn infer(&mut self, e: &mut Expr) -> Flags {
        let mut flags = Flags::default();
        let mut below: Vec<Flags> = vec![];
        for child in children(&mut e.kind) {
            let f = self.infer(child);
            below.push(f);
            flags.state |= f.state;
            flags.two_state |= f.two_state;
            flags.behavioral |= f.behavioral;
            flags.search |= f.search;
        }
        let sum = self.read_summary(e);
        flags.two_state |= sum.two_state;
        flags.behavioral |= sum.behavioral;
        flags.search |= sum.search;
        // The last child is the body, wherever there is one.
        let body = below.last().copied().unwrap_or_default();
        let selectors = below.split_last().is_some_and(|(_, rest)| rest.iter().any(|f| f.state));
        match &e.kind {
            ExprKind::Read(r, _) => flags.state |= self.m.relation(*r).mutable,
            ExprKind::Given(g, _) => flags.state |= self.m.given(*g).mutable,
            ExprKind::Empty | ExprKind::Exists(_) => {
                flags.state |= !matches!(&e.kind, ExprKind::Exists(t) if !self.m.is_ordinary(&Ty::Named(*t)))
            }
            ExprKind::Quantified(_, v, _) => flags.state |= self.m.is_ordinary(&self.m.var(*v).ty),
            ExprKind::First | ExprKind::Generated { .. } => {
                flags.state = true;
                flags.two_state = true;
            }
            ExprKind::New(inner) | ExprKind::Old(inner) | ExprKind::Enters(inner) | ExprKind::Leaves(inner) => {
                self.observation(e, inner);
                flags.two_state = true;
                flags.state |= matches!(e.kind, ExprKind::New(_));
            }
            ExprKind::Temporal(t, inner) => {
                self.nested(inner, t.keyword(), e.span);
                flags = Flags { state: false, two_state: false, behavioral: true, search: true };
            }
            ExprKind::ForStep { body: inner, .. } | ExprKind::ForEvent { body: inner, .. } => {
                self.nested(inner, "a step or event quantifier", e.span);
                if body.state {
                    let span = self.unanchored(inner).unwrap_or(inner.span);
                    let message =
                        "this read changes over time, so it must say `before` or `after` the bound occurrence";
                    self.error(codes::UNANCHORED, span, message.into());
                }
                flags = Flags {
                    state: selectors,
                    two_state: flags.two_state && !body.two_state,
                    behavioral: true,
                    search: true,
                };
            }
            ExprKind::At(side, _, inner) => {
                self.place(inner, Place::one_world(&format!("`{}`", side.keyword())));
                flags.state = false;
                flags.two_state = false;
            }
            ExprKind::ForMethod { .. } | ExprKind::Invokes(..) => flags.behavioral = true,
            _ => {}
        }
        e.flags = flags;
        flags
    }

    /// `old`, `new` and crossings compare two worlds, so their operand observes one.
    fn observation(&mut self, e: &Expr, inner: &Expr) {
        let word = match e.kind {
            ExprKind::New(_) => "new",
            ExprKind::Old(_) => "old",
            ExprKind::Enters(_) => "enters",
            _ => "leaves",
        };
        let crossing = matches!(e.kind, ExprKind::Enters(_) | ExprKind::Leaves(_));
        if inner.flags.two_state {
            let (name, span) = self.culprit(inner, false);
            self.error(
                codes::NESTED_OBSERVATION,
                span,
                format!("{name} cannot stand inside `{word}`, which already compares two worlds"),
            );
        } else if inner.flags.behavioral {
            let (name, span) = self.culprit(inner, true);
            self.error(
                codes::BEHAVIOR_NOT_ALLOWED,
                span,
                format!("{name} describes behavior and cannot stand inside `{word}`, which observes a world"),
            );
        } else if crossing && !inner.flags.state {
            let message =
                format!("`{word}` never happens here: `enters` and `leaves` need a predicate that can change");
            self.error(codes::NO_CHANGE, e.span, message);
        }
        if matches!(e.kind, ExprKind::New(_)) {
            return;
        }
        let mut late = None;
        inner.walk(&mut |x| {
            if let ExprKind::Var(v) = x.kind {
                if matches!(self.m.var(v).role, VarRole::Result | VarRole::Binding) {
                    late.get_or_insert((v, x.span));
                }
            }
        });
        if let Some((v, span)) = late {
            let message = format!("`{word}` reads the entry world, where `{}` does not exist yet", self.m.var(v).name);
            self.error(codes::ENTRY_READ, span, message);
        }
    }

    /// Temporal prefixes and occurrence bodies consume boundary predicates.
    fn nested(&mut self, body: &Expr, word: &str, span: Span) {
        if body.flags.search {
            let message = format!("a temporal search cannot be nested: `{word}` already ranges over histories");
            self.error(
                codes::NESTED_OBSERVATION,
                span,
                message.replace("`a step or event quantifier`", "a step or event quantifier"),
            );
        } else if body.flags.behavioral {
            let (name, span) = self.culprit(body, true);
            self.error(
                codes::BEHAVIOR_NOT_ALLOWED,
                span,
                format!("{name} describes behavior, but only a predicate on worlds can be observed over time"),
            );
        }
    }

    /// The innermost place where an expression starts to depend on the world.
    fn unanchored(&self, e: &Expr) -> Option<Span> {
        if !e.flags.state {
            return None;
        }
        let mut found = None;
        e.for_each_child(&mut |c| found = found.or_else(|| self.unanchored(c)));
        found.or(Some(e.span))
    }

    fn place(&mut self, e: &Expr, place: Place) {
        let what = place.what;
        if e.flags.behavioral && !place.behavior {
            let (name, span) = self.culprit(e, true);
            self.error(
                codes::BEHAVIOR_NOT_ALLOWED,
                span,
                format!("{name} describes behavior and cannot appear in {what}, which helps to define behavior"),
            );
        }
        let sum = self.summary(e);
        if e.flags.two_state && !place.pair && !sum.delivery {
            let (name, span) = self.culprit(e, false);
            self.error(
                codes::BOUNDARY_NOT_ALLOWED,
                span,
                format!("{name} compares worlds and cannot appear in {what}, which observes one world"),
            );
            return;
        }
        if sum.first && !place.first {
            let (name, span) = self.history(e, true);
            let message = format!(
                "{name} is about the start of a history and cannot appear in {what}: only committed boundaries have a start"
            );
            self.error(codes::BOUNDARY_NOT_ALLOWED, span, message);
        }
        if sum.delivery && !place.delivery {
            let (name, span) = self.history(e, false);
            let message = format!(
                "{name} tells what was delivered when a step or an action has ended and cannot appear in {what}, which is evaluated before"
            );
            self.error(codes::BOUNDARY_NOT_ALLOWED, span, message);
        }
    }

    /// Where an expression reads `first`, or `generated`, itself or through a definition.
    fn history(&self, e: &Expr, first: bool) -> (String, Span) {
        let mut found = (String::new(), e.span);
        e.walk(&mut |x| {
            let read = self.read_summary(x);
            let word = match &x.kind {
                ExprKind::First if first => "`first`".to_string(),
                ExprKind::Generated { .. } if !first => "`generated`".to_string(),
                _ if if first { read.first } else { read.delivery } => {
                    format!("`{}`, through its definition,", self.m.expr_text(x))
                }
                _ => return,
            };
            found = (word, x.span);
        });
        found
    }

    /// The outermost construct that makes an expression behavioral, or a comparison of worlds.
    fn culprit(&self, e: &Expr, behavior: bool) -> (String, Span) {
        let mut found = None;
        e.walk(&mut |x| {
            let word = match &x.kind {
                ExprKind::First if !behavior => "first",
                ExprKind::New(_) if !behavior => "new",
                ExprKind::Old(_) if !behavior => "old",
                ExprKind::Enters(_) if !behavior => "enters",
                ExprKind::Leaves(_) if !behavior => "leaves",
                ExprKind::Generated { .. } if !behavior => "generated",
                ExprKind::Temporal(t, _) if behavior => t.keyword(),
                ExprKind::ForStep { .. } if behavior => "step",
                ExprKind::ForEvent { .. } if behavior => "event",
                ExprKind::ForMethod { .. } if behavior => "action",
                ExprKind::Invokes(..) if behavior => "invokes",
                ExprKind::Read(..) | ExprKind::Given(..) => {
                    let sum = self.read_summary(x);
                    if if behavior { sum.behavioral } else { sum.two_state } {
                        found.get_or_insert((format!("`{}`, through its definition,", self.m.expr_text(x)), x.span));
                    }
                    return;
                }
                _ => return,
            };
            found.get_or_insert((format!("`{word}`"), x.span));
        });
        found.unwrap_or(("this".into(), e.span))
    }
}

/// When a claim is tested. A claim is about the start or an arrival when one of its guards says
/// so and nothing else in it compares worlds.
fn timing(c: &Claim) -> Timing {
    let flags = c.formula.flags;
    if matches!(c.scope, ClaimScope::Effect(_)) {
        return Timing::Attempt;
    }
    if flags.behavioral {
        return Timing::Behavior;
    }
    if !flags.state {
        return Timing::Stable;
    }
    if !flags.two_state {
        return Timing::World;
    }
    fn conjuncts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
        match &e.kind {
            ExprKind::And(items) => items.iter().for_each(|i| conjuncts(i, out)),
            _ => out.push(e),
        }
    }
    let (mut guards, mut body) = (vec![], &c.formula);
    while let (Some(g), rest) = body.guard() {
        conjuncts(g, &mut guards);
        body = rest;
    }
    let arrival = |e: &Expr| matches!(&e.kind, ExprKind::New(x) if matches!(x.kind, ExprKind::Var(v) if c.binders.first() == Some(&v)));
    let mut pairs = guards.iter().filter(|g| g.flags.two_state);
    let (Some(only), None, false) = (pairs.next(), pairs.next(), body.flags.two_state) else { return Timing::Step };
    match &only.kind {
        ExprKind::First => Timing::Start,
        ExprKind::New(_) if arrival(only) => Timing::Arrival,
        ExprKind::Or(items) => {
            let first = |e: &Expr| matches!(e.kind, ExprKind::First);
            match items.as_slice() {
                [a, b] if (first(a) && arrival(b)) || (first(b) && arrival(a)) => Timing::StartOrArrival,
                _ => Timing::Step,
            }
        }
        _ => Timing::Step,
    }
}

fn arg_exprs(args: &mut [Arg]) -> impl Iterator<Item = &mut Expr> {
    args.iter_mut().filter_map(|a| match a {
        Arg::Is(e) => Some(e),
        Arg::Any => None,
    })
}

fn pattern_exprs(p: &mut Pattern) -> Vec<&mut Expr> {
    match &mut p.kind {
        PatternKind::ReceiverMembers(e) => vec![e],
        PatternKind::Method { receiver, args, .. } => {
            receiver.iter_mut().chain(args.iter_mut().flat_map(|a| arg_exprs(a))).collect()
        }
        PatternKind::Relation { args, .. } => arg_exprs(args).collect(),
        PatternKind::Effect { args, .. } => args.iter_mut().flat_map(|a| arg_exprs(a)).collect(),
        _ => vec![],
    }
}

/// Direct subexpressions, the body last.
fn children(kind: &mut ExprKind) -> Vec<&mut Expr> {
    match kind {
        ExprKind::Bool(_) | ExprKind::Variant(..) | ExprKind::Participant(_) | ExprKind::Var(_) => vec![],
        ExprKind::First | ExprKind::Empty | ExprKind::Exists(_) => vec![],
        ExprKind::Read(_, items) | ExprKind::And(items) | ExprKind::Or(items) => items.iter_mut().collect(),
        ExprKind::Given(_, receiver) => receiver.iter_mut().map(|e| &mut **e).collect(),
        ExprKind::Not(e)
        | ExprKind::Quantified(_, _, e)
        | ExprKind::Old(e)
        | ExprKind::New(e)
        | ExprKind::Enters(e)
        | ExprKind::Leaves(e)
        | ExprKind::Temporal(_, e)
        | ExprKind::At(_, _, e)
        | ExprKind::Collect { filter: e, .. }
        | ExprKind::ForEvent { body: e, .. } => vec![e],
        ExprKind::Implies(a, b) | ExprKind::Eq(a, b) | ExprKind::Contains(a, b) => vec![a, b],
        ExprKind::Generated { args, local, .. } => args.iter_mut().chain(local.iter_mut().map(|e| &mut **e)).collect(),
        ExprKind::ForStep { pattern, body, .. } => {
            let mut out = pattern_exprs(pattern);
            out.push(body);
            out
        }
        ExprKind::ForMethod { domain, body, .. } => {
            let mut out: Vec<&mut Expr> = vec![];
            if let MethodDomain::Receiver(e) = domain {
                out.push(e);
            }
            out.push(body);
            out
        }
        ExprKind::Invokes(a, b) => {
            let mut out = pattern_exprs(a);
            out.extend(pattern_exprs(b));
            out
        }
    }
}
