//! Findings: well-formed contracts that ask for what policy or inventories exclude. What a contract
//! mentions takes no authority (D72), only what it does.

use super::*;
use crate::codes;
use pudding_util::{Diagnostic, Span};

/// Which arm of a required call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arm {
    Primary,
    /// Owed only when the primary refuses.
    Backup,
}

/// What stands in the way of an action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Obstacle {
    Authority,
    Inventory,
    /// The method's own `only`, `never` or `blocks tree`.
    OwnBound,
}

/// Something for the verifier to judge. None of these makes the source invalid. `decision` is
/// never [`Decision::Always`]. For [`Decision::Never`] the obligation is impossible whenever it is
/// owed; a condition must be checked at the place where it is owed.
#[derive(Clone, Debug)]
pub enum Finding {
    /// A required call or delivery is excluded (Q17d).
    ForbiddenRequiredAction {
        method: MethodId,
        clause: String,
        arm: Arm,
        /// [`Target::Method`] after dispatch, or [`Target::Effect`].
        target: Target,
        /// No method that the call may reach after dispatch can be entered, not even an override that comes
        /// with an undeclared implementation of this one.
        every_target: bool,
        decision: Decision,
        obstacle: Obstacle,
        span: Span,
    },
}

impl Finding {
    pub fn method(&self) -> MethodId {
        match self {
            Finding::ForbiddenRequiredAction { method, .. } => *method,
        }
    }

    /// The obligation cannot be met on any input on which it is owed.
    pub fn is_certain(&self) -> bool {
        match self {
            Finding::ForbiddenRequiredAction { decision, every_target, .. } => decision.is_never() && *every_target,
        }
    }
}

/// A relation mentioned in a condition, with its arguments where it is written.
pub(super) struct ReadSite {
    pub relation: RelId,
    pub args: Vec<Expr>,
}

impl<'m> Authority<'m> {
    /// Obligations of runnable methods that authority, inventories or own bounds exclude, always
    /// or under a condition.
    pub fn findings(&self) -> Vec<Finding> {
        let mut out = vec![];
        for x in self.m.methods.iter().filter(|x| self.is_runnable(x.id)) {
            self.required(x, &mut out);
        }
        out
    }

    fn site(&self, x: &Method, args: Vec<Expr>, span: Span) -> Site {
        let var =
            |v: VarId| Expr { kind: ExprKind::Var(v), ty: self.m.var(v).ty.clone(), flags: Flags::default(), span };
        let actor = match x.receiver {
            Receiver::Instance(v) => Some(var(v)),
            _ => None,
        };
        Site { actor, actor_args: x.params.iter().map(|p| var(*p)).collect(), args }
    }

    // ---- What a condition mentions ----

    /// The reads in a condition. A `given` is local shorthand, so its filter is read in place.
    pub(super) fn read_sites(&self, e: &Expr) -> Vec<ReadSite> {
        let (mut out, mut givens, mut views) = (vec![], vec![], vec![]);
        self.collect_reads(e, &mut out, &mut givens, &mut views);
        out
    }

    fn collect_reads(&self, e: &Expr, out: &mut Vec<ReadSite>, givens: &mut Vec<GivenId>, views: &mut Vec<RelId>) {
        let mut bodies: Vec<&Expr> = vec![];
        e.walk(&mut |x| match &x.kind {
            ExprKind::Read(r, args) => match &self.m.relation(*r).definition {
                Definition::Derived(cases) if self.m.relation(*r).kind == RelationKind::View => {
                    if !views.contains(r) {
                        views.push(*r);
                        bodies.extend(cases.iter().map(|c| &c.body));
                    }
                }
                _ => out.push(ReadSite { relation: *r, args: args.clone() }),
            },
            ExprKind::Given(g, _) if !givens.contains(g) => {
                givens.push(*g);
                bodies.extend(self.m.given(*g).cases.iter().map(|c| &c.filter));
            }
            _ => {}
        });
        for b in bodies {
            self.collect_reads(b, out, givens, views);
        }
    }

    /// The relations that a read may reach through the receiver's exact type.
    pub(super) fn denoted(&self, r: RelId, receiver: Option<&Ty>) -> Vec<RelId> {
        let Some(Ty::Named(t)) = receiver else { return vec![r] };
        if !matches!(self.m.relation(r).definition, Definition::Abstract) {
            return vec![r];
        }
        let family = self.m.types.iter().filter(|x| self.m.is_subtype(x.id, *t));
        let live = family
            .filter(|x| self.m.entity(x.id).is_some_and(|e| !e.is_abstract) || self.has_unknown_descendants(x.id));
        let mut out: Vec<RelId> = live.map(|x| self.m.realization(r, x.id)).collect();
        out.sort();
        out.dedup();
        out
    }

    // ---- Required actions ----

    fn required(&self, x: &Method, out: &mut Vec<Finding>) {
        for c in &x.contract.calls {
            let arms =
                std::iter::once((Arm::Primary, &c.body.primary)).chain(c.body.backup.iter().map(|b| (Arm::Backup, b)));
            for (arm, call) in arms {
                let reached = self.dispatch(call);
                let args: Vec<Expr> = call.receiver.iter().chain(&call.args).cloned().collect();
                let site = self.site(x, args, c.span);
                let targets: Vec<Target> =
                    reached.into_iter().filter(|m| self.is_runnable(*m)).map(Target::Method).collect();
                self.owed(x, (&c.id, arm, c.span), Verb::Invokes, &targets, &site, out);
            }
        }
        for c in &x.contract.emissions {
            let site = self.site(x, c.body.args.clone(), c.span);
            self.owed(x, (&c.id, Arm::Primary, c.span), Verb::Generates, &[Target::Effect(c.body.effect)], &site, out);
        }
    }

    fn owed(
        &self,
        x: &Method,
        (clause, arm, span): (&str, Arm, Span),
        verb: Verb,
        targets: &[Target],
        site: &Site,
        out: &mut Vec<Finding>,
    ) {
        let actor = Actor::Method(x.id);
        let decided: Vec<(Target, Decision)> =
            targets.iter().map(|t| (*t, self.possible(actor, verb, *t).at(self.m, site))).collect();
        // Whoever implements an abstract method may override the other one, too.
        let open = || {
            let all = Authority::with(self.m, self.options.clone().for_proofs());
            targets.iter().any(|t| !all.possible(actor, verb, *t).at(self.m, site).is_never())
        };
        let every_target = decided.iter().all(|(_, d)| d.is_never()) && !(self.to_come(actor).is_some() && open());
        for (target, decision) in decided {
            if decision.is_always() {
                continue;
            }
            let admission = self.admission(actor, verb, target);
            let own: Vec<&str> = self.tree_blocks(x.id).map(|p| p.id.as_str()).collect();
            let others = admission.blocks.iter().filter(|b| !own.contains(&b.id.as_str())).map(|b| b.when.clone());
            let gates = admission.gates.iter().map(|g| g.admits());
            let authority = Decision::any(others).not().and(Decision::all(gates)).at(self.m, site);
            let listed = self.listed(actor, verb, target).at(self.m, site);
            // An action that is excluded outright is not blamed on a mere condition.
            let blame = [(Obstacle::Authority, &authority), (Obstacle::Inventory, &listed)];
            let never = decision.is_never();
            let obstacle = blame.iter().find(|(_, d)| if never { d.is_never() } else { !d.is_always() }).map(|b| b.0);
            out.push(Finding::ForbiddenRequiredAction {
                method: x.id,
                clause: clause.to_string(),
                arm,
                target,
                every_target,
                decision,
                obstacle: obstacle.unwrap_or(Obstacle::OwnBound),
                span,
            });
        }
    }

    // ---- Warnings ----

    /// Entries of a frame or an `only` clause that nothing in the method's reach can use. They
    /// grant nothing, so they suggest a missing permission.
    pub fn diagnostics(&self) -> Vec<Diagnostic> {
        if !self.options.declared {
            return Authority::with(self.m, Options { declared: true, ..self.options.clone() }).diagnostics();
        }
        let mut out: Vec<Diagnostic> = vec![];
        let mut warn = |code, span, message: String| {
            if !out.iter().any(|d| d.span == span && d.message == message) {
                out.push(Diagnostic::warning(code, span, message));
            }
        };
        for x in self.m.methods.iter().filter(|x| self.is_runnable(x.id)) {
            let actor = Actor::Method(x.id);
            // Inherited clauses are judged where they are written.
            let written = |author: OwnerId| author == x.owner;
            let tree: BTreeSet<PlaceKind> = self.tree(actor).iter().map(|p| p.kind).collect();
            for c in x.contract.frames.iter().filter(|c| written(c.author)) {
                for l in &c.body {
                    let places = self.location(x, l);
                    // An abstract relation may be realized by definitions, which nothing changes.
                    let known = |k: &PlaceKind| {
                        tree.contains(k) || matches!(k, PlaceKind::Relation(r) if self.is_announced(*r))
                    };
                    if places.is_empty() || places.iter().any(|p| known(&p.kind)) {
                        continue;
                    }
                    let what = self.m.location_text(l);
                    let message = format!("`{}` may change {what}, but neither it nor anything it may call does; only actions of its owner change a fact, and a frame grants nothing", x.path);
                    warn(codes::UNUSABLE_FRAME, c.span, message);
                }
            }
            for c in x.contract.bounds.iter().filter(|c| written(c.author)) {
                let Bound::Only { verb, allowed, .. } = &c.body else { continue };
                for p in allowed {
                    let usable = match verb {
                        ContractVerb::Invokes => {
                            self.targets(Verb::Invokes).into_iter().any(|t| self.usable(x, p, Verb::Invokes, t))
                        }
                        ContractVerb::Generates => {
                            let selected = |e: EffectId| {
                                let a = Action::new(actor, Verb::Generates, Target::Effect(e));
                                !self.selects(p, &a, Frame { given: own_values(x), ..Frame::default() }).is_never()
                            };
                            self.effects(actor).iter().any(|k| matches!(k.kind, PlaceKind::Effect(e) if selected(e)))
                        }
                    };
                    if !usable {
                        let message = format!(
                            "`{}` may {} `{}`, but is never authorized to; `only` grants nothing",
                            x.path,
                            verb_word(*verb),
                            p.text
                        );
                        warn(codes::UNUSABLE_BOUND, p.span, message);
                    }
                }
            }
        }
        out.sort_by_key(|d| (d.span.file, d.span.start));
        out
    }

    fn usable(&self, x: &Method, p: &Pattern, verb: Verb, target: Target) -> bool {
        let a = Action::new(Actor::Method(x.id), verb, target);
        let selected = self.selects(p, &a, Frame { given: own_values(x), ..Frame::default() });
        !selected.is_never() && !self.admitted(a.actor, verb, target).and(self.listed(a.actor, verb, target)).is_never()
    }
}

fn verb_word(v: ContractVerb) -> &'static str {
    match v {
        ContractVerb::Invokes => "invoke only",
        ContractVerb::Generates => "generate only",
    }
}
