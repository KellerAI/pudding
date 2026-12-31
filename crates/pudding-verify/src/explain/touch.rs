//! Which locations a declaration speaks about. Purely syntactic: it says where to look, not what
//! a proof needs.

use pudding_sema::core::*;
use std::collections::BTreeSet;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Touch {
    pub relations: BTreeSet<RelId>,
    pub givens: BTreeSet<GivenId>,
    /// Populations.
    pub types: BTreeSet<TypeId>,
    pub effects: BTreeSet<EffectId>,
    pub methods: BTreeSet<MethodId>,
}

impl Touch {
    /// Everything a formula speaks about, through definitions and bindings.
    pub fn formula(m: &Model, e: &Expr) -> Touch {
        let mut out = Touch::default();
        out.follow(m, vec![e]);
        out
    }

    pub fn claim(m: &Model, c: &Claim) -> Touch {
        let mut out = Touch::formula(m, &c.formula);
        c.binders.iter().for_each(|v| out.ranges_over(m, &m.var(*v).ty));
        out
    }

    /// What a withdrawable element speaks about. Empty for an unknown id.
    pub fn element(m: &Model, id: &str) -> Touch {
        let mut out = Touch::default();
        m.claims_named(id).for_each(|c| out.add(Touch::claim(m, c)));
        for x in &m.methods {
            let k = &x.contract;
            let mut exprs: Vec<&Expr> =
                k.accepts.iter().chain(&k.rejects).chain(&k.ensures).filter(|c| c.id == id).map(|c| &c.body).collect();
            for c in k.returns.iter().filter(|c| c.id == id) {
                exprs.extend(std::iter::once(&c.body.filter).chain(&c.body.condition));
            }
            for c in k.emissions.iter().filter(|c| c.id == id) {
                out.effects.insert(c.body.effect);
                exprs.extend(c.body.args.iter().chain(&c.body.condition));
            }
            for call in k
                .calls
                .iter()
                .filter(|c| c.id == id)
                .flat_map(|c| std::iter::once(&c.body.primary).chain(&c.body.backup))
            {
                out.methods.extend(&call.candidates);
                exprs.extend(call.receiver.iter().chain(&call.args).chain(&call.condition));
            }
            out.follow(m, exprs);
            for l in k.frames.iter().filter(|c| c.id == id).flat_map(|c| &c.body) {
                match l {
                    Location::Relation { relation, .. } => drop(out.relations.insert(*relation)),
                    Location::New(t) => drop(out.types.insert(*t)),
                    Location::NewResult => x.result.iter().for_each(|r| out.ranges_over(m, &m.var(*r).ty)),
                }
            }
            for c in k.restrictions.iter().filter(|c| c.id == id) {
                out.matches(&c.body.pattern.matches);
                out.follow(m, vec![&c.body.condition]);
            }
            for c in k.bounds.iter().filter(|c| c.id == id) {
                match &c.body {
                    Bound::Only { allowed, among, .. } => {
                        allowed.iter().chain(among).for_each(|p| out.matches(&p.matches))
                    }
                    Bound::Never { patterns, .. } => patterns.iter().for_each(|p| out.matches(&p.matches)),
                }
            }
        }
        let policies = m.policies.iter().chain(m.methods.iter().flat_map(|x| &x.contract.policies));
        policies.filter(|p| p.id == id).for_each(|p| out.matches(&p.target.pattern.matches));
        m.inventories.iter().filter(|i| i.id == id).for_each(|i| out.matches(&i.target.matches));
        for s in m.seals.iter().filter(|s| s.id == id) {
            match &s.kind {
                // What an undeclared action of the owner could change.
                SealKind::Methods { owner, .. } => {
                    out.relations.extend(m.relations.iter().filter(|r| r.owner == *owner && r.mutable).map(|r| r.id));
                }
                SealKind::Descendants { family, .. } | SealKind::Final { family } | SealKind::Bound { family, .. } => {
                    out.types.insert(*family);
                }
            }
        }
        out
    }

    pub fn meets(&self, other: &Touch) -> bool {
        !self.relations.is_disjoint(&other.relations)
            || !self.types.is_disjoint(&other.types)
            || !self.effects.is_disjoint(&other.effects)
            || !self.methods.is_disjoint(&other.methods)
    }

    fn add(&mut self, other: Touch) {
        self.relations.extend(other.relations);
        self.givens.extend(other.givens);
        self.types.extend(other.types);
        self.effects.extend(other.effects);
        self.methods.extend(other.methods);
    }

    fn matches(&mut self, x: &Matches) {
        self.relations.extend(&x.relations);
        self.types.extend(&x.types);
        self.effects.extend(&x.effects);
        self.methods.extend(&x.methods);
    }

    fn ranges_over(&mut self, m: &Model, ty: &Ty) {
        match ty {
            Ty::Named(t) if m.is_ordinary(ty) => drop(self.types.insert(*t)),
            Ty::Set(t) => self.ranges_over(m, t),
            _ => {}
        }
    }

    fn follow<'m>(&mut self, m: &'m Model, mut open: Vec<&'m Expr>) {
        while let Some(e) = open.pop() {
            let mut read = vec![];
            e.walk(&mut |e| match &e.kind {
                ExprKind::Read(r, _) => read.push(*r),
                ExprKind::Given(g, _) => {
                    if self.givens.insert(*g) {
                        open.extend(m.given(*g).cases.iter().map(|c| &c.filter));
                    }
                }
                ExprKind::Exists(t) => drop(self.types.insert(*t)),
                ExprKind::Quantified(_, v, _) | ExprKind::Collect { element: v, .. } => {
                    self.ranges_over(m, &m.var(*v).ty)
                }
                ExprKind::Generated { effect, .. } | ExprKind::ForEvent { effect, .. } => {
                    self.effects.insert(*effect);
                }
                ExprKind::ForStep { pattern, .. } => self.matches(&pattern.matches),
                ExprKind::Invokes(a, b) => {
                    self.matches(&a.matches);
                    self.matches(&b.matches);
                }
                _ => {}
            });
            for r in read {
                let realized = m.types.iter().filter_map(|t| m.entity(t.id)).flat_map(|t| &t.realizations);
                for r in realized.filter(|(slot, _)| *slot == r).map(|(_, by)| *by).chain([r]) {
                    if self.relations.insert(r) {
                        if let Definition::Derived(cases) = &m.relation(r).definition {
                            open.extend(cases.iter().map(|c| &c.body));
                        }
                    }
                }
            }
        }
    }
}
