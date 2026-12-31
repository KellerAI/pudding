//! Which declarations have anything to do with each other.
//!
//! Two families of types or relations are in the same *part* of a model if a chain of claims,
//! definitions and contracts links them. Entities that nothing links are in different parts, and
//! what is known about one says nothing about the other.
//!
//! This only selects hypotheses for proofs. A proof with fewer hypotheses is still a proof, so a
//! link that is missing here can cost a result and never makes a wrong one. Links through mere
//! authority are left out for that reason: a method that may call everybody links nobody.

use crate::layout::Layout;
use crate::observe::dependencies;
use crate::translate::entity_type;
use pudding_sema::core::*;
use pudding_util::profile;
use std::collections::BTreeSet;

pub struct Parts<'m> {
    m: &'m Model,
    /// The part of each relation, then of each type.
    part: Vec<usize>,
    /// The parts of each method.
    methods: Vec<BTreeSet<usize>>,
}

type Reads = (BTreeSet<RelId>, BTreeSet<TypeId>);

impl<'m> Parts<'m> {
    pub fn new(m: &'m Model) -> Parts<'m> {
        let _phase = profile::span("partition analysis");
        let part = (0..m.relations.len() + m.types.len()).collect();
        let mut out = Parts { m, part, methods: vec![] };
        for t in m.types.iter().filter_map(|t| Some((t.id, m.entity(t.id)?))) {
            t.1.parent.into_iter().for_each(|p| out.link(&(BTreeSet::new(), BTreeSet::from([t.0, p]))));
            t.1.realizations.iter().for_each(|(slot, by)| out.link(&(BTreeSet::from([*slot, *by]), BTreeSet::new())));
        }
        for r in &m.relations {
            let mut reads = out.reads(match &r.definition {
                Definition::Derived(cases) => cases.iter().map(|c| &c.body).collect(),
                _ => vec![],
            });
            reads.0.insert(r.id);
            reads.1.extend(r.params.iter().filter_map(|t| entity_type(m, t)));
            out.link(&reads);
        }
        for c in &m.claims {
            let reads = out.of_claim(c);
            out.link(&reads);
        }
        let methods: Vec<Reads> = m.methods.iter().map(|x| out.of_method(x)).collect();
        methods.iter().for_each(|reads| out.link(reads));
        // What a condition lets happen, and what the condition is about.
        for p in m.policies.iter().chain(m.methods.iter().flat_map(|x| &x.contract.policies)) {
            if let Some(condition) = &p.condition {
                let mut reads = out.reads(vec![condition]);
                let target = &p.target.pattern.matches;
                reads.0.extend(&target.relations);
                reads.1.extend(&target.types);
                out.link(&reads);
            }
        }
        out.methods = methods.iter().map(|reads| out.find(reads)).collect();
        out
    }

    /// The parts of what a method runs on and of everything that its contract mentions.
    pub fn of(&self, id: MethodId) -> &BTreeSet<usize> {
        &self.methods[id.index()]
    }

    fn reads(&self, all: Vec<&Expr>) -> Reads {
        let (mut relations, mut types) = (BTreeSet::new(), BTreeSet::new());
        all.into_iter().for_each(|e| dependencies(self.m, e, &mut relations, &mut types));
        (relations, types)
    }

    fn variables<'a>(&'a self, vars: impl Iterator<Item = &'a VarId> + 'a) -> impl Iterator<Item = TypeId> + 'a {
        vars.filter_map(|v| entity_type(self.m, &self.m.var(*v).ty))
    }

    pub fn of_claim(&self, c: &Claim) -> Reads {
        let mut out = self.reads(vec![&c.formula]);
        out.1.extend(self.variables(c.binders.iter()));
        out
    }

    /// What a method runs on, and everything that its contract mentions.
    pub fn of_method(&self, x: &Method) -> Reads {
        let c = &x.contract;
        let mut all: Vec<&Expr> =
            c.accepts.iter().chain(&c.rejects).chain(&c.ensures).chain(&c.requires).map(|c| &c.body).collect();
        all.extend(c.returns.iter().flat_map(|c| c.body.condition.iter().chain([&c.body.filter])));
        all.extend(c.emissions.iter().flat_map(|e| e.body.args.iter().chain(&e.body.condition)));
        let calls: Vec<&Call> =
            c.calls.iter().flat_map(|c| [Some(&c.body.primary), c.body.backup.as_ref()]).flatten().collect();
        all.extend(calls.iter().flat_map(|c| c.receiver.iter().chain(&c.args).chain(&c.condition)));
        let mut out = self.reads(all);
        let own = if let Receiver::Instance(v) = x.receiver { Some(v) } else { None };
        out.1.extend(self.variables(own.iter().chain(&x.params).chain(&x.result)));
        for y in calls.iter().flat_map(|c| &c.candidates).map(|i| self.m.method(*i)) {
            out.1.extend(
                self.variables(
                    if let Receiver::Instance(v) = &y.receiver { Some(v) } else { None }
                        .into_iter()
                        .chain(&y.params)
                        .chain(&y.result),
                ),
            );
        }
        for l in c.frames.iter().flat_map(|f| &f.body) {
            match l {
                Location::Relation { relation, .. } => drop(out.0.insert(*relation)),
                Location::New(t) => drop(out.1.insert(*t)),
                Location::NewResult => {}
            }
        }
        out
    }

    fn nodes<'a>(&'a self, (relations, types): &'a Reads) -> impl Iterator<Item = usize> + 'a {
        relations.iter().map(|r| r.index()).chain(types.iter().map(|t| self.m.relations.len() + t.index()))
    }

    fn link(&mut self, reads: &Reads) {
        let old = self.find(reads);
        if let Some(first) = old.first().copied() {
            self.part.iter_mut().filter(|p| old.contains(p)).for_each(|p| *p = first);
        }
    }

    /// The parts to which these belong.
    pub fn find(&self, reads: &Reads) -> BTreeSet<usize> {
        self.nodes(reads).map(|n| self.part[n]).collect()
    }

    /// The families in these parts.
    pub fn families(&self, parts: &BTreeSet<usize>) -> BTreeSet<TypeId> {
        Layout::new(self.m)
            .families()
            .into_iter()
            .filter(|t| parts.contains(&self.part[self.m.relations.len() + t.index()]))
            .collect()
    }
}
