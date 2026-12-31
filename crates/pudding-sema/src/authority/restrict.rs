//! `invokes … only while …` and `generates … only while …`.
//!
//! What such a clause asks of an attempt depends on the moment of the attempt, so it is no part of
//! [`Authority::possible`]: nothing that these clauses may rule out is left out there.

use super::*;

impl Authority<'_> {
    /// The clauses of `by` about what `doer` does, each with the attempts it selects. For calls `doer`
    /// is `by` itself; for effects it is `by` or anyone beneath it. In the decisions [`Part::Actor`] and
    /// [`Part::ActorArg`] are the receiver and parameters of `by`, as in [`Authority::beneath`].
    pub fn restrictions(
        &self,
        by: MethodId,
        doer: Actor,
        verb: Verb,
        target: Target,
    ) -> Vec<(&Clause<Restriction>, Decision)> {
        let x = self.m.method(by);
        let given = own_values(x);
        let a = Action::new(doer, verb, target);
        let fits = |c: &&Clause<Restriction>| {
            self.enabled(&c.id)
                && match c.body.verb {
                    ContractVerb::Invokes => verb == Verb::Invokes && doer == Actor::Method(by),
                    ContractVerb::Generates => verb == Verb::Generates,
                }
        };
        let selected = |c: &Clause<Restriction>| {
            let f = Frame { source: &c.id, given: given.clone(), at_entry: true, ..Frame::default() };
            self.selects(&c.body.pattern, &a, f)
        };
        let all = x.contract.restrictions.iter().filter(fits).map(|c| (c, selected(c)));
        all.filter(|(_, d)| !d.is_never()).collect()
    }
}
