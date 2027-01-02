# Pudding v0.1 — meaning of a model and how it is verified

This is the working statement of the semantics the implementation targets, assembled from the [specification](../spec/README.md) and the decisions that settled what it leaves open. Part A says what a model **means**. Part B says how the verifier **decides** it. Where part B is weaker than part A, the gap is an implementation limit: it must surface as `Unsupported` with a limitation code (see `limitations.md`) and never as a changed meaning.

Tags: **[S]** specification, **[D]** confirmed decision.

Labels such as [D72] and Q17 number these decisions. Rules, tests and comments in the code use them to say that they belong together. "Answer 4" is a part of decision D61, and an "issue" or a bare number behind a decision is the question that it settled. The records of the decisions are not published in this repository. What follows from them is stated here.

---

# Part A — Meaning

## A1. Worlds

- A world gives each concrete ordinary type a finite live population and each primitive relation a truth value on live tuples. A read with a non-live argument is false. Quantifiers range over live objects. [S]
- Different concrete types have disjoint identities. A variable of parent type `T` ranges over `T`'s direct instances (if `T` is concrete) and all its descendants. If the family is not sealed by `closes entity *(T)` and `T` is not `final`, it also has unknown descendants, about which only the parent's contract is known. [D18]
- A `final entity` has no descendants, declared or not. A source that declares one is invalid, wherever and in whatever order (E1023). The bound is a premise with the ID `T#final`. It says nothing about unlisted actions or the number of objects. [D94]
- Primitive relations: `opaque` attributes and independent states. *Stable* (no `~`) relations keep their value on existing tuples forever. *Mutable* (`~`) ones can change, by an action of their owner and in no other way (A4). Derived attributes, derived states and `given … all` views are definitions and recompute. [S]
- No deletion: populations only grow. Enums and finite participants are fixed values with no population.
- A singular `given g: some unique T(x) where P` denotes the one match. It carries an implicit goal `∀ live receiver: ∃! x. P` at every boundary; without a unique match, as can happen inside a step, whatever depends on it has no value; it may be read only where that goal is established, otherwise dependents are `Unsupported` citing it. [D32]

## A2. History

- A history is a sequence of committed worlds `s₀, s₁, …`. `s₀` is an admitted start. Each step is one **outer operation**: a finite, nonempty sequence of acts by the outside caller, compared at entry and committed exit. An act is an outer invocation of an action, or a creation or emission by an external actor. Nothing changes between steps, and no fact changes by itself. [D15, D57, D74]
- **Being allowed to do two things does not put a commit between them.** The outside caller may do them in one operation or in several. Each act is checked in the world in which it happens, for its own actor: composing gives nobody a right, and a later act may use an object that an earlier one introduced. Persistent claims are read at the ends of the operation, not between its acts. [D57]
- An outer invocation begins with an external actor that may invoke the action in the entry world, on a legal target and with legal arguments. This holds for unlisted actions as for named ones. Local authority starts nothing: an action that only insiders may invoke runs as a nested call. [D61]
- A refused outer invocation changes nothing, and what the operation did before it stays. Nested calls add no boundaries.
- `first` is true only at `s₀`. `new(x)` at a boundary: `x` live there and not at the preceding boundary (false at `s₀`). Inside an action clause `new`, `old`, `enters`, `leaves` compare that invocation's entry and successful exit; at entity or model scope they compare consecutive committed worlds. [S]
- `enters P` and `leaves P` need the objects that `P` takes from around it at both ends: all of them live before and after. What `P` quantifies over itself is not fixed, so `enters(some Job(j): …)` can be true of a birth. At `s₀` both are false, and so is `new`. An object that is born with `P` true is new and has crossed nothing; a later change of `P` is a crossing. [D55]

## A3. Constraints and goals

`ensures P` adds a constraint; `requires P` adds a goal checked against the constrained model. `:: assumption` does not change the formula or its scope. [D14, D16] It can mark any premise: an `ensures`, another clause of an action, a policy, an inventory or a seal. Results name the marked premises among their supports, and `--no-assumptions` accepts none that relies on one. It never accepts what a plain check refuses. A marked premise that only forbids something is withdrawn as with `--without`. One that grants or demands something (`permits`, `accepts if`, a required `invokes` or `generates`) stays in the model, and what is proved with it, or not established without it, is `Unsupported`. A mark on a row of an inventory is about the inventory. On a goal, on the `pass` of an action and on `uses` it changes nothing.

| Where written | Boundary it applies to |
| --- | --- |
| Action body | Every successful return of that action, nested invocations included, also if a caller refuses later and undoes it. `old` is the entry of that invocation. [D51, D52] |
| Entity (instance) | Every committed world, for every live receiver, subject to its guard. With `first`: `s₀` only. With `new(self)`/`enters`/`leaves`/`old`: every pair of consecutive committed worlds. |
| Entity `static`, model, file | Every committed world (once, no receiver), subject to its guard. |
| State body | Every committed world, for every tuple in the state: `member ⇒ P`. |
| Effect body `requires` | Every attempt of that effect, on its payload. |

A marker-free (stable) entity guarantee holds in every world an object is live in, internal instants included, because stable rows never change and nothing is deleted.

Constraints are not a licence to lose behavior (see A7): they restrict what the open parts of the model may do; they cannot cancel a success someone owes.

## A4. Actors and authority

Actors: each declared action (attributed to the entity or model that **declares** it, even when inherited); the *unknown actions* of every entity or model whose action list is not sealed; *external actors*.

**Facts have no access control.** Whoever writes a formula may mention any relationship: in a guard, a `where`, a selector, a definition, a `given`, a claim. Nobody needs permission for that, and no verdict depends on who mentions what. Replacing a formula by an equal one, naming it or splitting it changes nothing. `private` and `guarded` do not apply to attributes (E0123), `reads` and `writes` are no verbs (E0122), and a fact is no gate (E3007). What protects information or a mechanism is access to the action that gives or does it. [D72]

**Who changes a fact.** An existing tuple of a mutable primitive changes only by a direct act of an action of the entity or model that declares it: a listed action, or an unlisted one while the list is open. Somebody else causes a change only by invoking such an action, and needs access to that. Declaring a fact grants the world no step: with the list closed, the contracts of the actions and the routes to them can prove that a fact stays. The seal alone proves nothing. A definition is recomputed when what it mentions changes. [D74] What an entity declares, the actions of its descendants may change too, on every object that has the fact, not only on their own. They get no right to facts of a sibling, of a model around the ancestor, or, as actions of the ancestor, to facts that only a descendant has. Frames and inventories bind them as before. [D80]

Policies are about `invokes`, `creates` and `generates`:

`admitted(actor, verb, target) = no matching block ∧ every gate on the way admits` [S]

The rules below are D41, D43, D45, D46, D50, D61, D76, D79, D80 and D93 to D98. An independent reading of them is `tools/admission_check.py`.

- **Local access.** The actions that an entity or model declares, listed or not, and those declared inside it pass its boundary and the gates of its members without a grant. A grant to some insiders keeps no other insider out. Only `blocks` does. [D43] The actions of a descendant, listed or not, also pass the gates of what they inherit, whoever the receiver is. That goes downward only: it opens no sibling's gate, no gate of the model around the ancestor, and none that a descendant adds in front of the ancestor's own actions, an override included. It is no right to *create* the ancestor, and no right to issue a grant for its private gate. [D80]
- **Gates.** A gate is a `private` or `guarded` declaration on the way to the target: the target itself, and what encloses it. It is open to those who are declared behind it. Each gate is judged alone. For an inherited member the way has the gates around its declaration and those around the actual receiver's type; a static member has only the former. An override is a declaration with a gate of its own. Unmarked declarations are open. [D43, D45, answers 7 and 8] An action does not pass the gates around its own object by running on it. [D93, 26]
- **Grants.** `permits` opens the gates at its explicit target, at a named collection, and in between those that the issuer itself declares; a guarded gate in between stays closed. `at G` restricts the rule to one gate, which has to lie on the way to everything that the rule selects (E3006). A private gate opens only by a rule of the entity or model that declares it (E3001). If a wildcard also reaches private gates that the issuer cannot open, those stay shut and W3001 names them. [D46, D50, answers 1, 4 and 6]
- **Who may issue a rule.** A rule needs an issuer with a say over every active pair of actor and target that it covers: it declares one of them or what encloses it, or it is a model that composes both by nesting or inclusion. Active file scope speaks for the file. The same test holds for `permits` (E3001) and `blocks` (E3002). No model composes external actors, so none can block "everyone" for a resource it merely includes. A rule in an action or effect speaks for that member only; a state only adds a condition to a rule of its owner. Rules of declarations that are not active are dormant and are judged when they are selected. [D41, D45, answers 12 and 13]
- **Collections.** `self`, `self.*` and a named entity include inherited members, additions of active descendants and static members, inherited ones too, listed or not. A model contains what is declared in it and what its objects can do, on them; a static action that such an object inherits from elsewhere is not in it. The same expansion holds in policies, exceptions, inventories, `never`, `only … among` and queries about steps. [D50, D93 (34), D95] Within one entity-wide rule two uses of `self` as an instance are the same object; a static actor has no receiver, so `self` does not tie it. In a state or an instance action `self` is that object. Written in an entity, `self` is the whole family, whatever realization is chosen for it.
- **Undeclared descendants.** An open entity may have descendants that nobody has declared, beside it or anywhere else that a declared one could be, for `private` and `guarded` say nothing about who extends an entity. One outside a private model has the access of an heir to what it inherits and no other access to the model. What it adds is reached by its own way. It may override what it inherits. Sources are judged by what is declared: no rule is invalid because of such an entity. [D94, D93 (38)]
- **Roles.** Where `Task` is bound to `Job`, or `Job` is its only implementation, a rule about `Task` selects the actions of `Job`, unlisted ones too, and of no other implementation. The issuer, the boundary that the rule names, `at` and lexical places stay those of `Task`: such a grant opens the gate of `Task`, not that of `Job`. An implementation that was not chosen means itself when it says `Task`. The binding has the ID `Task#uses[Job]`, is named among the premises of what was read with it, needs no evidence and cannot be withdrawn. [D79, D98]
- **Creation rules in a state.** `creates self` tests the object that is introduced, with its first facts. `creates Key` tests the objects that are there immediately before. A rule that ties the creator and the newcomer to one `self` is invalid (E3004). A later change does not make a forbidden introduction legal. [D96, provisional]
- **Empty collections.** A rule about a collection without members is valid and does nothing. The gate behind `at` has to lie on the way to the named collection all the same (E3006), and that is said before who may open it. [D97, provisional]
- **`environment`** stands for the external actors as the source of a rule or of a direct inventory of `invokes`, `creates` or `generates`, also behind `except`. `*` includes it; a namespace and `Owner.*` do not. It has no members, no identity and no local access, is no target, and changes no fact directly (E0124). An action that it starts acts as itself: what that action invokes is judged for the action, and a privilege of the environment is not passed on, nor the other way around. [D76]
- **Blocks win** over local access and over every grant. `except` takes a pair out of its own rule and forbids nothing. [answer 16]
- Unknown actions of owner `O` hold `O`'s local access: they count as actions declared by `O`, they match wildcard selectors (`O.*`, `*`) and nothing that names an action. Sealing (`closes action *`) removes them.
- **Who starts a step.** Only an external actor that is admitted to invoke an action, listed or not, starts an outer invocation of it. Local access alone starts nothing. [D61, answer 1]
- Conditional policies (state bodies, `if`) are evaluated immediately before each matching act on the actual actor and arguments. [S]

Warnings about rules prove nothing and change no permission: W3001 (above), W3004 (a grant that names only insiders), W3005 (somebody may change what his own permission depends on; direct changes only), W3006 (an exception that keeps nobody out), W3007 (a grant that opens no gate).

**Inventories** `closed * verb target:` bound *direct* acts matching the header to the union of the rows, for all actors. They grant and revoke nothing. `closed * changes A.~p():` is complete about the actions that directly change an existing tuple of `~p`. A change counts even if it is taken back later in the same step, and setting the value that is there is none. It belongs to the innermost action that makes it: a row for a caller does not cover its helper. A row demands no change, rows add up, and two inventories of one fact intersect. The fact has to be a mutable primitive, and first tuples of a newcomer are no change. An inventory does not depend on `closes action *`. [D73] Declaration seals bound the set of actions or descendants. All are model premises with their own support selectors; `--open-inventories` drops seals and direct inventories and keeps policies and contracts. [D13, D25]

## A5. What an operation can do

An execution of an invocation is a finite sequence of
- **direct changes** of one mutable primitive tuple by the running action (it has to be an action of the owner; within every frame on the call stack and every matching inventory);
- **introductions** of a fresh identity (needs `creates` authority, frames, inventories);
- **effect attempts** (needs `generates` authority, bounds);
- **child invocations** (needs `invokes` authority, bounds), each following its own contract.

Initial rows of a new object `n`: every primitive row whose receiver is `n` is unconstrained; a mutable row with an existing receiver (or a receiver-free mutable row) that mentions `n` is false until it is changed; a stable row on any newly live tuple is unconstrained. [D20]

Frames: `changes nothing`; `changes only loc, …, new(result), new T`. They bound the changes and introductions of the whole synchronous tree, including changes that are taken back. Targets and fixed arguments bind at entry. Several frames intersect. A frame grants nothing and demands nothing: `changes only j.~done()` in an action of somebody else lets it call what `Job` offers, and no more. [S, D74]

A **known** action additionally obeys its contract, in this order [S, D34]:
1. Outcome: `accepts if A` means that it succeeds where `A` is true, and `rejects if R` that it refuses where `R` is true. Each is an implication and says nothing about the rest. Where no clause speaks, **both outcomes are open**; `pass` says nothing. See *Guards* and *Refusals that nobody demands* below. [D81, D82]
2. Required calls (`invokes`, `binds x: invokes`), in dependency order; all independent orders count. `while P` holds at the instant just before the callee enters (`old` there is the caller's entry). Plain: the callee must be bound to accept in that world (its `accepts if` holds), and a callee that may refuse there makes the caller `Conflicted`. `otherwise b`: exactly `b` runs on refusal and must be bound to accept. It begins in the very world that refused the primary, which is the entry that the refusal restored; nobody acts in between, and its `old` is that world [D58]. `fallible`: refusal propagates. Both: backup first, then propagate.
3. Required deliveries (`generates E(x)`, optional `while`), exit guarantees, result cases (`returns … if` cases are selected on entry plus bindings and stay selected if the action changes what they test; `where` speaks of the exit; all matching cases constrain the same result; at least one applies).
4. Bounds on every path, including refusing ones: `invokes only … [among …]` (direct attempts), `generates only`, `never invokes`, `never generates`, `blocks tree …` (whole tree, attempts included), and `invokes P only while E`, `generates P only while E`.

*`while` and `only while`* [D54]: `generates E(x) while P` asks for one delivery at a moment when `P` holds and says nothing about other attempts. `generates E(*) only while P` asks for none and bounds every one: each matching attempt has to happen while `P` holds, whether it succeeds, is refused or is undone later. For `invokes` these are the direct calls of the action, a backup included; for `generates` the attempts in the whole tree beneath it. `P` is read right before the attempt, `old` in it is the entry of the action that has the bound, and the pattern is matched there too. Several bounds intersect. If `P` has no value, the attempt is not admitted.

Refusal restores the entry world, returns nothing and delivers nothing; attempts stay observable. [D34]

An **unknown** action is bound only by authority, inventories, enclosing frames and the model constraints at commit.

*No recursion* [D61]: an action that is running is not entered again beneath itself, not even as optional work. What counts is the declaration that runs, whatever the receiver. A second call after the first has returned is legal, and two distinct unlisted actions of one owner may be on the chain together.

*Abstract actions* [D61]: an abstract action has no body. Its entry stands for implementations that nobody has declared yet. They have the access of an heir to what the abstract type protects (D80), and none to what an abstract model or a model around it protects. Members that the implementation has to supply too are its own. Whether such an implementation may call concrete actions that it could override besides is left open: proofs allow it, and no witness uses it.

*Guards* [D82]: `accepts if` and `rejects if` have equal rank, and the order in the source means nothing. A clause is ready as soon as the answers that it mentions are there; one that mentions none is ready at entry. All that are ready are judged together, inherited ones included, at entry and after each answer. Values are those of the entry. If only rejections hold, the action refuses. If only acceptances hold, it owes a success, and that stays so. If both hold on an input that comes about, the action is `Conflicted`; an acceptance that held earlier and a rejection that becomes ready later count as both.

*Refusals that nobody demands* [D81]: where no acceptance holds, an action may refuse, but not while the answer of a call is outstanding that could still demand something: a `fallible` one, or one whose answer a clause mentions. A call that can never be made is not waited for. An action without `accepts if` can always refuse in the end. So a promise that it cannot keep, or a required call that is forbidden, only means that it never succeeds. That is reported and is no conflict. It is one if a success is owed.

*Overrides* [D81, issue 25]: an override has the clauses of its parent and its own. It may refuse what the parent left open. If it refuses what the parent accepts, or accepts what the parent refuses, both kinds hold and it is `Conflicted`.


Callee outcomes are not the caller's to choose: any outcome the callee's contract allows may occur.

## A6. Effects and occurrences

- `generates E(x)` requires a direct delivery on every success. `generated E(x)` at a boundary is true iff the incoming step delivered a matching payload; false at `s₀` and after a refusal. In `requires` and `ensures` of an action it is true iff that invocation, or a successful call beneath it, delivered a matching payload that no refusal took back; deliveries of its caller or of a sibling do not count. `first` has no meaning in an action, and neither has `generated` in what is judged before the return (E2205). [D53] In a local (entity) claim it counts deliveries made at any synchronous depth beneath an invocation whose receiver is that object, once, excluding sibling work. At model or file scope it counts every delivery in the step. [D26]
- An event variable (`for all event e of E(p…)`) ranges over attempts, including those on refused paths and by any producer. `X before e` / `X after e` read the worlds immediately around the attempt. An attempt observes and changes nothing, so the two are equal; two attempts may see different worlds. [D59]
- A step variable (`for some/all step e of m`) ranges over successful **outer** invocations matching `m`, each part of a composed operation by itself; `before e` / `after e` are its own entry and exit.

## A7. Promises must be keepable

For every known action, every committed entry world, every live typed input and every outcome chosen by others, a legal continuation must exist: refusal where a `rejects if` demands it or, if no `accepts if` holds, where the action chooses it; otherwise a success inside all frames, authority and inventories that meets the contract **and** every model constraint at commit. [D14, D17, D34, D35, D81]

- No such continuation where success is owed, on an input that can actually occur (an admitted start or a world reached by a legal history) → `Conflicted` (reported once). A stuck input found only in a world not shown reachable is inconclusive (`Unsupported`), never `Conflicted`. Goals whose only proof is the absence of successes are `Unsupported`, linked to the conflict.
- An action that never succeeds and never owes a success is consistent; report "no successful invocation".
- An `accepts if` that speaks of no input at all may be a mistake. It passes if the action provably finishes in worlds of any size, and is inconclusive (`L-scope`) if the search only found no such input.
- An action that nobody can invoke, directly or through others, has no input. It is never `Conflicted`; if it could not keep its promises, it is inconclusive.
- The continuation may depend on every fact of the entry and on every answer so far. Whether the actor could find these out is no question of v0.1. [D72]
- A required call that authority forbids on an input where it is owed is `Conflicted`. [D31]

## A8. Behavioral formulas

Free identities are fixed. [D19]
- `always P` / `never P`: every / no reachable committed boundary where the fixed participants are live.
- `reachable P`: some finite legal history from some admitted start reaches such a boundary; depth zero counts. Different participants may need different histories.
- `A invokes B` (formula): every successful invocation matching `A` that no refusal undoes has a successful direct child matching `B`. Negation: some legal success lacks it.
- Action variables range over effective declarations (`in T`, `in self`).
- Behavioral formulas may be combined with `and`, `or`, `!` and ordinary quantifiers. They cannot appear in state membership, guards or anything that generates the behavior they describe. No `~` arises from behavior dependence alone.

## A9. Verdicts

| Verdict | When |
| --- | --- |
| Satisfied | Proved for the unbounded model. Carries support, vacuity notes, assumptions relied on. |
| Violated | A validated countermodel: a replayable history from an admitted start, or (snapshot audit) a violation in every completion of the observations. |
| Conflicted | No admitted start; contradictory constraints; an owed success with no continuation. |
| Unsupported | Anything else: unreached induction counterexample, bound exhausted, solver unknown, missing analysis, dependency on an unestablished claim. Always with a limitation or dependency named. |

---

# Part B — Verification

## B1. Two encodings

**Unbounded (U).** One SMT sort per inheritance family; per world a liveness predicate per concrete type (and one "unknown descendant" class for an unsealed family); primitive relations as predicates, mutable ones indexed by world copy; quantifiers guarded by liveness. `unsat` of a negated obligation is a proof.

**Bounded (B).** `N` identity slots per concrete type (default 3; `--scope`), a Boolean per slot and world for liveness, a Boolean per tuple and world for each relation; quantifiers expanded. Everything is propositional, so `∀∃` questions are quantified Boolean formulas. A model is a concrete world or history; "none found" proves nothing. A search that would not fit into memory is not started, and what depends on it is `Unsupported` (`L-scope`).

Only U yields `Satisfied`. Only B (or complete observations) yields `Violated`.

## B2. Static reach

For each actor `A`, computed from the authority engine, inventories and `A`'s bounds:
- `changes(A)`: mutable primitives `A` may change directly: those that `A`'s owner declares, within the matching inventories.
- `creates(A)`: types `A` may introduce directly.
- `calls(A)`: actions `A` may invoke (admitted, inside `invokes only`, outside `never invokes` and tree blocks). Unknown and external actors: every admitted action.
- `reach(A)`: if `A` has frames, their intersection; otherwise `changes(A) ∪ creates(A) ∪ ⋃ reach(calls(A))` (least fixpoint). Locations are kept as (relation, which positions are pinned to `self`/a parameter/free).

## B3. Persistent goals: joint induction

Constraints `G` split into `G_stable` (marker-free, usable in every world), `G_start` (`if first`), `G_arrive` (`if new(self)` with a one-world body), `G_world` (other one-world constraints, usable only at committed worlds), `G_step` (other two-world constraints).

Candidates are the one-world persistent goals (entity, static, model, file, state-body and singular-`given` goals).

1. **Start exists.** B-search for a world satisfying `G_stable ∧ G_start ∧ G_world`. None within scope and U proves none → `Conflicted`. Constraints that read a singular `given` join once its goal is proved from the others; the question is then asked again with them, and a contradiction found there blocks all goals as well.
2. **Base.** U: `G_stable ∧ G_start ∧ G_world ⊨ I` with `first` true. A B-countermodel at depth 0 is an immediate `Violated`.
3. **Preservation.** Let `J(u)` be the surviving candidates read in an internal world `u` with a set `born` of objects introduced during the current step: per-receiver candidates are required only of receivers not in `born`; inner quantifiers still range over everything live. `J` is preserved by a whole step if it is preserved by every direct act, so each actor `A` is shown **safe** by one of:
   - **(i) Summary** (known actions): `J(u) ∧ G_stable ∧ guards false at u ∧ v ∈ havoc(u, reach(A)) ∧ ensures_A(u, v) ⊨ J(v)`. Introductions inside `reach(A)` add to `born`. Callees are covered because the frame bounds the whole tree.
   - **(ii) Decomposition** (any actor; the only option for unknown and external ones): every single direct change in `changes(A)` (one tuple, any value, inside `A`'s own frame if it has one) preserves `J`; every introduction in `creates(A)` preserves `J` (the newcomer joins `born`, rows per A5); and every action in `calls(A)` is safe. Finite, non-recursive trees make this well-founded.
   - **(iii) Whole operation**: everything that the outside caller may change in total, given `G_world` at both commits, cannot break the goal. The contract of a single action is no premise here, because other acts may come before and after it in the same operation (D57).
   Constraints on committed worlds are tried as candidates too: one that every act keeps may be used inside operations, the others may not.
   At commit: for `x ∈ born`, `J(t) ∧ G_stable ∧ G_arrive[new := born] ∧ G_world(t) ⊨ I(x, t)`.
   The outside caller is an actor like the others, and shown safe by (ii): its direct acts are its creations, and its callees are each known action invocable from outside and each unknown action that somebody may invoke from outside. Any sequence of safe acts is safe, so composed operations need no proof of their own. Other unknown actions count only as callees.
4. **Fixpoint.** Remove any candidate failing base or preservation and repeat until stable. Survivors are `Satisfied`; their support is the union of the cores.
5. **Removed candidates.** B-search for a history from an admitted start, up to `--steps` steps (default 3), ending in a violation. Found → `Violated` with the trace. Else `Unsupported` (`L-induction`), with the failing actor and the unreached counterexample.

**Hypotheses are sliced.** Relations and types that a chain of claims, definitions, contracts or conditional policies links form a *part* of the model. An obligation gets only the constraints, lemmas and candidates of the parts to which its goal and its action belong. This is sound whatever the partition is: hypotheses are only left out, and what follows from fewer follows from all. What an action may change is not sliced, because "nothing else changed" would be an assumption. A family that nobody may introduce has the same members at `u` as at the entry of the step, whoever may introduce members of other families.

**Pairs that cannot matter are not asked.** A goal has a *read footprint*: the relations and the families over which it quantifies, collected through all definitions that it reads. An obligation has a *write footprint*: the relations and populations that it lets change, taken from B2. If the two are disjoint, the goal reads the same at both worlds of the obligation, so it holds after if it held before, and no query is made. The argument needs that both are over-approximations:
- B2 lists everything that an actor may change, itself or through callees. Occurrences of effects are left out of the footprint, because no goal about one world reads them.
- A goal that is not about one world, or that reads an abstract relation which undeclared descendants may realize, has the footprint "everything". So has whatever is not understood.
- Introductions count for the whole family, because a newcomer of any subtype joins the ranges of its ancestors. They count even if no row of an old object changes.
- The guards and promises of the actor are not consulted, so the decision does not depend on them, and withdrawing a policy, seal or frame recomputes B2 first.

The decision is looked up in an index from relations and families to their readers. Debug builds compare it with the scan over all goals.

**Supports.** The premises that bound actors (policies, seals, inventories, frames) are not in unsat cores, because they act through B2. Each is withdrawn, and is needed if the proof fails without it. Many are withdrawn at once, and in halves where that fails. The number of attempts is limited (`SUPPORT_WORK`), never the time, so the result does not depend on the machine. What was not tried is listed as needed, which is always correct and may be more than necessary.

These trials look only at the *slice*: the parts of the model to which the goal and the lemmas of its proof belong. B2 is computed for the places in these parts alone. An actor all of whose own parts are outside is a *stranger*. Its contract mentions nothing in the slice, so all it can do here is to change the places that B2 gives it, to any value. Strangers with the same places therefore share one obligation, which assumes nothing about who acts. This is sound: leaving out the contract and the identity of the actor allows more behavior, and places outside the slice are read by no goal in it. It also finds the same proofs, with one exception: a stranger whose own contract is contradictory breaks nothing, for a reason outside the slice. If a stranger seems to break a goal, that is asked separately, with everything in its parts free to change, and the core of that proof belongs to the support. There is no slice, and the whole model is used, if a goal belongs to no part or has the footprint "everything", or if an action in the slice has calls that it is required to make.

**Queries without an answer.** A proof attempt that takes longer than 250 ms is first asked for a countermodel with three elements per sort: every quantifier is written out over them, and every constant is one of them. A model of that is a model of the original formulas, so the obligation is not established, exactly as if Z3 had said `sat`. It is not a reachable state and is never reported as one. That there is no such model says nothing and is not used. The original query is then asked once more in a new process.

Two-world goals at entity scope (`if new(self)`, `enters`, `leaves`, `old`) are proved for a whole outer operation in one of two ways. Either everything that the outside caller may change in total cannot break the goal (`reach` of all it may do, established invariants and `G_world` at both ends). Or the goal holds at the entry with nothing done and every direct act keeps it, read between that entry and the instant reached; one-world goals and constraints that every act keeps too may be used at the instants, and newcomers are settled at commit. The guarantees of a single action are of use only as far as they hold at every instant at which it may begin. A goal that needs a commit between two permitted acts is not proved, because it is false. Failure → B-search as above. Constraints about commits that a proof uses are named in its support as *assumed transaction boundaries*.

`never P` / `always P` with a one-world or `generated` body are treated as persistent goals (for `generated`: per outer step, from the step's delivery summary).

## B4. Bounded step semantics (exact view)

Used for traces, witnesses and feasibility. A step is one of the following, or one operation of the outside caller made of up to `K` of its invocations together with introductions and attempts of its own. Only its last world is committed:
- outer invocation of a known action `M` with chosen receiver and arguments; refused if a guard holds or a `fallible` refusal propagates; otherwise its exit differs from entry only by: direct writes in `changes(M) ∩ frame`, introductions in `creates(M) ∩ frame`, and the effects of up to `K` child invocations (default 2 beyond the required ones) unrolled with intermediate worlds, nesting depth `D` (default 2). Required calls, bindings, `while`, backups, deliveries, results and exit guarantees are encoded on the unrolled worlds. Children of unknown shape are themselves expanded by the same rule one level down, then cut off (a cut-off child contributes nothing: this under-approximates, which is the safe direction for finding counterexamples and witnesses).
- an unknown-action step of an unsealed owner, if somebody outside may invoke it (A2): any set of direct changes to its owner's facts and of introductions that it is authorized for, plus up to `K` child invocations;
- an introduction or attempt by an external actor. Facts change by invocations only.
Every committed world must satisfy `G`. Attempts and deliveries are recorded per step with their actor, payload, synchronous ancestors and the worlds around them.

No action is entered beneath itself (A5), in the search and in the replay. A backup is entered in the world in which its primary was refused, and the replay accepts nothing between the two. An abstract entry stands for implementations nobody declared; two of them on different objects may be different actions, on one object they are the same. An abstract relation has no rows: no history writes one. What an undeclared implementation might store stays open in U, so a goal that depends on it is not proved, and the report names the relation.

Because the exact view under-approximates behaviors of unknown code, it is never used to prove absence.

## B5. Action goals, refinement, feasibility

- **Action `requires`.** U: `contract summary ⊨ goal` over (entry, observation worlds, exit), first with no entry hypothesis, then with established invariants and `G_world` at a committed entry (reported as "at committed entries"). Failure → B-search for a reachable successful invocation violating it.
- **Required calls in summaries.** Each required call gets an observation world `o` before the callee: equal to the caller's entry on stable relations and on every location outside `reach(caller)`, satisfying its `while`, otherwise free; and a world `o'` after it related to `o` by the callee's summary (refusal: `o' = o`). The caller's exit is related to the last such world by `havoc(reach(caller))`. Callee results are universally quantified within the callee's contract.
- **Backups.** The observation world of a backup is the one of its primary.
- **Deliveries.** `generated` in an action goal is decided from what is certainly delivered on every return (required deliveries, those of required calls, and those that an `ensures` promises) and from what may be delivered beneath it. In histories and in the replay it is read from the deliveries of that very invocation.
- **`only while`.** A proof uses the bounds of an action for its required calls and for its own attempts. Which bound of a *caller* covers an attempt depends on the caller, and proofs about an attempt do not follow callers; such a goal is `Unsupported`. Histories, feasibility and the replay check each attempt against every bound on its call stack.
- **Overrides.** The contract of an override is the conjunction of its parent's and its own, clause by clause, so nothing is checked against the parent apart from feasibility (A5, issue 25).
- **Feasibility.** B: `∀ entry and answers ∃ choice`, where refusing is a choice if no acceptance holds, over entries (`G`, established invariants), inputs and callee outcomes, such that the exit is legal per A5/A7 including `G` at commit. It passes the run, and the report states the scope. The outcomes of a required call are first taken as wide as its contract allows: any change within the reach of its whole tree (B2) that its guarantees permit, whoever makes it. If the action can finish after each of them, it is feasible. Otherwise the callee's own actions are tried alone; an outcome of these is real, one that only the wide reading has shows nothing and leaves the action `Unsupported`. A constraint that cannot be expressed about the step leaves it `Unsupported`, too. A stuck entry found this way is only a candidate: it yields `Conflicted` when it is an admitted start or is reached by a replayed history, or when that is so for one among fewer objects, and `Unsupported` otherwise (the entry hypothesis over-approximates the reachable worlds). Then, if some invariant used at entry is not established, B-search for a reachable stuck input and report it with that invariant.
- **Feasibility for any number of objects.** After the search passed, U tries one kind of way to finish: a list of writes of `true` or `false` to at most three places of the frame, and a result. It is written down as the old world with these places overwritten, which is a definition and assumes nothing. If U proves for an arbitrary committed entry that one of these ways is permitted, keeps every guarantee and result case, and keeps `G`, the action can always finish, and the report says "proved for any number of objects". Actions with required calls, deliveries or a need for new objects are not attempted, nor writes that a singular `given` depends on. A failure shows nothing, and the search stands.
- **No proof rests on the search.** That feasibility passed within a scope is never a premise of `Satisfied`. Where an argument needs that an action can finish (B6, `reachable` for undeclared types), it needs the proof for any number of objects.
- **Actions of abstract entities.** An action is checked for the objects that run it. An entry of an abstract entity stands for undeclared descendants. Where there are none (the family is sealed, or the root selected an implementation), no object runs that entry, and A7 asks nothing of it: declared concrete descendants have entries of their own, with everything they inherit, and these are checked. If there are none of these either, the action can never run. It is then checked as if a descendant were allowed, and a contract that none could keep is reported as inconclusive.
- **Successes.** Whether an action has a successful invocation is a B-search for all of them together: one history shows every action that succeeds in it, at any depth. A found history may be continued from the world in which it ends, and what an action still needs may be brought about one thing at a time, so such a history can have more than `--steps` steps. It counts only after the whole of it has been replayed from its admitted start. No hit shows nothing.
- **Vacuity.** After a `Conflicted` action, goals whose proof may rest on it are re-proved without the promises that make its success impossible, in every minimal way to choose them (guarantees, results, required calls, deliveries), and also without all its guarantees and results; a goal that is not proved in each, or that speaks only of successes the action never has, is `Unsupported`.

## B6. Behavioral queries

- `reachable P` means `!(always !P)` in one implementation of the design and one configuration, and a goal has to hold in all of them [D77]. So one history that the design permits proves nothing: another implementation may refuse, do less or choose differently. `Satisfied` needs one of these:
  - `P` is true at every admitted start (a history of no steps).
  - **A route that every implementation takes.** B-search proposes histories of at most `--steps` steps in which each action owes a success where it is invoked. Then U proves, from an arbitrary world with the facts known so far, that the success is owed, that the action can finish, and that what it promises gives the facts needed for the next step and at last `P`. The facts of a start are those that `G` fixes and that the fixed choice of participants fixes; everything else stays free. Every step is an invocation from outside that is admitted, or a granted act of the environment. Each choice of identities up to renaming and each fixed configuration needs its own route; a value of a stable fact that no route covers leaves the goal `Unsupported` and is named.
  - For identities of undeclared types: `P` is proved of them at every boundary, or up to three actions without parameters or calls lead there, each of which owes a success from any world that the one before leaves and is proved to finish in worlds of any size (B5). Every descendant keeps that.

  The support names what this rests on: the `accepts if` clauses, promises, grants and seals. If a permitted history is found and no route, the goal is `Unsupported` with `L-steps`, and the text says which step may go otherwise. If no history is found, it is `L-bound`. `Violated` is not derived for `reachable`; state the dual, `always !P`, or `never P`, to have it proved. An undeclared action or object is never a step. `for some T(x): reachable …` over a type that may have no objects is `Unsupported`.
- `for some step …` and `witness reach`: B-search; a hit is a witness. `witness reach` shows what one implementation could do, and its answer is no verdict.
- Event goals `for all event e of E(p…): φ`: refuted by a B-history containing an attempt with `¬φ` (an emission by the outside caller has `before e` = the world that its earlier acts in the operation left). Proved in U only when every possible producer is known (authority/inventory) and each producer's summary entails `φ` at the attempt (from its `while`, frames and stable facts).
- `A invokes B`: U-style contract entailment: some required call of `A` (after dispatch and selector unification over all argument tuples matching `A`) matches `B` and cannot be replaced by a backup that does not; plus a B-witness that `A` can succeed, reported separately. `!(A invokes B)`: `A` feasible and no such required call.

## B7. Support, withdrawal, observations

- Each constraint, contract clause, frame, policy rule, inventory and seal is guarded by a selector; proofs record their unsat core. `--without`, `checks … without`, `--no-assumptions` (for what only forbids, see A3), `--open-inventories` recompute with selectors off (the static reach of B2 is recomputed when a policy, inventory or seal is dropped).
- `--world f.json`: named instances per concrete type; `true`/`false` rows per primitive relation; `coverage: partial|complete` per population and relation (default partial). Encoded in U/B as facts; complete coverage closes the population or relation. Verdicts: `Violated` iff the goal is false in every completion (U proof of the negation); `Satisfied` iff true in every completion; else `Unsupported` naming the uncovered relation or population. Start and step guards: reported "not applicable".
- `--start f.json`: the same facts constrain `s₀`; everything else as in B3–B6.
