<a id="top"></a>

> This is the specification as Markdown, made from [`pudding-specification.html`](pudding-specification.html) by `tools/spec_to_markdown.py` so that it can be read on GitHub. The HTML has the navigation, the themes and the examples as downloads.

Version 0.1 · Draft · Target design

# Pudding language specification

What can an architecture guarantee when much of its behavior is still unknown?

Pudding lets you describe a system in terms of the worlds it can occupy, the actions it permits and the evidence connecting those claims to a real deployment. A single overlooked route to a bad outcome can defeat a design. The language makes that route something you can ask for.

Normative language and verification contract · [Grammar](#language) · [Command reference](#results) · [Conformance cases](#acceptance)

## Contents

1. [Intent and background](#intent)
2. [Design principles](#principles)
3. [Worlds and observations](#worlds)
4. [Files and models](#composition)
5. [Types and refinement](#types)
6. [Attributes and claims](#facts)
7. [Starts and new objects](#arrival)
8. [Named states](#states)
9. [Access and authority](#authority)
10. [Inventories and bounds](#bounds)
11. [Actions and results](#contracts)
12. [Changes and introduction](#frames)
13. [Calls and refusal](#calls)
14. [Protocols and effects](#behavior)
15. [Time and reachability](#traces)
16. [Worked comparison](#migration)
17. [Verification contract](#proof)
18. [Evidence and assumptions](#evidence)
19. [Grammar and layout](#language)
20. [Command reference](#results)
21. [Conformance cases](#acceptance)

<a id="intent"></a>

## What must survive a change?

Pudding grew out of a governance problem. An architect records a decision, a team implements it, and later changes make the original reasoning hard to reconstruct. A code review can show that a check exists. The architectural question is whether every route to a sensitive action goes through an effective check, even after delegation, retries and revocation.

An **intent model** states obligations. An **implementation model** supplies representations, authority and contracts. **Evidence** connects those declarations to a particular system. A theorem covers every behavior allowed by the selected model under its stated premises. Its applicability to a deployment depends on that last connection.

| Question                             | What to model                                                          | A revealing counterexample                                          |
|--------------------------------------|------------------------------------------------------------------------|---------------------------------------------------------------------|
| Does a job have one owner?           | A snapshot of identities and relationships                             | A record with two different owners                                  |
| Can an agent write without approval? | The actor and file at each write attempt                               | Approval was revoked after the initial check                        |
| Is a retry safe?                     | The request, both outcomes and the returned job                        | Two replicas each accepted the same request                         |
| Did a migration preserve service?    | The correspondence between inventories and the permitted rollout steps | Both endpoints are valid but one intermediate route has no listener |

```python
entity Principal:
    pass

entity Job:
    attribute ~ownedBy(self, p: Principal) := opaque "Current assignment"

    requires ~oneOwner :=
        for some unique Principal(p): self.~ownedBy(p)
```

`intent.pudding` · A complete inventory question. A job with two owners is representable and violates the goal. A world with no jobs passes vacuously.

Read `~` as “depends on a world.” Each job has a relationship to every principal. `opaque` leaves its truth to the observation or implementation. The goal demands exactly one true match. To also demand a job, add a model-level `requires ~populated := some Job`. A claim inside Job alone cannot detect the absence of every job.

### A running example

```python
entity Queue:
    attribute ~empty(self) := opaque "No elements"
    attribute ~full(self) := opaque "No room"

    ensures ~start := (self.~empty() and !self.~full()) if first
        :: assumption "Every queue starts empty with room available."
    requires ~consistent := !(self.~empty() and self.~full())

    closed * changes Queue.~empty():
        Queue.push changes Queue.~empty()
        Queue.pop changes Queue.~empty()
    closed * changes Queue.~full():
        Queue.push changes Queue.~full()
        Queue.pop changes Queue.~full()

    action push():
        rejects if self.~full()
        accepts if !self.~full()
        changes only self.~empty(), self.~full()
        ensures !self.~empty()

    action pop():
        rejects if self.~empty()
        accepts if !self.~empty()
        changes only self.~empty(), self.~full()
        ensures !self.~full()

ensures ~seed := some Queue if first
    :: assumption "At least one queue exists when observation starts."
blocks * creates Queue
```

`queue.pudding` · At least one queue exists. Each starts empty with room available. The root excludes births so the example isolates the two update rules.

![Queue flags and admissible next states](figures/queue.svg)

Push rules out empty. Pop rules out full. Refusal preserves the entry world. Both operations may leave a queue in the middle.

The base and both updates exclude a conflict. The [change inventories](#bounds) limit direct changes to push and pop. Their frames protect other queues. A helper can call push without becoming another direct source. Remove the push guarantee and it can set both flags. FIFO order needs distinguishable occurrences and a relation between arrival and removal.

<a id="principles"></a>

## Reason with incomplete descriptions

**Pudding should reason about the limits of what is possible without requiring a complete description of what exists.**

- **Start with worlds.** Give an inventory meaning without inventing a history. Add actions when origin, authority or intermediate behavior matters.
- **Keep meaning distinct from knowledge.** A definition can be exact while its inputs remain unknown. Omitted facts stay open. An explicit omission bound must say what it covers.
- **Make bad data expressible.** Retain identities, multiplicity and missing observations until the relevant checks are complete. Ask which two realities would look identical to the model.
- **Let the declaration set the context.** At the same observation, combine all applicable guarantees and established facts. An `ensures` constrains the outcome. A `requires` asks for a proof.
- **Check the right moment.** Align actor, arguments and observation time. A successful exit can conceal an unsafe intermediate action.
- **Constrain authority at the resource first.** Prefer a rule that survives an unrelated extension. Use targeted exclusions, upper bounds and finally complete inventories where the proof needs them.
- **Make internal restrictions explicit.** A protected declaration trusts its enclosing entity or model by default. Use `blocks` to limit local actors, including unlisted actions.
- **Keep promises feasible.** Check that the model can start and every obligated input has a continuation. Preserve the difference between one witness and all behaviors.
- **Describe facts without prescribing retrieval.** A formula can describe a private service’s state. Naming the state gives nobody permission to invoke the service. Check each specified interaction separately.
- **Explain support and failure.** A proof should identify the facts it used. A changed dependency must trigger revalidation or visibly withdraw support. A conservative review request is preferable to a missed violation.

This edition defines the target language, verification judgments and observable tool behavior. Examples are independent files unless explicitly paired. A well-formed model can intentionally fail verification. The [grammar](#language) and contextual rules apply together. `B if A` means A implies B. The small reference examples use `pass` for an otherwise empty body. Explanations and diagrams illustrate those rules.

<a id="worlds"></a>

## Choose the observation that answers the question

A world assigns each ordinary concrete type T a live population Lₜ within its identity domain, and each primitive relation a truth value on live tuples. A snapshot records some or all of one world. A named state classifies a world for a particular tuple. Each possible world is two-valued. Incomplete information admits multiple worlds. A solver's choice in one of them supplies a candidate, never a missing observation.

``` grammar
inventory        world s
comparison       world s ─── identity correspondence ─── world t
history          s₀ ─── e₁ ──▶ s₁ ─── e₂ ──▶ s₂
                        ├─ direct actor, arguments and outcome
                        ├─ nested calls, changes and introductions
                        └─ effect occurrences with observation points
```

An **action** specifies behavior, including any result, refusal, interactions and effects. An **invocation** is an attempt to perform it. The resulting transition can preserve every fact. A committed step has one outer invocation or one external operation. Its finite, sequential tree orders actual events. Each child's exit feeds the next observation, allowing intervening authorized work. A history links adjacent committed worlds by equality. Independent inventories need no step between them. To compare unrelated populations, represent both in one model with explicit correspondence edges.

A named or unlisted action can start a step only when an external actor may invoke it on the actual target and inputs at entry. Check nested invocations under their actual callers. Internal authority alone supplies no trigger. Model an autonomous job with an admitted entry route. Report when a proof relies on the absence of such a route.

An unlisted action of an unsealed owner can perform a finite sequence of authorized actions and calls in one invocation. Recheck each action in its actual context. Each callee keeps its own contract, authority and frame. If the unlisted action is itself nested, its return also stays inside the outer step. A search cutoff supplies no limit on what the action may do.

**External operations may combine actions.** Unless independent commits are established, one external actor may perform a finite sequence of permitted actions in one step. Check authorization and applicable constraints at each action in order. A first call may revoke permission for a second. Never pool different actors’ privileges. Calls use the callee’s authority and contract. Preserve any independently established commit between operations.

For example, an external actor permitted to call enableA and enableB may take both flags from off to on in one commit. An action seal excludes unlisted actions of that owner. Individual frames constrain each call without forcing an intervening commit.

Account for external causes through admitted operations, including possible unlisted actions of open owners. Omitting a change inventory introduces no independent change. An external actor may use admitted interfaces and introduce objects subject to policy. It cannot directly change another owner’s existing facts. Include power loss, maintenance and other relevant outside changes when justifying the model boundary. Model queued work with a durable message and a later step. No implicit scheduler, concurrent interruption or failure recovery spans steps.

### Populations and raw data

Different concrete ordinary types have disjoint identities. A role and its selected realization denote the same objects. A value of a compatible subtype may supply an ancestor parameter. Variables may alias. Equality is substitutive identity. There is no null, deletion or identity reuse. Use a relationship to represent logical retirement. An ordinary relationship with an absent endpoint is false. Inputs must be live on entry and a successful object result live on exit.

Ordinary domains may be empty. Universal quantification over an empty domain is true and existence false. There is no implicit population bound. Model duplicates as occurrences before projecting to a set of tuples. Two copies of the same owner edge collapse to one edge. To detect duplicates or an invalid identifier alongside a valid one, keep each input token as an entity, require successful decoding per token and verify both directions of the projection.

A missing edge in an incomplete export is unknown. Establish row and column coverage, stable identity correspondence and compatible observation times before treating absence as false. Validate a raw inventory against the specification without using the desired properties to discard bad rows.

**Observation coverage.** In a JSON observation, `coverage` defaults to `partial` independently for each population and primitive relation. Listed facts hold in the observed world. With partial coverage, omission alone supplies no information. With `complete` coverage, apply these rules at that world only.

| Export      | Meaning of complete coverage                                                                                                                                                                                                                    |
|-------------|-------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `entities`  | Each listed `instances` ID has exactly the named concrete type. No more instances of that exact type exist. No live object has an undeclared subtype whose closest declared ancestor is this type. Each declared subtype has separate coverage. |
| `relations` | The `true` tuples are exhaustive over all live arguments, including any unobserved objects. Every other tuple is false. Explicit `false` rows must agree.                                                                                       |

For example, complete `Job` coverage can coexist with an unknown number of separately declared `BatchJob` instances. Quantifying over Job still includes those instances. If `Job.ownedBy` is complete, an unlisted job would have no owner. This possibility alone cannot establish that an ownerless job exists.

**Contradictory observations.** When valid data contradicts an applicable guarantee, fail consistency and acceptance. Report the conflicting guarantee as `Conflicted`. Keep the data and recheck goals without that support. For example, an observed unlit lamp contradicts a promise that every lamp is lit and independently establishes `Violated` for a requirement that every lamp be lit. Preserve independent proofs. If a partial export leaves the lamp’s status unknown, the compatible promise remains available. Report it as a proof dependency.

<a id="composition"></a>

## How a design becomes active

An analysis selects one file, a directory with `main.pudding` or a named model under that entry. The entry directory is the module root. Map `imports store.ledger` to `store/ledger.pudding` beneath it. Resolve canonical files once, collect declarations before bodies and reject path escapes, ambiguity and name collisions. Cycles of names are harmless. Inclusion cycles and cyclic definitions are errors.

```python
private model Operations:
    permits Reports invokes self

    guarded model Billing:
        entity Ledger:
            action summary():
                changes nothing

            private action erase():
                pass

model Reports:
    permits self invokes Operations.Billing

model Preview:
    permits self invokes Operations.Billing
```

`services.pudding` · Save as services.pudding beside the following entry file. Reports can reach summary. Preview lacks access through Operations. Broad grants exclude the private erase gate and report W3001.

```python
imports services as svc

model Production:
    includes svc.Operations
    includes svc.Reports
```

`production.pudding` · Select Production. Preview is visible by name but contributes no grant. Including Preview would still leave the private Operations gate closed to it.

| Form                        | Binding and activation                                                                                                                                               |
|-----------------------------|----------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `imports services`          | Bind the namespace. Qualify names as `services.Reports`. No policy activates.                                                                                        |
| `imports services as svc`   | Bind only the alias. Resolve access on the original declaration.                                                                                                     |
| `imports services as *`     | Bind the module's directly declared names individually without re-export. Reject collisions even if unused. A namespace wildcard needs a separate namespace binding. |
| `includes svc.Reports`      | Activate the model, lexical children and transitive inclusions once. Preserve their lexical owners. Inclusion alone brings no unqualified names or privileges.       |
| `uses Account as Principal` | Bind a compatible realization throughout this scope, descendants, inherited contracts and included configurations. No rebinding below it.                            |

A selected file activates its direct declarations including nested models. Selecting a design with `--model M` activates M’s subtree and transitive inclusions, retaining the path and policies of its lexical containers. Other reusable groups need explicit inclusion. Require all executable and logical references to resolve to active declarations or declared external interfaces. A policy pattern alone may refer to an inactive participant. Report dormant patterns. Check policy issuer eligibility per active pair and recheck on activation. Dormancy never excuses a malformed declaration or an unresolved name. Imported private names can be linked and inspected without authorizing any action.

A model groups models, entities, effects, actions, relations, claims and policy. File-level policies belong to the selected file root. Importing a name never activates the source file’s root policies. It has no implicit object. File scope has no `self`. Model actions and attributes are receiver-free. A model reference qualifies them by declaration name. Inside the model an unqualified local name suffices. A policy's `self` denotes its lexical subject. Never infer ownership from a filename.

Every route to the same included model must supply the same effective substitutions for the roles it consumes. Report conflicting routes. The review record includes selected root, canonical declarations, revisions, substitutions, policies, environment and expanded wildcard matches. Merely placing another file in the directory changes none of these.

<a id="types"></a>

## Bind roles before checking claims

An ordinary entity has at most one parent. Inheritance is acyclic. A concrete entity must realize every abstract slot with the same types, argument order, mutability, applicable action access and receiver scope after substitution. Resolve partner roles simultaneously, including mutually referring signatures. Inherited clauses interpret the parent role as the selected descendant. Concrete and opaque predicates cannot be redefined. A concrete realization may supply an opaque predicate and still owe its properties.

```python
abstract entity Principal:
    abstract attribute ~owns(self, j: Job)

abstract entity Job:
    abstract attribute ~ownerIs(self, p: Principal)
    requires ~owned := for some unique Principal(p): self.~ownerIs(p)
    given ~owner: some unique Principal(p) where self.~ownerIs(p)

entity Account(Principal):
    attribute ~owns(self, j: Job) := j.~ownerIs(self)

entity StoredJob(Job):
    uses Account as Principal
    attribute ~ownerIs(self, p: Principal) := opaque "Owner edge"

    action transfer(target: Principal):
        accepts if true
        changes only self.~ownerIs(*)
        ensures for all Principal(p): self.~ownerIs(p) = (p = target)
        requires target.~owns(self)

requires implementation Job
uses StoredJob as Job
```

`roles.pudding` · The abstract design requests a live relationship with one owner per job whenever a job exists. The implementation commits to an exact replacement. A malformed start still needs checking.

`uses C as R` explicitly binds the abstract role R to C in the enclosing scope. It can stand alone. In the example, the file binds Job to StoredJob throughout, while StoredJob binds Principal to Account locally. A binding creates no objects and supplies no action seal.

`requires implementation R` demands a concrete binding without naming one. Honor an existing binding. Otherwise infer the unique compatible choice when unambiguous. Report an error if none exists or several remain. Resolve an ambiguity with `uses C as R`. An abstract model is a group of required declarations. A model binding must realize its qualified slots with matching signatures and inherited obligations. Reject incomplete selections, role cycles without a concrete solution and inconsistent shared choices. An abstract interface may be inspected before selection but cannot yield an unconditional implementation check.

Within the scope of an explicit or inferred binding, an ordinary role ranges over the chosen implementation. Exclude unknown alternative implementations from that role. For example, `uses Disk as Storage` lets a claim about every Storage rely on Disk’s contract. There may be zero or many disks. An unbound family elsewhere remains open unless sealed. Run different selections separately. A type selector in a policy still covers every applicable descendant in the active root. Checking two alternatives separately cannot certify a deployment containing both as a union.

### Who can extend an entity?

In this version, an entity may extend any compatible, in-scope parent unless the parent is `final` or a family restriction excludes the extension. `private` and `guarded` govern operations. They impose no additional condition on declaring a subclass, even across a model boundary. Check unlisted descendants wherever a declared descendant would be legal, including outside the parent’s model. An unlisted action of the parent itself still belongs to the parent.

```python
private model Bank:
    final entity Account:
        attribute ~locked(self) := opaque "Locked"
        ensures ~start := self.~locked() if (first or new(self))
        requires ~staysLocked := self.~locked()

    ensures ~present := some Account if first
```

`bank.pudding` · The bank admits no external operations. Finality rules out a public subclass that could add a way to unlock its own accounts.

Remove `final` and a public `entity PartnerAccount(Bank.Account)` outside Bank could add an action that unlocks an existing PartnerAccount. With `changes only self.~locked()`, the action can change its inherited fact on that receiver alone. Invoking an inherited action declared inside Bank still requires admission through Bank. Check one consistent placement, dispatch and set of grants throughout a witness.

`final entity Account` forbids every child, including abstract children and children in the same model. Naming a final parent is a source error. A final entity can itself extend a nonfinal parent, override inherited actions and implement an abstract role. Its own actions and ordinary population remain open unless separately constrained. Use `closes entity *(Account)` to inventory a family that may already have descendants. A final leaf leaves its siblings open.

### Can the abstract design be implemented?

A full check automatically tests each active abstract entity for **realizability**, including those with selected implementations. One consistent completion must meet all inherited guarantees and prove all requirements together for every input and environment choice admitted by the interface. Preserve the interface’s premises, authority, required uses and acceptance policy. Complete interdependent roles jointly. Require a possible live receiver for an instance design or a concrete participant for a finite role. Check static obligations independently. For realizability, evaluate behavioral requirements in the candidate completion. For verification of an open design, check every admitted completion.

Reuse a verified, non-vacuous implementation as a witness when its proof covers that whole scope. Report its dependencies. A failed candidate leaves other completions possible. Check each actual implementation separately. A hypothetical completion neither extends the deployed family nor satisfies an explicit implementation binding.

For example, a sealed abstract Job with no descendants has no live receiver. If advance must succeed, `changes nothing` and `ensures self.~done() = !old(self.~done())` on a primitive flag rule out every usable completion. Report the impossible design separately from operational conflicts. A failed search for a completion is inconclusive unless impossibility is proved.

### Closed values and participants

```python
abstract finite entity Server:
    abstract static attribute publicFacing()

finite entity Web(Server):
    static attribute publicFacing() := true

finite entity Database(Server):
    static attribute publicFacing() := false

closes entity *(Server)
requires exposed := for some Server(s): s.publicFacing()
```

`deployment.pudding` · Finite participants stand for architectural components. The existential holds for Web. A concrete finite participant has no runtime instances.

A `finite entity` has static facts and bindings only. Each concrete participant denotes itself. An abstract finite family ranges over all its distinct concrete participants together. Resolve member reads on each participant separately. Enumerate only with justified closure. Closing an ordinary family restricts implementations and leaves population sizes open.

`Bool` contains `true` and `false`. A `closed enum Decision: Allow, Deny` has exactly those distinct qualified values, no runtime population or members. Enum lists are nonempty. A type may also be `Set[T]` for an element type T. No nested sets, implicit subtyping across unrelated types, nulls, primitive numbers or runtime strings. Express labels and business equivalence as relationships on identities.

<a id="facts"></a>

## What follows from what?

| Form                                   | Meaning                                                                                                                                                                             |
|----------------------------------------|-------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `abstract attribute ~ready(self)`      | A deferred interpretation on an abstract owner. The marker is part of the signature.                                                                                                |
| `attribute ~ready(self) := opaque "…"` | An independent observation. Its explanation supplies no axiom. Two reads on the same tuple in one world agree.                                                                      |
| `attribute ~ready(self) := P`          | Exact equivalence on live tuples. Recompute the view from its dependencies.                                                                                                         |
| `requires ~safe := P`                  | A goal. Prove P independently. A name identifies the obligation without making it a premise.                                                                                        |
| `ensures ~safe := P`                   | A constraint on the worlds or outcomes admitted at this scope. Clients may rely on it in model proofs. Check consistency, feasibility and implementation correspondence separately. |
| `:: assumption "reason"`               | Attach to a claim to record external reliance. The annotation leaves the formula and its scope unchanged.                                                                           |

Modifiers precede `attribute`. When both apply, write `abstract static attribute`. Instance attributes take explicit `self` first. Other instance members and named claims receive the object implicitly. Check each local claim for each live receiver even if its body omits `self`. A `static` declaration has no implicit object and applies even to an empty population. Qualify its use by type. In a static formula `for all self: P` binds the enclosing ordinary type's live receivers. No file-level object is implied.

Opaque attributes may be local or static, stable or mutable. A stable primitive keeps its value on existing tuples. Newly live tuples acquire values of their own. Unspecified values remain unconstrained. An implementation must satisfy the claimed properties for every allowed interpretation.

```python
entity Warehouse:
    attribute sealed(self) := opaque "Seal at registration"
    attribute ~stocked(self) := opaque "Goods present"
    static attribute ~paused() := opaque "Fleet pause"
    attribute ~ready(self) := self.sealed() and self.~stocked()

    requires static ~coverage :=
        (for some Warehouse(w): w.~ready()) if !Warehouse.~paused()
```

`inventory.pudding` · The seal is stable. The current stock and the population of warehouses can change independently of that seal.

### Structural time checking

The checker computes **free state dependence** and **behavior dependence** independently, before simplification and after role selection. Reject a missing or extra `~`. A declaration or reference to a mutable attribute, state, claim or view carries its marker. Action names, effect names, parameters and call bindings carry none. A parameter identity remains fixed even if its attributes change.

| Expression                                     | Free state dependence                                                                                                                                          |
|------------------------------------------------|----------------------------------------------------------------------------------------------------------------------------------------------------------------|
| Fixed live arguments, literals, stable reads   | None. Independent and abstract relations choose their declared stability.                                                                                      |
| Application, equality, membership, connectives | Union of receiver, arguments and operation dependencies. The member name itself retains its declared marker.                                                   |
| Quantifier, collection or witness              | Include the body, filter and changing domain. An ordinary population contributes dependence even with a constant test. A fixed enum or finite family does not. |
| `old`, `enters`, `leaves`                      | Retain dependence. A crossing requires a changing predicate. `new` and `first` introduce boundary dependence.                                                  |
| `generated E(x)`                               | Depends on the current delivery context and its arguments. The effect name carries no marker.                                                                  |
| `always`, `never`, `reachable`                 | Bind the enclosed observation. The resulting claim describes behavior.                                                                                         |
| `before e`, `after e`                          | Bind the enclosed reads to the named occurrence. Anchor every changing read in a step or event body.                                                           |
| Action selectors and relational `invokes`      | Behavioral for fixed selectors. Free reads used to select an identity still contribute dependence.                                                             |

The declaration `attribute ~canClose(self) := reachable self.~closedNow()` has one marker too many on the left. The right side binds time. The expression `old(self.~closedNow())` still depends on an entry world. Behavior dependence propagates through aliases and specialization. Allow behavioral expressions in `requires` and attribute definitions. Reject them in `ensures` at every scope, `given` selections, state membership, action guards, return rules and other clauses that determine the behavior under examination. Apply the restriction through aliases. A required call or delivery is an ordinary contract clause. It remains legal. Check for definitional cycles across views, substitutions and states.

### Quantifiers, witnesses and sets

∃! x. P(x) ≡ ∃x. P(x) ∧ ∀y. (P(y) ⇒ y = x)

Keep outer variables fixed. A unique owner per job permits many jobs for one owner. A bijection needs uniqueness and existence in both directions. `some Job` abbreviates a nonempty live population. `empty` as a standalone population condition means zero live ordinary objects across the selected root. Neither creates anything.

**Facts and actions.** A resolved attribute denotes a relationship in the selected model, even through a private entity. Names still obey qualification, activation, types and binding scope. Attributes have no access modifiers. A formula in a goal, promise, guard, selector or definition specifies no runtime lookup. Specifying exactly which jobs appear on screen needs no enumeration API. Establish how code produces that display by refinement or evidence.

A `given` abbreviates its selection within its enclosing entity or model and nested scopes. It has no gate. For example, `invokes self.~owner.tell()` needs a justified unique owner and an admitted call to that exact person. Expanding the selection leaves both obligations unchanged. To specify a particular lookup, require that call too. Treat disclosure as a separate claim about results, interactions or effects.

A singular `given` demands exactly one match at every world and live receiver in its declared scope. Prove that obligation without using the binding or dependent goals. A read such as `j.~owner` takes no parentheses. A set view `given ~stock: all Ticket(t) where t.~paid()` denotes every match, reevaluated at the selected world. Inputs of set type retain their entry membership. Equality of sets is extensional. No ordering, multiplicity or implicit counting is available.

```python
entity Ticket:
    attribute ~paid(self) := opaque "Payment settled"

entity BoxOffice:
    closed action *:
        action admit(batch: Set[Ticket]) returns Set[Ticket]:
            accepts if true
            changes nothing
            returns all Ticket(t) where batch contains t and t.~paid()
            requires for all Ticket(t):
                (result contains t) = ((batch contains t) and t.~paid())
```

`batch.pudding` · Exact filtering. An empty reply is legal precisely when no ticket in the batch is paid.

<a id="arrival"></a>

## A history may begin in the middle of a deployment

```python
model Fleet:
    ensures ~seed := some Server if first
        :: assumption "At least one server exists when observation starts."
    requires ~available := (for some Server(s): s.~online()) if first

    entity Server:
        attribute ~online(self) := opaque "Accepting traffic"
        attribute ~ready(self) := opaque "Dependencies available"

        requires ~coldArrival := !self.~online() if new(self)

        static action initialize() returns Server:
            accepts if true
            changes only new(result)
            ensures new(result)
            ensures result.~ready() and !result.~online()

        static action restore(s: Server) returns Server:
            accepts if true
            changes only new(result)
            ensures result = s or new(result)
            ensures !result.~online() if new(result)

        action start():
            rejects if !self.~ready()
            accepts if self.~ready()
            changes only self.~online()
            ensures self.~online()
```

`startup.pudding` · The seed requires a server to exist. Availability remains a separate goal that fails if every server is offline at the start.

new(x) at (s,t) ⇔ x ∈ Live(t) ∧ x ∉ Live(s)

| Context               | `first`     | `new(x)`                                                    |
|-----------------------|-------------|-------------------------------------------------------------|
| Start                 | True        | False, including for objects already present                |
| Later committed world | False       | Compare with the preceding committed world                  |
| Successful invocation | Unavailable | Compare this invocation's entry and exit                    |
| Standalone inventory  | Unavailable | Unavailable without an explicit pair and aligned identities |

Reject `first` in action clauses, including indirect uses. It denotes the initial committed world. To specify a first invocation, model whether the operation has already happened.

At root, model and entity scope, conjoin start constraints, check joint satisfiability and validate supplied starts. In their absence any world consistent with the remaining constraints is possible. `ensures ~seed := empty if first` demands an empty start. A `requires` clause guarded by `first` checks every admitted start. A local start rule cannot force receivers to exist.

Check a persistent claim at the start and after each committed outer action. A conditional arrival guarantee covers every introduction, including delegated and environmental ones. `if (first or new(self))` covers each receiver's first live boundary. Restarting a server triggers neither guard. A helper may return a cold server and its caller may start it before committing. That satisfies the helper but violates the outer arrival goal.

Use ordinary `static action` contracts to represent source constructors, factories, validation or caching. Give overloaded entry points distinct names and bind each to the relevant source signature. An initializer on an allocated receiver cannot establish its own freshness. A result type alone admits reuse. `ensures P if new(result)` allows a cached result without requiring P on it. `ensures new(result)` forces introduction on success. No implicit constructor runs.

Use `new` on an ordinary identity live at the later boundary. Reject it in entry guards and inside `old`. Flag `new(self)` in an instance postcondition as always false. A difference in a partial export cannot establish creation. Identity correspondence and coverage are separate obligations.

<a id="states"></a>

## Recognize a situation before judging it

A named state is a Boolean relationship with a body of conditional obligations. Membership is determined in one world. A state can represent a concept with no corresponding class, variable or action in the system.

```python
entity File:
    attribute ~streamOpen(self) := opaque "Stream is open"

effect WriteAttempt(actor: Agent, file: File)

entity Agent:
    attribute ~hasOpenWriter(self, f: File) := opaque "Writer held"
    attribute ~approved(self, f: File) := opaque "Current approval"

    state ~Writing(self, f: File) where self.~hasOpenWriter(f):
        requires self.~approved(f)
        ensures f.~streamOpen()

requires authorizedWrites :=
    for all event e of WriteAttempt(a, f):
        (a.~Writing(f) and a.~approved(f)) before e
```

`writing.pudding` · An unauthorized open writer still counts as Writing. Putting approval into the header would hide the violation. The last goal also catches attempts that bypass the writer flag.

| Header                                    | Interpretation                                                                                                                                   |
|-------------------------------------------|--------------------------------------------------------------------------------------------------------------------------------------------------|
| `state ~Writing(self, f: File) where P:`  | Derived membership holds **if and only if** P. One expression combines conditions with ordinary logic. Change the inputs to change membership.   |
| `state ~Quarantined(self):`               | Independent membership is a primitive relationship. It is unknown until constrained. Apply ordinary stability, change inventory and frame rules. |
| `abstract state ~Writing(self, f: File):` | Defer membership to a concrete provider. It supplies an independent or derived relation with the same signature and all inherited obligations.   |

At each checked world, for every live tuple, expand `requires P` to the goal `member ⇒ P` and `ensures P` to the corresponding provider guarantee. Both refer to the same observation and tuple, on entry and on continued membership. No action follows from a clause. A state has no caller, result or rejection. Use `pass` for an empty body.

All active states and their enclosing entity apply together. A policy inside a state has the entity that declared it as issuer. The state adds a membership condition and has no independent authority or gate. It can conditionally grant access to that entity’s private members. An action body cannot issue such grants. Check membership immediately before **each** matching operation on existing objects. For a policy about the object being introduced, use its [initial facts at creation](#authority). A matching block wins. A conditional permit leaves other grants and local access intact. To demand exclusive phases, prove coverage and pairwise exclusion. A state declaration by itself says nothing about existence or reachability.

For example, inside Door’s `state ~Trusted(self, r: Robot):`, the rule `permits r.* invokes self.unlock` admits actions of that robot at the private unlock gate of that door while the pair is trusted. Losing trust removes this grant for future calls. Naming trust in a formula grants no permission to unlock.

Keep `first`, `new`, `old`, crossings, event observations and temporal tests out of `where`, including through indirect dependencies. The same world can be the exit of two invocations that disagree about freshness. An unrelated step ends freshness without changing the receiver. Model a lasting phase through a current predicate or independent membership with known change sources. A history may justify that representation.

### Membership and transitions can coexist

```python
model Network:
    action send():
        pass

entity Agent:
    attribute ~flagged(self) := opaque "Active flag"

    state ~Quarantined(self):
        blocks self invokes Network.*

    state ~AwaitingRelease(self) where self.~Quarantined() and !self.~flagged():
        pass

    ensures ~cleanStart :=
        (!self.~flagged() and !self.~Quarantined()) if (first or new(self))
    requires ~containment := self.~Quarantined() if self.~flagged()

    closed * changes Agent.~Quarantined():
        Agent.flag changes Agent.~Quarantined()
        Agent.release changes Agent.~Quarantined()
    closed * changes Agent.~flagged():
        Agent.flag changes Agent.~flagged()
        Agent.clearFlag changes Agent.~flagged()

    action flag():
        accepts if true
        changes only self.~flagged(), self.~Quarantined()
        ensures self.~flagged()
        ensures self.~Quarantined()

    action clearFlag():
        accepts if true
        changes only self.~flagged()
        ensures !self.~flagged()

    action release():
        rejects if !self.~AwaitingRelease()
        accepts if self.~AwaitingRelease()
        changes only self.~Quarantined()
        ensures leaves(self.~Quarantined())
```

`quarantine.pudding` · Clearing a flag retains isolation. It can enter AwaitingRelease by changing its inputs. Equating quarantine with the flag would make that operation impossible.

![A flag, a review and a release](figures/quarantine.svg)

One path through the three reachable configurations of these two bits from a clean start. A repeated flag need not cross a boundary. Check implementation support for the clean start and all introductions separately.

**One operation or two?** Start with a flagged, quarantined agent. An unlisted Agent action may call `clearFlag()` and then `release()`. The change inventories still hold because the named actions directly change the facts. Compare the entity goal `requires ~licensed := old(self.~AwaitingRelease()) if leaves(self.~Quarantined())` under two schedules.

| Schedule                       | What the goal observes                                                                                             |
|--------------------------------|--------------------------------------------------------------------------------------------------------------------|
| Two outer calls                | Clearing commits AwaitingRelease. Departure starts there, so the goal holds on both steps.                         |
| One outer call containing both | Departure starts in the flagged world. The entity goal fails even though release itself starts in AwaitingRelease. |

A goal inside release uses its own entry for `old`. A justified `closes action *` on Agent removes unlisted Agent actions. Check other possible callers and unlisted work within declared actions separately.

| Formula     | Meaning across the selected pair     |
|-------------|--------------------------------------|
| `P`         | P at exit. It may already have held. |
| `enters(P)` | `!old(P) and P`                      |
| `leaves(P)` | `old(P) and !P`                      |

Use the operators on mutable, single-world predicates, including ordinary attributes. Entity transition clauses compare consecutive committed worlds, including environmental steps. Action clauses compare entry with successful exit. Check crossings only for the same participants live at both ends. At the initial world `new(x)`, `enters(P)` and `leaves(P)` all evaluate to false. An already online server has no observed transition to online. At a later birth `new(x)` holds for the newcomer, but neither crossing holds for it. Use the arrival rule instead. For quantified participants that might be new, guard the comparison explicitly or restrict the domain to survivors.

`requires ~source := old(self.~Queued()) if enters(self.~Running())` checks every way of entering Running. `ensures enters(self.~Running()) if leaves(self.~Queued())` promises a crossing on departure. Neither forces a departure. A requirement for repeated flagging should ask for quarantine at exit. Demanding entry on every flag would forbid an already quarantined input even though the operation promises acceptance.

<a id="authority"></a>

## Check each boundary on the path

Resolve the actor, verb, target and arguments after role substitution and dispatch. Check each declaration on the target’s lexical path, including the target. For instance actions also check the actual receiver type’s lexical path. Combine both paths by declaration identity. Thus a private Bank protects Safe.open even if Safe inherits open from an outside Box. An override has its own member gate. Shared statics and creation have no instance receiver. Check the lexical path of the static declaration or the concrete type being introduced. For each protected declaration separately, find its nearest enclosing entity or model. Actors declared anywhere inside that owner, including nested declarations and unlisted local actions, pass this gate by default. A file supplies no shared trust. A top-level protected model or entity admits its own contents, while a top-level protected effect has no local callers. Leaving a boundary imposes no implicit restriction.

For example, a private Ledger inside Banking admits actions in Banking.Auditing. A private action inside Ledger still requires Auditing to obtain a grant from Ledger. Including Auditing from elsewhere gives the included declarations no new lexical home.

### Inheritance extends the interface

A descendant inherits local access to its ancestors’ members, including private and guarded actions. Apply this transitively to new actions, overrides and possible unlisted actions. Inherited code keeps its original access. Parent code gains no local access to members introduced solely by a child. Siblings share the common ancestor’s interface without gaining local access to one another’s additions. Separate enclosing model gates, receiver checks, inherited restrictions and matching blocks still apply. Inheriting an action never moves its declaration into another model.

Keep permission to use an action separate from permission to grant access. Only the declaring entity or model can admit outsiders through its private action gate. An override has its own gate. Recheck calls after dispatch. Inherited policies retain their original issuer. An external actor has no local defaults.

For example, once an actor is admitted to Box.latch on a Bank.Safe, the inherited body can change its own inherited latch fact within its frame. A fact has no further access gate. An invocation of a helper on that same Safe still needs admission. If a parent calls a guarded abstract action, check the actual override. The parent’s local access to its own declaration alone cannot open the child’s gate.

```python
entity Account:
    attribute ~suspended(self) := opaque "Account is suspended"

    closed * changes Account.~suspended():
        Account.suspend changes Account.~suspended()

    private action audit():
        accepts if true
        changes nothing

    action suspend():
        accepts if true
        changes only self.~suspended()
        ensures self.~suspended()

entity PremiumAccount(Account):
    override action suspend():
        invokes self.audit()

    action review():
        accepts if true
        invokes self.audit()
        changes nothing
```

`extension.pudding` · PremiumAccount can invoke the inherited private audit action. Its override retains the suspension contract. The inventory excludes review as a direct source of a suspension change.

`Account.suspend` in the inventory covers implementations of that action, including the override. A new action named reactivate would be outside the inventory even without a frame of its own. To keep audit exclusive to the suspend family, Account could declare `blocks (* except Account.suspend) invokes self.audit`. That would make the required call in review impossible on a reachable invocation.

| Boundary  | Admission from outside its local scope                                                                                                                                                                             |
|-----------|--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| Unmarked  | Open by default. Nested boundaries keep their own rules.                                                                                                                                                           |
| `guarded` | Needs a matching grant from an eligible issuer. The caller may declare its own dependency. Use private when the target must control admission.                                                                     |
| `private` | The private declaration controls admission. For an action only its directly enclosing entity or model may issue the grant. Reject an unauthorized grant naming this gate explicitly, even if a block also applies. |

admitted = no matching block ∧ for each protected gate (local actor ∨ valid matching grant)

Grants add access. A grant to a single action, receiver or state cannot narrow default admission. Any applicable `blocks` wins, including for local actors. To limit a local action to one phase, block it while the phase is inactive. One grant can satisfy multiple gates controlled by its issuer for the selected action. An independently controlled boundary still needs admission. For example, see [Operations and Billing](#composition).

### Who can start an action?

`environment` selects all actors outside the selected design. This includes unmodeled clients and outside causes such as a power failure. An unlisted action of a modeled owner remains local to that owner. A nested call uses its actual caller, even when the environment started the outer invocation. External actors have no local privileges. Apply the same gates, grants, blocks, inventories and contracts at every entry. Admission allows an attempt. It guarantees neither success nor occurrence.

```python
entity Server:
    attribute ~online(self) := opaque "Serving traffic"

    closes action *
    permits environment invokes self.powerLoss
    blocks (* except environment) invokes self.powerLoss

    private action powerLoss():
        accepts if true
        changes only self.~online()
        ensures !self.~online()

    action inspect():
        changes nothing
```

`outage.pudding` · An outside cause can take a running server offline. No action in the design can invoke powerLoss directly, including another action of Server.

The grant opens the private gate for external callers. The block denies every modeled caller. Removing the block would leave local callers admitted. Removing just the grant would leave no admitted caller. An inspection cannot rely on a power failure halfway through the invocation. The example supplies no recovery route for an existing offline server.

The name powerLoss alone cannot distinguish a physical outage from an outside request. Introduce a participant such as Grid when the source matters. Likewise, `blocks environment invokes Server` prevents direct outside calls. An admitted broker may still invoke Server. Check other routes and creation separately.

Use `environment` as a source of `invokes`, `creates` or `generates` in policies and direct inventories, or as an exclusion from a source selector. The wildcard `*` includes it. A model or namespace wildcard does not. The selector has no members, receiver or value. It cannot issue grants, serve as a target, match an action quantifier or directly change a primitive. The ordinary issuer rules apply on the modeled side. Show external entry points in scope reports and preserve the actual actor and call path in witnesses.

### Who may declare a policy?

Apply the same issuer test to `permits` and `blocks`. The author must control the actor or the target, compose both participants, or issue active file-level policy. Control covers the author itself, lexical ownership and parent entity policies on descendants. A model composes its lexical contents and the participants of its direct and transitive inclusions. Importing a name or selecting a model with `--model` confers no authority. Reject unrelated third-party rules. A policy inside an action speaks for that action’s own actions. Every matched pair must involve the action, except for its special tree restrictions. It cannot borrow its enclosing owner’s power to grant access to siblings. An effect speaks for its own generation gate. A state conditions its owner’s rule. For wildcard rules check every active pair. One unrelated pair invalidates the rule before considering private exclusions.

For example, a model including both Analytics and Payments can declare `permits Analytics invokes Payments.summary` for a guarded action and `blocks Analytics invokes Payments.erase`. A sibling model that merely imports both names can declare neither rule.

When a collection or destination wildcard expands to a private gate that the issuer cannot open, omit that gate contribution and report warning `W3001` (`partial-grant`) listing excluded destinations and intermediate private gates, including private overrides reached through a family. Keep valid contributions even along the same path. This exception applies only to private gates reached through destination expansion. An explicitly named unauthorized gate, including an explicit `at` gate, or an unrelated issuer remains invalid source. A separate valid grant can still admit the action.

An eligible issuer still needs authority to open a private gate. An action can additionally prohibit actions throughout its own synchronous tree using `blocks tree invokes Vault.*` or `blocks tree creates Vault`. These restrictions cover failed attempts and end at an asynchronous handoff. There is no `permits tree`.

```python
entity Vault:
    pass

entity Worker:
    pass

entity Secret:
    pass

private entity Key:
    permits:
        Vault creates self
        Worker invokes self.use at self

    attribute holds(self, s: Secret) := opaque "Held by key"

    action use():
        changes nothing
```

`permissions.pudding` · Vault may introduce keys. Worker may invoke use. A claim about which secret a key holds needs no invocation permission.

| Verb        | Direct authority checked                                                         |
|-------------|----------------------------------------------------------------------------------|
| `creates`   | Directly admit a fresh identity of the target type, including its initial facts. |
| `invokes`   | Enter an action. The callee uses its own authority.                              |
| `generates` | Emit an effect directly. A caller can still cause it through a permitted broker. |

### Which operations can change a fact?

An entity action can directly change independent mutable relationships and state membership in its own or an inherited interface. Apply this to overrides and new actions alike. A model action can directly change its model’s facts. Other participants act through admitted operations. Frames and change inventories restrict these possibilities. No frame or inventory grants access. A frame on suspend covers each override and its synchronous tree. A separate action such as review has its own frame.

Resolve each abstract relationship for the actual implementation. If Door declares `~closedNow` and Latch supplies a mutable primitive, an inherited Door.close can change that slot on the latch. It gains no such ability over a new Latch-only maintenance flag. If Latch derives closedNow from two bolts, closing requires a route that establishes the necessary inputs. A derived fact is never a direct change or frame target. Check each admitted realization, including unknown descendants. To establish stability, prove preservation of the expression or use an applicable guarantee. Include dependencies on population changes.

```python
model Operations:
    attribute ~paused() := opaque "Fleet pause"

    closed * changes Operations.~paused():
        Operations.maintenance changes Operations.~paused()

    action maintenance():
        accepts if true
        changes only self.~paused()
        ensures ~paused()

    action schedule():
        rejects if ~paused()
        changes nothing
```

`switches.pudding` · The model can describe when scheduling is refused. The inventory identifies the only action that can directly change the answer.

Policy references identify declarations. In an entity-level policy, collection selectors `self` and `self.*` cover the whole entity including static members. A type name also includes statics. When selecting actions, a receiver value, including `self` in an instance action or state, selects instance members alone in either spelling. Apply this to both sides and exclusions. An instance action refers to itself by name. A static entity action has no implicit receiver. A model’s `self` names its model, including receiver-free members. A state condition applies for every matching tuple. Only positions explicitly bound to a tuple variable are restricted to its value.

### What a selector covers

**Select by verb.** In `permits` and `blocks`, a collection target `B` means `B.*`, including when B is `self`. Match eligible members in that scope, including possible unlisted actions. Preserve receiver, arguments, exclusions and state conditions. A target that is itself valid for the verb keeps its literal meaning. Resolve identity and type before expanding. This shorthand applies only to policy selectors.

**Resolve a wildcard the same way wherever it appears.** For the same active design, verb and bindings, use identical membership on either side of a policy, in inventory headers and rows, in exclusions, in `only`, `among`, `never`, `only while` and in behavioral queries. Match the actual declaration after dispatch and the actual receiver through aliases. Include possible unlisted actions consistent with the design. Apply the enclosing rule to the matches separately. An inventory still supplies no permission.

| Selector                          | Action membership                                                                                                                                                                                                                       |
|-----------------------------------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `Bank.*` for a model or namespace | The effective declaration is inside Bank **or** the action runs on an instance whose concrete type is inside Bank. Include nested scopes. Count a match once even when both apply. Receiver-free actions use only the declaration test. |
| `Safe.*` for an entity            | Its inherited and declared actions, applicable descendant actions and shared inherited statics.                                                                                                                                         |
| `s.*` for an instance             | Instance actions on that exact receiver. No statics.                                                                                                                                                                                    |

An entity-wide static actor has no receiver to constrain. With two instance positions, repeated `self` ties their identities. For example, `blocks self invokes self.open` inside Vault leaves calls between distinct vaults possible. Use `blocks Vault invokes self.open` to cover every Vault actor.

A type name after `creates` selects a family. A private Key protects creation of Key itself. An unmarked subtype can be created separately unless its own path or policy forbids it. A file-level `blocks * creates Key` covers the family. In an entity, `creates self.*` is invalid because there is no nested entity collection.

| Target                               | Meaning                                                                                                         |
|--------------------------------------|-----------------------------------------------------------------------------------------------------------------|
| `invokes Account`                    | Applicable actions of Account. An action target such as `Account.freeze` still selects just that action family. |
| `creates self` directly in Key       | Creation in the Key family. Directly in a model, `creates self` selects its creatable entity types.             |
| `creates self` inside a state of Key | Creation of the particular Key whose initial state is being tested.                                             |
| `generates self`                     | In an effect, that effect. In a model, the effects in its scope.                                                |

### Creation policies inside states

```python
entity Key:
    state ~Lost(self):
        blocks Desk creates self

entity Desk:
    action issue() returns Key:
        accepts if true
        never invokes *
        changes only new(result)
        ensures new(result)
        requires !result.~Lost()
```

`lost-key.pudding` · Desk may issue a replacement for an existing lost key. The replacement itself must start outside Lost.

| Rule inside `state ~Lost(self)` | When the block applies                                                                                      |
|---------------------------------|-------------------------------------------------------------------------------------------------------------|
| `blocks Desk creates self`      | Desk attempts to introduce a key whose initial facts make that very key Lost.                               |
| `blocks Desk creates Key`       | A live key is Lost immediately before Desk attempts to create any key.                                      |
| `blocks self creates Key`       | An action of an existing Lost key attempts to create another key. Other actors are unaffected by this rule. |

Apply the same bindings to `permits`. For a state’s `creates self` target, evaluate membership on the proposed world with the new identity and its initial rows, before any subsequent work. Check each introduction separately. A forbidden birth cannot be repaired by changing the state before return. Conversely, losing a key later does not invalidate its birth. In the example `never invokes *` prevents delegation to another creator and the frame prevents later changes before return. Entity-level `new(self)` still compares committed boundaries.

Reject a rule inside a state that requires the same `self` to be both the existing creator and the fresh target, such as `blocks self creates self`. Use the family name for a distinct object. An exclusion alone does not bind the creator. An entity-level rule retains its family meaning.

**Apply the grant for each match.** Without `at`, address the selected destination and the named collection boundary, if any. Also satisfy each enclosing gate on that path controlled by this issuer. Use the ordinary issuer rules for guarded grants. Automatic coverage follows the same owner as for a private gate. Eligibility to issue a grant alone cannot open an intermediate guarded model. For example, Outer’s grant to invoke `self` leaves a nested guarded Inner gate closed until a grant addresses Inner or its owner covers it. Merely traversing another owner's gate gives no admission there. Check each remaining gate independently. A matching block still wins.

**Restrict with `at`.** A grant such as `permits A invokes B.f at B` contributes only at B for calls to B.f. The named gate must belong to the union of paths for each selected action individually. Reject an off-path match even if introduced by a descendant. Check override families and actual owners. Ordinary admission and other grants remain available.

Suppose private Account has a private freeze action. Inside Account, `permits Regulator invokes self.freeze at self` addresses only Account. A separate grant is needed at freeze. Omitting `at self` covers both gates under Account’s control. If Account sits inside private Banking, Regulator also needs admission there.

- `*` matches every eligible subject in the analysis including external actors in an open environment. A named scope never acquires members merely through import, inclusion or aliasing. For example, `svc.*` uses the original namespace, including the instance actions of its own entities. Effects and created types have no action receiver and use their own declaration scopes.
- `permits (clients.* except clients.Preview) invokes self` subtracts only within this grant. Another grant can still admit Preview. A grouped `permits:` or `blocks:` distributes its prefix over the rows. No nested exceptions.

<a id="bounds"></a>

## How much needs to be closed?

Start with the relationship or event that could invalidate the goal. Check revocation and aliases as carefully as publication. An access policy limits authority. An inventory makes a completeness claim about declarations or behavior in a specified scope.

### Three ways to protect a queue

Who can invoke reset? Which operations can directly change empty? Can the whole reset operation change it through a helper?

```python
entity Queue:
    attribute ~empty(self) := opaque "No elements"
    blocks Client invokes self.reset

    action push():
        pass
    action pop():
        pass
    action reset():
        pass

entity Client:
    pass
```

`queue-policy.pudding` · A · Policy. Client cannot invoke reset directly. Other callers remain possible.

```python
entity Queue:
    attribute ~empty(self) := opaque "No elements"

    closed * changes Queue.~empty():
        Queue.push changes Queue.~empty()
        Queue.pop changes Queue.~empty()

        :: evidence exhaustive shell("verify-changes", "Queue", "empty")

    action push():
        pass
    action pop():
        pass
    action reset():
        pass
```

`queue-inventory.pudding` · B · Inventory. Only push and pop can directly change the flag. The illustrative evidence must cover every route.

```python
entity Queue:
    attribute ~empty(self) := opaque "No elements"
    blocks Client invokes self.reset

    closed * changes Queue.~empty():
        Queue.push changes Queue.~empty()
        Queue.pop changes Queue.~empty()

    action push():
        pass
    action pop():
        pass
    action reset():
        changes nothing

entity Client:
    pass
```

`queue-both.pudding` · C · Combine the policy and inventory with a frame covering reset and its helpers.

| Design        | Client calls reset directly | Reset directly changes empty | Reset calls push which changes empty |
|---------------|-----------------------------|------------------------------|--------------------------------------|
| A · Policy    | Forbidden                   | Possible for another caller  | Possible for another caller          |
| B · Inventory | Possible                    | Excluded                     | Possible                             |
| C · Combined  | Forbidden                   | Excluded                     | Excluded even for another caller     |

An inventory records a fact about behavior. A policy states who can use an interface. A frame limits one invocation. A `pass` body by itself establishes none of these bounds.

### Inventorying direct actions

The header `closed * V target:` selects all matching direct actions, regardless of actor. Each row names a source, the same V and a target within the header's scope. V is `changes`, `creates`, `invokes` or `generates`. Only the last three are policy verbs. A source can be an action family, an actor group or, for policy verbs, `environment`. Combine rows by union. Use `pass` alone for an empty inventory. A bare inventory row is valid only inside this block. An `invokes` expression inside a formula retains its [protocol meaning](#behavior).

Possible direct actions matching the header ⊆ Union of the listed patterns

| Header                             | What each row identifies                                                                       |
|------------------------------------|------------------------------------------------------------------------------------------------|
| `closed * changes Queue.~empty():` | A possible direct source of a truth change to an existing primitive tuple                      |
| `closed * creates Job:`            | An actor directly admitting a new Job. Birth and initial rows are separate from later changes. |
| `closed * invokes Ledger.commit:`  | A direct caller, including a caller whose attempt is rejected                                  |
| `closed * generates Audit(*):`     | A direct producer, including attempts on paths that later refuse                               |

Apply each bound independently across all executions in scope. An entry neither grants authority nor requires an occurrence. A listed actor may never exercise that action. Overlapping bounds intersect. Check all required actions for feasibility under both permissions and inventories.

**Change sources.** Use `changes` here only with a mutable primitive or independent mutable state, identifying the owner, receiver scope and arguments. A change is a difference across one modeled action, even if later restored. Attribute it to the innermost operation making it. Listing push allows for the possibility that some push changes empty. It neither demands a change nor makes a call to push sufficient evidence. An empty inventory freezes covered existing tuples. Newly live tuples and recomputed facts follow [the frame rules](#frames). Use an explicit effect for an attempted physical write, including storage of an identical value.

A declaration seal such as `closes action *` inventories names. It says nothing about which listed action changes which relationship. Conversely, a complete inventory of changes to empty leaves the rest of the interface open. A complete action list together with entry restrictions and preservation by every reachable route can establish stability of existing primitive tuples without a separate change inventory. Include inherited, static and nested routes, and account for possible subclasses and overrides even when no new action names are permitted. A server’s seal alone cannot protect a derived fact that also depends on grid power. Check coverage against the meaning of the relationship, including any external causes in the deployment.

An inventory is an implementation claim. Validate it against independently established behavior, before using it to rule out a path. Cover aliases, dispatch, helpers, external actors and unknown actions. An uncovered route leaves deployment support unresolved. A confirmed unlisted action refutes the claim. A row receipt supports that entry. A trailing block receipt must cover the entire bound. Listing positive examples alone cannot establish completeness.

### Inventorying declarations

| Declaration                | Complete set                                                                                                                                     |
|----------------------------|--------------------------------------------------------------------------------------------------------------------------------------------------|
| `closes action *`          | The enclosing entity's effective actions, including inherited and static actions. Descendants may refine existing slots and cannot add new ones. |
| `closed action *:`         | Same seal, grouping all local action definitions in one suite. Inherited slots still count.                                                      |
| `final entity Account:`    | No subclasses are legal. A separate empty descendant inventory adds no restriction.                                                              |
| `closes entity *(Server)`  | Concrete descendants of Server in the selected design. An ordinary type's live instances remain open.                                            |
| `closed entity *(Server):` | Same seal, with the descendant declarations grouped inside it. The group adds no scope.                                                          |

Declaration seals use the whole containing scope irrespective of line order. Two complete declaration lists of the same subject must agree after resolution. A grouped seal rejects additions outside its group. Verify deployment coverage independently. With open actions include unknown actions of remaining authority in safety reasoning, respecting independently supported behavioral bounds. One named action can witness an existential. Failure to find one among known actions does not rule out others.

### Restrict the smallest relevant family

```python
entity Box:
    action open():
        accepts if true

    static action version():
        pass

model Bank:
    final entity Safe(Box):
        pass

entity Robot:
    action inspect():
        never invokes Bank.*
```

`bank-actions.pudding` · The same open action belongs to Bank.\* when called on a Safe and falls outside it when called on an ordinary Box.

Even through a Box parameter, opening a Safe violates the direct-call restriction. A policy `blocks Robot invokes Bank.*` would deny that same call for every Robot action. A `closed * invokes Bank.*:` inventory would have to account for its caller. The shared static Box.version stays outside Bank even when referenced as Bank.Safe.version. It belongs to `Bank.Safe.*`.

```python
entity Job:
    pass

entity Auth:
    action check(job: Job):
        accepts if true
        changes nothing

    action reset():
        pass

entity Portal:
    action submit(job: Job, auth: Auth):
        accepts if true
        invokes auth.check(job)
        invokes only auth.check(job) among auth.*
        never invokes Auth.reset
```

`scoped.pudding` · A successful submission must check this job. Only that check is allowed on this authorizer. No such bound applies to another authorizer or to unrelated tools.

Actual ∩ Scope ⊆ Allowed

Use `invokes only` for direct attempts, `generates only` for effect attempts and deliveries throughout the tree. Without `among` the scope is the whole category. Scope and allowed lists are unions within their respective lists. Every allowed pattern must be inside the scope. Separate clauses intersect. Zero occurrences satisfy any upper bound. `never invokes` and `never generates` exclude the indicated patterns over the same respective scopes, including refusal paths.

Bare action or effect names match all argument tuples. `()` fixes zero arguments. `*` in an argument position matches any value there. A receiver fixes identity through aliases. A type selector matches applicable implementations, including overrides. `auth.*` ranges over instance actions of this receiver. `Auth.*` also includes static actions. A named effect group such as `Storage.*` matches its owned effects. Resolve subjects and bound arguments of prohibitions and upper bounds at entry. A later result cannot determine a restriction on earlier attempts.

### Require one occurrence or constrain them all?

| Clause inside an action                                | Meaning                                                                                                                        |
|--------------------------------------------------------|--------------------------------------------------------------------------------------------------------------------------------|
| `generates Listen(self) while self.~ready()`           | Every success needs a direct delivery with readiness true immediately before its emission attempt. Other attempts remain open. |
| `generates Listen(self) only while self.~ready()`      | Every matching attempt in the synchronous tree must start ready. Zero attempts satisfy this clause.                            |
| `invokes listener.open(self) while self.~ready()`      | Readiness must hold immediately before the selected direct call. The ordinary call and refusal rules still apply.              |
| `invokes listener.open(self) only while self.~ready()` | Every matching direct call attempt must start ready, including retries and calls that refuse.                                  |

Combine `generates Listen(self)` with `generates Listen(self) only while self.~ready()` to demand delivery on success and exclude early attempts. The placement of `only` matters. `generates only Listen(self)` limits which effects may occur. It says nothing about readiness.

**One pattern per restriction.** Resolve the pattern as for other upper bounds. Check the condition immediately before each matching attempt, even on paths that later refuse. Use the enclosing invocation’s receiver, parameters and entry for `old`. A wildcard binds no value. Require a Boolean condition available at that instant. No result, later binding or eventual delivery set may decide an earlier restriction. This is a contract constraint and grants no observation or action authority.

Separate restrictions intersect. An `only while` clause supplies no occurrence to bind, no fallback and no refusal permission. Put `binds`, `fallible` or `otherwise` on the separate positive call. Multiple positive clauses may describe different occurrences. A single occurrence can satisfy compatible clauses. Opposite conditions on the same predicate require distinct observations. Repeating an identical line specifies neither count nor order.

<a id="contracts"></a>

## What does an invocation promise?

An invocation has an entry world, typed inputs, an instance receiver unless receiver-free, a finite order of intermediate observations and one outcome. A success yields an exit world and exactly the declared result, if any. Only the outer operation advances committed history. An ordinary refusal restores modeled state and supplies no result. By default either outcome is possible. Permission to invoke an action neither causes it to run nor guarantees success.

| Clause                      | Obligation                                                                                                                    |
|-----------------------------|-------------------------------------------------------------------------------------------------------------------------------|
| `accepts if A`              | Require success whenever A holds. Use `accepts if true` for every admitted invocation.                                        |
| `rejects if R`              | Require refusal whenever R holds. Use `rejects if true` for unconditional refusal.                                            |
| `ensures P`                 | Restrict successful exits. Unqualified reads see the exit. `old(P)` reads the invocation's entry, including its live domains. |
| `requires P`                | Test every success left by the contract. This is a proof goal. Callers have no implied obligation to establish it on entry.   |
| `returns some x: T where P` | The one returned value satisfies the exit predicate with x bound to that value. No uniqueness requirement.                    |
| `returns all T(x) where P`  | The single returned set equals the full selection at exit. The empty set is legal.                                            |
| `changes …`                 | Bound modeled changes and introductions by the full synchronous tree.                                                         |
| `pass`                      | Empty body. Adds no claim and removes no inherited clause.                                                                    |

**Both guards are one-way implications.** Combine all applicable acceptance conditions by disjunction and all rejection conditions by disjunction, including inherited clauses. Evaluate them at the [call boundaries](#calls) below. There is no priority by source order.

| Acceptance required | Refusal required | Allowed outcome before other constraints                |
|---------------------|------------------|---------------------------------------------------------|
| No                  | No               | Either. The implementation may choose.                  |
| Yes                 | No               | Success                                                 |
| No                  | Yes              | Refusal                                                 |
| Yes                 | Yes              | None. A demonstrated reachable overlap is `Conflicted`. |

For example, `rejects if ~paused()` leaves an unpaused scheduler free to refuse. Add `accepts if !~paused()` to settle both cases. A result type, `returns`, a frame, `ensures` or a success-only goal alone promises no success. Test all permitted successes even where refusal is possible. If only refusal is feasible, report that successful use is impossible. A vacuous goal supplies no evidence of usability.

**Each action answers for its own return.** Check its `ensures` and `requires` at every successful return of that action, including calls made by another action. A helper’s return does not trigger its caller’s exit clauses. A refusal has its own rules. At a successful outer return, combine the action contract with the applicable committed-world constraints. Use goals as facts only once established.

For example, Vault promises to be locked at committed boundaries. Deposit and inspect both declare `accepts if true`. Deposit must finish locked and invokes inspect while unlocked. Inspect changes nothing. The vault can be unlocked when inspect returns and locked again when deposit returns. A `requires self.~locked()` inside inspect therefore fails on that execution. Changing that clause to `ensures self.~locked()` makes the required inspection impossible because it must preserve its unlocked entry.

Validate instance actions on every live receiver and typed input in scope. At a nested entry use only facts justified at that observation. A committed invariant needs a separate reason to hold there, such as preservation by every intervening action. Check static actions even when the declaring population is empty. An action without a return header produces no value. A result header alone allows any correctly typed exit value. The result of a call is distinct from an arbitrary existential witness in an exit promise. With return clauses, evaluate optional `if` cases on entry plus the available bindings. Missing conditions are true. At least one case must apply on success. All matching cases constrain the **same** result. Conflicting filters can leave no possible result. Use `result` in successful postconditions and goals.

A guard classifies inputs. A result filter constrains outputs. Neither prescribes a retrieval mechanism. Check each required action against the actual interface. An unspecified implementation alone warrants no warning. A reachable admitted input with **no legal continuation** makes the contract `Conflicted`. Establish both reachability and impossibility. A failed proof or bounded search cannot establish either by itself.

For example, a viewer may promise the exact selected set of jobs without naming the query. If an action promises success and a change to another service’s status and every route is excluded, check an entry where that status differs. If it already holds on every admitted entry, preserving it may suffice.

Entry and exit comparisons require an actual pair. No nested `old`. Entry reads cannot mention a final result, a bound call result or a fresh receiver. Exit quantifiers range over exit populations unless under `old`. Keep fixed participants live wherever dereferenced. A bound identity introduced after entry cannot be dereferenced by a result-dependent entry guard. Compare the returned value directly or observe it at a later valid boundary.

### Overriding a contract

```python
entity Account:
    action withdraw():
        pass

entity PremiumAccount(Account):
    attribute ~frozen(self) := opaque "Account frozen"

    override action withdraw():
        rejects if self.~frozen()
```

`withdrawal.pudding` · The parent leaves both outcomes open. The override must refuse a frozen account. On other accounts either outcome remains possible.

Replacing the parent’s `pass` with `accepts if true` creates a conflict on a reachable frozen account. Instead, keep the empty parent and add `accepts if !self.~frozen()` in the child to guarantee withdrawal on unfrozen accounts.

```python
abstract entity Door:
    abstract attribute ~closedNow(self)

    abstract action close():
        accepts if true
        requires self.~closedNow()

entity Latch(Door):
    attribute ~closedNow(self) := opaque "Latch engaged"

    override action close():
        changes only self.~closedNow()
        ensures self.~closedNow()

    attribute canClose(self) := reachable self.~closedNow()
    requires closable := self.canClose()
    attribute crosses(self) :=
        for some step e of self.close():
            (!self.~closedNow() before e) and (self.~closedNow() after e)

requires implementation Door
```

`latch.pudding` · The override owes all inherited clauses. Closing an already closed latch can succeed. A real crossing additionally requires an open entry.

An override inherits the parent action’s obligations and can exercise the descendant’s local capabilities within those limits. Any action can be overridden. Use `override`, matching access, receiver scope, types by position and result type after substitution. Preserve the author's authority on inherited clauses. An abstract action may have any contract clauses or omit its body. It belongs to an abstract owner and demands a concrete override. Inherit unoverridden concrete actions. Static calls resolve by the selected type without dispatch on a live object.

Combine parent and child clauses on one invocation, including guards, promises, bindings, goals and required events. Forbid rebinding. Intersect all limits. Check every allowed child outcome projected to the parent vocabulary against the **original** parent contract. An override may settle an open case in either direction. Preserve every required success and every required refusal. Check the parent independently on the same inputs and shared observations. A child cannot bypass a parent decision by returning before an inherited guard is resolved. Recheck existential witnesses separately. Narrowing outcomes can remove the only trace that satisfied one.

<a id="frames"></a>

## Preserve exactly the locations that matter

```python
entity Name:
    pass

entity Patient:
    attribute named(self, n: Name) := opaque "Registered name"

entity Registry:
    action register(n: Name) returns Patient:
        accepts if true
        changes only new(result)
        ensures new(result)
        ensures for all Name(m): result.named(m) = (m = n)
```

`registration.pudding` · This factory introduces one patient and preserves existing records. Both the name and the identity of the returned object matter.

| Frame                                   | Maximum permitted changes and introductions                                                                      |
|-----------------------------------------|------------------------------------------------------------------------------------------------------------------|
| Omitted                                 | All authorized ones consistent with other clauses                                                                |
| `changes nothing`                       | None, including temporary changes, reverted work and allocations                                                 |
| `changes only self.~ownerIs(*)`         | Only owner edges for this receiver. No new identities.                                                           |
| `changes only new(result)`              | Only introduction of the returned identity with its initial rows. No changes if reused. No allowance on refusal. |
| `changes only new Job`                  | Any finite number of fresh jobs and their initial rows, with no other changes                                    |
| `changes only self.~member(*), new Job` | Either listed kind, including permitted changes to edges to new jobs                                             |

A comma-separated list forms a union. Multiple frames intersect over events. Check actual targets including aliases, dispatch and helpers on every path. Bind existing targets and fixed arguments at entry. A wildcard covers its position throughout. `new(result)` as a selector matches only the finally returned fresh ordinary identity. It supplies no right to allocate a temporary substitute. A frame cannot demand a change, grant authority or prohibit unrelated effects. Require `ensures for some unique Job(j): new(j)` if exactly one job must appear.

A frame restricts modeled events even when no visible difference survives. An unlisted allocation is forbidden under every `changes only` clause. Represent finite capacity with constraints and refusal. Birth initializes a new receiver’s own rows subject to creation policy and contracts. Subsequent changes require a matching location. Mutable rows on existing receivers or receiver-free relations touching a new argument default to false unless changed by an eligible operation within the frame. Stable facts on newly live tuples can be unknown. Derived views recompute. A new job may grow Ana’s inverse ownership set without changing any primitive of Ana.

![Extending a one-to-one assignment](figures/pairs.svg)

For a bijection require exactly the old live pairs plus the new pair. A new matching edge alone leaves extra associations possible on unconstrained new tuples.

### Retries and concurrency

```python
entity Job:
    attribute forRequest(self, r: Request) := opaque "Accepted work"

entity Request:
    requires ~atMostOne :=
        for all Job(a):
            for all Job(b):
                a = b if (a.forRequest(self) and b.forRequest(self))

entity Dispatch:
    action submit(r: Request) returns Job:
        accepts if true
        changes only new(result)
        ensures for all Job(j): j.forRequest(r) = (j = result)
        ensures (for all Request(s): result.forRequest(s) = (s = r)) if new(result)
```

`retry.pudding` · The second promise protects other requests. The local preservation argument assumes at most one prior job per request and one atomic submit. The goal also tests every other admitted route.

For this example the stable links and request population are fixed across submission. Stable matches survive. An old match forces reuse. With none, no existing job can acquire the requested stable edge, so a fresh result is required. Separate existential claims may share a witness. Use one binder to tie facts together and explicit inequality when distinct witnesses matter.

Two replicas can both see no match and independently satisfy this contract. Merging their rows breaks uniqueness. Verify a common serialization point, a single writer with safe transfer, or an explicit merge relation. A timeout can likewise leave two indistinguishable worlds, one where a shipment was sent and one where it was lost. Retrying safely may need a durable request identity at the carrier.

<a id="calls"></a>

## What survives until the next operation?

```python
closed enum Decision: Allow, Deny

entity Job:
    attribute ~visible(self) := opaque "Visible to this session"

guarded entity Authorizer:
    action check(job: Job) returns Decision:
        accepts if true
        changes nothing
        returns some d: Decision where d = Decision.Allow if job.~visible()
        returns some d: Decision where d = Decision.Deny if !job.~visible()

entity Viewer:
    permits self invokes Authorizer

    action display(job: Job, auth: Authorizer) returns Job:
        changes nothing
        invokes only auth.check(job)
        binds decision: invokes auth.check(job) while job.~visible() = old(job.~visible())
        rejects if decision = Decision.Deny
        accepts if decision = Decision.Allow
        ensures result = job
        requires result.~visible()
```

`display.pudding` · Denial is a returned value. The viewer turns it into refusal. The frame also constrains any unseen helpers.

A positive `invokes` selects an actual direct call. `binds name:` captures its successful value once. Without a binding discard the result. A void action cannot supply a binding. A bound identity remains the same even if its relationships change. Dependencies order bindings. Independent lines assert no sequencing. Reject binding cycles. One compatible occurrence may satisfy several promises. Repetition implies neither distinct calls nor exactly one.

**Required-call cycles (v0.1 restriction).** Draw an edge from each action to every possible dispatch target of each required call, including both arms of `otherwise`. Reject any cycle as a source error, including a self-edge. Do this before considering whether the calls can occur together. For example, a backup that calls its caller forms a cycle even if the primary always accepts. Report the potential cycle without claiming that execution would loop.

Optional work also obeys the finite, nonrecursive execution model. Reject a trace that re-enters an effective action declaration still on its synchronous stack. Two receivers, even of different types, can share one inherited declaration. A distinct override has its own declaration. Replay must justify all dispatch choices within one consistent implementation. Repeated calls after return and distinct actions of the same owner are possible.

`while P` constrains the instant immediately before the selected callee enters. `old` there refers to the enclosing action's entry. Other calls can occur between observations. Retain stable facts, fixed identities, invariants justified at that point and values protected against **all** intervening actions. Forget other values for safety. To justify the promise, show the state can actually be reached for every obligated input.

![Three observations of one changing flag](figures/capture.svg)

A change followed by restoration preserves endpoint equality and breaks the selected call condition. A frame prohibiting the change excludes the whole trace.

Changing display's condition to `while job.~visible()` would make display infeasible for an invisible input. The frame prevents any change to visibility. It must reach the call to evaluate the rejection guard. An explicit entry rejection for invisible inputs would resolve this conflict.

### Handling a rejecting callee

```python
entity Parcel:
    attribute ~archived(self) := opaque "Archived status"

entity Depot:
    action inspect(p: Parcel) returns Parcel:
        changes nothing
        rejects if p.~archived()
        accepts if !p.~archived()
        ensures result = p

entity Archive:
    action read(p: Parcel) returns Parcel:
        changes nothing
        rejects if !p.~archived()
        accepts if p.~archived()
        ensures result = p

entity Kiosk:
    action quick(p: Parcel, d: Depot) returns Parcel:
        accepts if !p.~archived()
        changes nothing
        binds item: invokes fallible d.inspect(p)
        ensures result = item
        requires result = p

    action lookup(p: Parcel, d: Depot, a: Archive) returns Parcel:
        accepts if true
        changes nothing
        binds item: invokes d.inspect(p) otherwise a.read(p)
        ensures result = item
        requires result = p
```

`lookup.pudding` · Quick propagates refusal. Lookup handles it with the archive. The backup sees the same archive status that caused the refusal.

| Form               | When the primary refuses                                                                      |
|--------------------|-----------------------------------------------------------------------------------------------|
| Plain `invokes`    | Prove refusal impossible at every required call. An unhandled refusal is a contract failure.  |
| `otherwise`        | Invoke exactly one designated backup for that obligation on refusal. Prove it accepts.        |
| `invokes fallible` | An actual unhandled refusal forces caller refusal. A caller owing success must rule this out. |
| Both               | Try the backup first. Propagate only if it too refuses.                                       |

Each arm must satisfy its own access, argument liveness, `while` and enclosing bounds. A binding requires the same result type on both arms. A successful primary supplies the result. Obligatory fallback occurs only on primary refusal. An upper bound may be needed to rule out other independently permitted calls.

**Immediate backup.** On refusal the primary restores its own entry world. The designated backup starts in that exact world. No action, event or commit may intervene, even when the caller could otherwise change the data. Changes made by the caller before the primary began survive this handoff. In lookup, inspect must accept every unarchived parcel. Its refusal therefore establishes that p is archived at the entry to read. Removing that acceptance clause permits refusal on an unarchived parcel, where the backup must also refuse. Lookup could then fail its unconditional promise. This rule also applies with `fallible` and `otherwise` together.

- Evaluate all ready outcome guards together at entry and after each successful binding. Use the entry world plus available values. Neither the final result nor a later observation can decide an earlier guard. A true acceptance remains binding. A forced refusal stops further work and cannot override an owed success.
- Resolve dependencies of outstanding guards and required fallible calls before choosing a discretionary outcome. A forced refusal ends the path without producing later bindings. Guards needing unavailable results do not fire. Preserve inherited obligations independently. Check every allowed independent order and callee outcome. A plain required call must handle every refusal wherever reached, even if its caller has no acceptance guard.
- Once the guards are resolved, choose among the remaining legal outcomes. On success, check every return case against entry plus bindings and fulfill all positive calls, deliveries and exit promises. On every path enforce frames, permissions, exclusions and upper bounds. An independent refusal by a callee cannot be discarded to justify an acceptance promise.

**Rollback has a boundary.** Attempts remain observable on refusal. Work before possible refusal must be read-only or reversible within the modeled transaction. If an email can escape first, model failure as an explicit returned outcome with an observable delivery. A crash, lost acknowledgement or partial commit supplies no implicit rollback.

<a id="behavior"></a>

## Describe what happened, including delegation

```python
entity Peer:
    action receive(sender: Service):
        accepts if true
        changes nothing

abstract entity Service:
    abstract attribute sendsHeartbeat(self, b: Peer)
    requires ~protocol := for all Peer(b): self.sendsHeartbeat(b)

entity Worker(Service):
    attribute sendsHeartbeat(self, b: Peer) :=
        self.heartbeat(b) invokes b.receive(self)

    attribute contacts(self, b: Peer) :=
        for some action m in self: m invokes b.*

    action heartbeat(b: Peer):
        accepts if true
        invokes b.receive(self)

requires implementation Service
```

`heartbeat.pudding` · The exact receiver and the sender argument have to agree on the same call. An action that contacts only the supplied peer need not always contact any one fixed peer.

In a formula `A invokes B` means every successful invocation matching A has at least one successful direct child matching B. The actual parent and child frames supply the witness, including nested parents. A rejected attempt alone cannot discharge it. Check a separate successful witness for usability. Negation finds a success missing the child. Use `never invokes` in a contract to exclude direct attempts.

An action variable ranges over effective declarations in the selected model, optionally restricted by `in Service` or bound to a receiver by `in self`. A type selector includes applicable dispatch targets. A receiver selector fixes identity. `for some action m in self: m invokes b.receive` fixes the destination action without fixing arguments. To demand a periodic heartbeat requires a progress model beyond this protocol.

**Inferring calls.** A sole converter of X to Y does not force every Y result to call it. A cached Y suffices. Freshness, attribution to this invocation tree, exhaustive origins and exclusive creation authority together can force a mint somewhere in the tree. Exclude broker paths separately to infer a direct edge. Never insert a guessed call as a premise.

### An occurrence can matter without a database model

```python
entity Blob:
    attribute personal(self) := opaque "Contains personal data"

private effect DatabaseStorage(b: Blob):
    permits Sink.persist generates self

entity Sink:
    action persist(b: Blob):
        accepts if true
        generates only DatabaseStorage(b)
        generates DatabaseStorage(b)

entity Assistant:
    action reply(b: Blob, sink: Sink):
        accepts if true
        generates only DatabaseStorage(b)
        invokes sink.persist(b)

    requires noPII :=
        never (for some Blob(b): b.personal() and generated DatabaseStorage(b))
```

`storage.pudding` · Deliberately unsafe. A personal blob can be persisted via Sink even though Assistant cannot emit storage directly. A successful reply requires the broker call.

An effect declares an observable family with typed payloads. Distinguish an attempt from delivery. `generates E(x)` requires direct delivery on every success. Its optional `while` tests the instant before the selected emission attempt. A separate `only while` bound covers every matching attempt in the synchronous tree. `generates only` and `never generates` cover attempts and deliveries throughout the synchronous tree. Propagate possibilities through dispatch, delegation, backups and unknown reachable code. A possible effect cannot establish an occurrence.

**Which deliveries count?** `generated E(x)` is true if at least one delivery of E with matching arguments belongs to the current observation. Count synchronous descendants at any depth. A possible emission or a mere attempt is insufficient. Direct emission authority stays with the emitter.

| Context                        | Observation                                                                                                                                                                                                           |
|--------------------------------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| Action `requires` or `ensures` | At this invocation’s successful return, inspect its own deliveries and those of its successful synchronous subcalls. Exclude ancestors, siblings, other invocations on the same receiver and later asynchronous work. |
| Entity or state claim          | In the incoming committed step, count deliveries below any invocation on this receiver, including one nested under a different caller. Include its own direct deliveries.                                             |
| Model or file claim            | Count all matching deliveries in scope in the incoming committed step. At any committed scope the predicate is false initially and after atomic refusal.                                                              |

For example, inside Assistant.reply above, `requires generated DatabaseStorage(b)` follows from the required call to Sink.persist and its direct delivery. A separate review call alongside persist cannot count persist’s delivery, even if review and reply share a receiver. `ensures generated DatabaseStorage(b)` would promise delivery somewhere in reply’s tree. `generates DatabaseStorage(b)` would require reply itself to emit it, which the private effect forbids.

Combine the deliveries of successful children with the action’s own deliveries. A refused subtree passes no deliveries to its caller. A later enclosing refusal rolls back the enclosing outcome without changing which claims applied at an earlier successful child return. Attempts remain available to event queries. A successful-exit goal such as `requires !generated DatabaseStorage(b)` is weaker than `never generates DatabaseStorage(b)`, which also excludes attempts and covers refusing paths.

Use the action observation in exit formulas. It is unavailable in entry guards, `while` conditions and inside `old`. A result or binding can supply the payload at exit. For changing classifications test the payload at the occurrence itself.

```python
effect Listen(s: Server)

entity Server:
    attribute ~ready(self) := opaque "Ready for traffic"

    action start():
        accepts if true
        changes only self.~ready()
        generates Listen(self) while self.~ready()
        ensures self.~ready()

requires safeOpening :=
    for all event e of Listen(s): (s.~ready() before e)
```

`opening.pudding` · A required good listen still permits an extra early listen. The separate event goal checks every matching attempt, even through an unlisted producer.

In this example an early Listen followed by a ready Listen can satisfy start’s contract and violate safeOpening. Adding `generates Listen(self) only while self.~ready()` inside start excludes that trace there. Other producers outside start’s tree still need independent coverage for the system-wide goal.

**Effects are observations.** An emission attempt records an occurrence and leaves the modeled world unchanged. For the same effect event e, `before e` and `after e` observe the same live objects and relation values. The enclosing operation can change state on either side of the event, subject to its contract and authority. In the example, start can make the server ready before emitting Listen. Listen itself cannot make it ready.

A quantified effect event matches each attempted emission, including attempts in refusing paths. Bind fresh payload variables positionally to that occurrence. Use `generated` to test delivery. An effect-local `requires P` checks its parameters at each attempt. Prove enforcement across producers independently. An attempted send on a rolled-back path can still violate isolation.

<a id="traces"></a>

## One possible execution or every allowed one?

Fix the selected root, interpretation and free identities across a history. Local temporal claims range over boundaries where their fixed participants are live. A receiver already present begins at the start. A later receiver begins at its first live boundary. No scheduler fairness is assumed.

| Query                             | Meaning                                                                                          |
|-----------------------------------|--------------------------------------------------------------------------------------------------|
| `always P`                        | Every relevant reachable committed boundary satisfies P.                                         |
| `never P`                         | No such boundary satisfies P.                                                                    |
| `reachable P`                     | Some legal finite history has such a boundary satisfying P. Depth zero counts.                   |
| `for some step e of m: P`         | A reachable successful outer invocation matching m satisfies P over that occurrence.             |
| `for all step e of m: P`          | Check every such success. An empty set passes vacuously.                                         |
| `for all event e of Listen(s): P` | Inspect internal occurrences as well. The payload and both observations refer to the same event. |

An action variable selects a declaration. A step or event variable selects one occurrence. Evaluate a changing selector in its enclosing world and keep the selected identity fixed. Anchor changing reads in the body with `before e` or `after e`. Nested calls are never additional committed steps. Temporal prefixes consume a boundary predicate. No nested temporal search, recursion or unbounded liveness operators. For a finite entity or enum, expand binders over its fixed members. A universal protocol still needs an accepted invocation to demonstrate use.

![A reachable state and the step that reaches it](figures/reach.svg)

A closing step has an open entry and a closed exit. Starting closed already witnesses the state existential. A single closing path says nothing about eventual scheduling.

**One interpretation at a time.** Within a fixed implementation and configuration, `reachable P` means `!(always !P)`, equivalently `!(never P)`. All three temporal prefixes take the remaining expression through the enclosing delimiter. Write `reachable (P and Q)` for one shared boundary and `(reachable P) and (reachable Q)` for potentially different histories. Parentheses after `reachable` are ordinary grouping.

**Check the entire requirement in every admitted implementation and fixed configuration.** For `for all Latch(l): reachable l.~closedNow()`, each latch in each case needs a legal finite path from some admitted start. Paths may differ. An initially closed latch qualifies. This establishes neither recovery from every state nor eventual closure. Negate the formula within each interpretation before checking universal coverage. Never invert a report verdict.

A frame allowing closure also permits an implementation that always preserves an open latch unless other constraints exclude it. An optional unlisted action may refute safety in one implementation but cannot supply a route in implementations where it is absent. An admitted `environment` invocation of a declared action can supply a step. Establish the route, acceptance and relevant outcome in every case that relies on it. Multiple coordinated actions can suffice.

`pudding witness reach` exhibits one permitted path. Label any hypothetical dependencies. For a requirement, establish coverage beyond that example. Recheck after refinement. To refute reachability, validate an admitted counterexample configuration and establish absence of a path there, for example by induction. Exhausting a search bound alone yields `Inconclusive`.

<a id="migration"></a>

## A valid inventory change can still interrupt service

Consider migrating two uses of a cryptographic service. Treat approval as an externally supplied classification. The questions concern architecture, routing and continuity. Model each recorded use separately, with stable shared identities for service, team and purpose.

| Inventory | Row | Service | Team | Purpose | Class    |
|-----------|-----|---------|------|---------|----------|
| A         | 17  | Portal  | Ops  | Web     | Legacy   |
| A         | 41  | Portal  | Ops  | Batch   | Legacy   |
| B         | 83  | Portal  | Ops  | Batch   | Approved |
| B         | 89  | Portal  | Ops  | Web     | Approved |

```python
model Audit:
    closed enum Purpose: Web, Batch

    entity OldUse:
        attribute usedFor(self, p: Purpose) := opaque "Recorded purpose"

    entity NewUse:
        attribute usedFor(self, p: Purpose) := opaque "Recorded purpose"
        attribute approved(self) := opaque "Approved replacement"

    attribute matches(x: OldUse, y: NewUse) := opaque "Migration record"

    requires ~covered :=
        for all OldUse(x):
            for some unique NewUse(y): matches(x, y)

    requires ~accounted :=
        for all NewUse(y):
            for some unique OldUse(x): matches(x, y)

    requires ~preserved :=
        for all OldUse(x):
            for all NewUse(y):
                (y.approved() and (for all Purpose(p): x.usedFor(p) = y.usedFor(p))) if matches(x, y)
```

`audit.pudding` · Two observed populations in one snapshot. Supply the actual mapping and verify coverage and field presence separately. Finding a convenient mapping cannot validate the recorded one.

For these fixed rows the example projects out service and team, which are constant. In a multi-service audit require the same equality for those relationships and exactly one valid value per required field. Of sixteen possible relations, four give each old use one successor, two are bijections and only one preserves purpose. A missing Batch row on both sides escapes these checks without extraction coverage.

**Names in JSON observations.** For both `--world` and `--start`, use [canonical declaration IDs](#results) as keys under `entities` and `relations`. For example, list instance `x17` under `Audit.OldUse` and record the true tuple `["x17", "Purpose.Web"]` under `Audit.OldUse.usedFor`. The expected enum type permits either `Purpose.Web` or `Audit.Purpose.Web`. Reject bare `Web`, mismatched qualifiers and import aliases. Instance names are local to the supplied data.

### Check every allowed rollout

```python
entity Route:
    attribute ~newReady(self) := opaque "New endpoint available"
    attribute ~routedNew(self) := opaque "Traffic uses new endpoint"
    attribute ~oldReady(self) := opaque "Old endpoint available"

    attribute ~servingNew(self) := self.~routedNew() and self.~newReady()
    attribute ~servingOld(self) := !self.~routedNew() and self.~oldReady()

    state ~Available(self) where self.~servingNew() or self.~servingOld():
        pass

    ensures ~legacy :=
        (!self.~newReady() and !self.~routedNew() and self.~oldReady()) if first
        :: assumption "Each route starts on its ready old endpoint while the new one is unavailable."
    requires ~continuity := self.~Available()

    closed * changes Route.~newReady():
        Route.prepare changes Route.~newReady()
    closed * changes Route.~routedNew():
        Route.switch changes Route.~routedNew()
    closed * changes Route.~oldReady():
        Route.retire changes Route.~oldReady()

    action prepare():
        accepts if true
        changes only self.~newReady()
        ensures self.~newReady()

    action switch():
        rejects if !self.~newReady()
        accepts if self.~newReady()
        changes only self.~routedNew()
        ensures self.~routedNew()

    action retire():
        rejects if !self.~routedNew()
        accepts if self.~routedNew()
        changes only self.~oldReady()
        ensures !self.~oldReady()

ensures ~present := some Route if first
    :: assumption "At least one route exists when the rollout starts."
blocks * creates Route
```

`rollout.pudding` · Analyze each validated pair from a legacy start. The input model must establish the start and account for every change to these bits.

Read the bits as new ready, routed new, old ready. Start at 001 and aim for 110. Without guards all six orders of the three updates reach the target. Only prepare → switch → retire preserves service throughout. With guards, prepare cannot harm service, switch chooses a ready endpoint and retire disables only the unused endpoint. Refusals stutter. These cases cover all thirteen enabled action pairs on the four available valuations, including unchanged steps.

Bind each route to the validated old and new use. Check both endpoints against those rows and show that every real action projects to a listed change or preserves the projection. Cover shared infrastructure jointly. An unmodeled outage permits 111 → 011. A rollout that does nothing forever can remain safe. Completion requires separate progress assumptions.

<a id="proof"></a>

## Prove safety and check that success is possible

The state theory is many-sorted classical first-order logic with equality, live domains and relations. Interpret sets by membership and ordinary quantifiers by live guards. Expand finite catalogs only after establishing their closure. A fixed trace uses linked world copies plus occurrences. General safety needs an inductive argument or a complete exploration of the applicable state space. Z3 is the target solver. The semantics do not depend on its search limits.

![Base case, induction and rejection](figures/proof.svg)

Establish the base, then consider every enabled action and every permitted outcome. Refusal restores modeled state. Check its event restrictions separately.

Write T for types, definitions and justified fixed premises, Init for start conditions, I for the proposed invariant and Step for permitted changes including environment and stuttering. Let C describe an operation's outcomes. Generate distinct obligations.

| Judgment             | What must be established                                                                                                                                                                                                                                                                         |
|----------------------|--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| Link and consistency | One resolved design. Check the joint premises and `T ∧ Init` for a model before relying on implications. Check input validity independently.                                                                                                                                                     |
| Base                 | `T ∧ Init(s) ∧ ¬I(s)` has no model. Test start obligations with `first` true and `new` false.                                                                                                                                                                                                    |
| Preservation         | Seek `T ∧ I(s) ∧ Step(s,e,t) ∧ ¬I(t)` for every relevant change source. Include applicable guarantees in Step. Keep the goal being proved out of the exit assumptions. Check scoped arrival and transition rules on the appropriate pair.                                                        |
| Boundary goals       | Every possible successful outcome satisfies action goals, types and required results. Every refusal respects mandatory outcomes and restores the entry world. Check authority, bounds and event claims even on refusal. Establish inventory coverage independently of the claim being validated. |
| Feasibility          | For each eligible input and every permitted prior independent choice there is a legal continuation. Where success is owed, refusal cannot discharge feasibility. Otherwise a legal refusal can suffice. Also check whether a promised use has any live, accepted input.                          |
| Refinement           | Project onto the parent vocabulary. Retain required acceptance, rejection, guarantees, call constraints and goals. Recheck every inherited existential.                                                                                                                                          |
| Reachability         | Provide a linked path from an admitted start, including the right identities, enabled calls and intermediate observations. Check irreducible environment dependencies.                                                                                                                           |

**Keep the quantifiers in order.** Safety ranges over every allowed successor. A feasibility witness cannot narrow that check. For each admitted entry there must be a legal outcome. Earlier choices must work against every permitted later independent result. The language checks these contracts at the stated abstraction. It makes no claim that code can discover every fact mentioned in a formula. Add concrete interactions, results and evidence to establish a retrieval mechanism or a disclosure boundary.

A proof valid only at committed entries is partial support for an action goal. Establish the missing cases at every possible nested entry, or prove there are none. Report `Inconclusive` if coverage remains incomplete and no violation has been validated. A replayed violating return identifies the invocation and its enclosing call path.

Verify that the caller can handle every permitted callee result. Record guarantees used in its proof. A guarantee cannot erase an independently supplied observation or excuse a missing required outcome. Joint induction may use the candidate conjunction at entry. Accept dependent proofs only after establishing its base and preservation. Start-only constraints apply once, even when marked as assumptions.

A satisfying assignment to a negated obligation needs classification. A reachable counterexample refutes safety. A failed induction step alone may start in an unreachable world. A concretely replayed bounded trace establishes existence for the cases it covers. Lack of one within a limit proves no general absence. An abstract overapproximation can prove safety but may invent paths. Truth of an existential about the modeled relation does not guarantee occurrence in a deployed scheduler.

A failed induction step may start in an unreachable world. Seek stronger intermediate facts and prove their bases and preservation together with the goal. For example, if queues start empty, no new queues can appear, only pop may change the flags and pop refuses when empty, every queue stays empty. This strengthens a proof of consistency without assuming a new guarantee. Report the intermediate proofs and their dependencies.

**Inconclusive is a result.** Keep solver unknown, timeout, missing coverage, an unrealizable abstract witness and bound exhaustion distinct. Never turn them into satisfaction. Record proof direction, solver version, limits, root, correspondence and assumptions with every judgment.

<a id="evidence"></a>

## Bind a claim to the system it describes

A formula can be true in a model whose mapping to reality is wrong. A declaration receipt checks the claimed interface. A clause receipt concerns the corresponding logical or operational claim. A derived theorem can inherit support through its dependencies. Requiring a separate script for every inference would duplicate the argument.

```python
entity Job:
    pass

abstract entity Directory:
    abstract attribute ~listed(self, j: Job)
        :: requires evidence shell("verify-index", *, ...)

private entity Catalog(Directory):
    attribute ~listed(self, j: Job) := opaque "Catalog membership"
        :: evidence shell("verify-index", "catalog.json", "--jobs")
        :: evidence citation("catalog.py", 42, "job_id", "catalog")

    guarded action lookup(j: Job) returns Job:
        accepts if true
        changes nothing
        ensures result = j
            :: evidence shell("check-result", "Catalog.lookup")

        :: evidence shell("check-action", "Catalog.lookup")

    closes action *
        :: evidence exhaustive shell("list-api", "Catalog")

    :: evidence shell("check-entity", "Catalog")

requires implementation Directory
```

`evidence.pudding` · Illustrative helpers only. The last annotation belongs to Catalog. The check-action annotation checks the guarded action’s signature and access. The indented check under the postcondition concerns the result.

Attach `::` one indentation level beneath a completed single clause. At the end of a block, align it with the block's children to cover the header and effective interface, including resolved identity, parameter names and types, result, access, inheritance and substitutions. A header check never silently covers child behavior. On a direct-action inventory the header claims coverage by the union of the rows, so its receipt must bind the resolved row set too. Consecutive annotations accumulate. An attachment on an abstract slot can require evidence from its provider.

| Form                                                   | Acceptance rule                                                                                                                                                                                                                                                 |
|--------------------------------------------------------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `:: evidence shell("program", "arg")`                  | Trusted runner executes the literal argument vector from the declaring file's directory, without shell expansion. A zero exit alone records a sampled pass. Honor any reported failure or inconclusive result. Enforce a timeout and explicit execution policy. |
| `:: evidence exhaustive shell("inventory", "Catalog")` | Require a successful run and explicit checker confirmation of exhaustive coverage for the stated scope and mapping. A successful exit with missing or sampled coverage is inconclusive.                                                                         |
| `:: evidence citation("file", 42, "x", "y")`           | Check a pinned UTF-8 file relative to the declaring file. Require all nonempty strings on the same one-based line, case and whitespace preserved. Establishes textual presence only.                                                                            |
| `:: requires evidence shell("check", *, ...)`          | Match argument positions exactly. `*` consumes one argument. A final `...` accepts zero or more. `or` offers alternatives within a requirement. Meet all inherited requirements. Pattern matching alone cannot certify quality.                                 |
| `:: assumption "reason"`                               | Explain reliance on the attached claim. This annotation introduces no formula and cannot satisfy a required checker.                                                                                                                                            |

**Citations.** The built-in reader runs without shell execution trust. Restrict reads to authorized project directories after resolving relative paths and symbolic links. Block out-of-scope reads before accessing file contents. A passing citation can fulfill a matching `:: requires evidence citation(...)` obligation. It supplies no implementation coverage under `--require-evidence`. A failed or blocked citation prevents default acceptance.

**Exhaustive checks.** For example, a checker confirming exhaustive coverage returns zero and reports `{"version":1,"status":"pass","coverage":"exhaustive"}` in its result file. An explicit failure remains a failure regardless of coverage. An inconclusive check prevents acceptance and leaves the formal verdict intact. A reused receipt must contain the same confirmation.

Write a constraint with `ensures`. If it rests on an external assumption, indent `:: assumption` beneath it and explain the reliance. The verifier reports that dependency separately from the model verdict. Removing the annotation leaves the constraint in force. Withdrawing the claim removes the constraint. Annotating a `requires` clause leaves it a goal to prove.

```python
entity Package:
    attribute sealed(self) := opaque "Intake seal"
    ensures inspected := self.sealed()
        :: assumption "All packages pass intake inspection"
    requires compliant := self.sealed()

checks Package.compliant without Package.inspected
```

`support.pudding` · The proof of compliant uses inspected. Withdraw inspected and a live unsealed package becomes a counterexample.

A file-root `checks R without P` asserts a dependency. First establish R under the stated support, then remove P, regenerate dependent obligations and require a valid counterexample to R. If another proof succeeds the dependency assertion fails. Unknown remains inconclusive. Refer to named claims by qualified IDs without markers or parentheses. Use the CLI for exploratory withdrawal and witness queries.

### Evidence at the leaves of a proof

Under `--require-evidence`, follow a verified proof back to the premises it takes from the outside world. Each such premise needs adequate evidence. An inventory or declaration seal asserts completeness and needs confirmed exhaustive coverage of its scope. For `final`, attach this evidence to the entity header. A check of an enforced prohibition on subclassing can establish that bound directly. A logical theorem with no external premises needs no receipt. A derived conclusion needs no separate check when one verified proof has support for every external premise, transitively.

For example, evidence for Package.inspected above can support Package.compliant. The assumption annotation alone cannot. If another verified proof avoids inspected, that proof can support compliant independently. Report which proof supplies coverage. Circular dependencies alone supply none. For joint induction, check the external premises of the base and preservation proofs together.

Coverage of one goal leaves other obligations in scope intact. Enforce every explicit evidence requirement, every supplied check and coverage for every independently asserted claim in scope. A passing checker cannot replace a missing formal proof.

### Shared meaning and simultaneous facts

A state-clause receipt must cover the membership implication under the same resolved interpretation as the other checks. At observation 10 agent A has a writer for file 1 and approval for file 2. At 11 those files swap. A join on agent and time loses the file. A join on agent and file loses the time. Both produce spurious approval. One existential witness must share the same world and participants. Separate universal proofs may combine if their interpretation and coverage agree.

Support a derived state through its inputs. Independent membership may use a stored representation, reconstruction from a justified start and all relevant transitions, or an explicit assumption. Partial information suffices when every allowed completion supports the conclusion. If every real write must fall inside Writing, verify that coverage separately. If correspondence cannot be established, identify which deployment conclusions lose support.

### A fingerprint detects change

For an upper bound, show that a conservative set of possible actions within scope is contained in the allowed set. For an exclusion, check disjointness. Account for aliases, dynamic dispatch, callbacks, helpers, payloads and failed paths. A previously reviewed call graph can keep its shape while arguments change. A hash can recognize a reviewed input. It cannot establish correctness of the baseline or completeness of extraction.

| Review mode | What triggers additional review after rechecking the claim                                   |
|-------------|----------------------------------------------------------------------------------------------|
| `scoped`    | Relevant observations, arguments, targets or the grounds for excluding other paths change    |
| `graph`     | Also any resolved graph change in the inspected scope, including an unrelated formatter call |
| `source`    | Also any covered source or build change, including a comment edit                            |

Default to `--depth all --review graph`. Supply the normalized claim and designated build to the checker as context without changing its declared argument vector. A positive depth counts call edges from the subject. At a cutoff require a current summary, proof of confinement or an explicit gap. The review depth is independent of any solver trace bound. Even full traversal can leave a plugin unknown. Depth never changes direct versus tree semantics. A confirmed forbidden call is a violation at every review level.

Record stable claim and subject IDs, normalized claim, selected root and roles, runner version, settings, arguments, working directory, revision, inputs and digests, mapping, dependencies, coverage, assumptions, result, timestamp and failure detail. For policies bind the normalized actor and target expansion, ancestry, effective overrides, gates, exclusions, change inventories, conditions and authority semantics. Revalidate receipts with changed or insufficient bindings even if source text is unchanged. Retain comparable content alongside its digest. Revalidate affected observations after change. A weaker run cannot replace an approved stronger baseline. A reviewer can accept a compatible change after rechecking. Approval cannot erase a violation.

A failed, stale or unavailable check withdraws that route of support. Reopen affected inventories and recompute dependents while retaining independent proofs. A failed check does not establish the negation of its claim. Report a model proof separately from deployment correspondence. Parsing, importing, querying an existing report or inspecting a model never executes evidence commands.

### Reusing a receipt

By default `pudding check` runs every supplied check in scope. With `--reuse-receipts`, a prior passing shell check can stand for a new run only while execution remains authorized, the receipt is intact, all bindings and relevant inputs still match, and no later failed or inconclusive run supersedes it. The checker must explicitly attest that its input list is complete. Revalidate those inputs, including transitive dependencies and any scope changes such as newly discovered files. If freshness cannot be established, run the check again under the current execution policy. Missing trust still blocks it.

For example, a test of ten cases can identify every input that could affect its result. Reuse preserves its sampled coverage. Conversely, an exhaustive inventory that depends on an untracked live service needs a fresh run. In text and JSON distinguish reused receipts from new runs and preserve the original timestamp and coverage.

<a id="language"></a>

## Reading a source file

Source is UTF-8 and case sensitive. Use ASCII letters or underscore first, then letters, digits or underscore. A hyphen between letters is legal. `NUMBER` is a positive decimal line number. Outside strings `#` starts a comment.

**Indentation uses spaces only.** The first declaration starts at column one. Indent each nested block further than its parent, align siblings and dedent to an existing level. Blank and comment-only lines do not affect layout. The parser accepts any indentation width that respects these rules. `pudding fmt` writes four spaces per block level.

Literal tabs are legal only inside strings and comments. Double-quoted strings stay on one physical line and use JSON escapes. A literal horizontal tab and `\t` denote the same character. Escape all other control characters below U+0020. The formatter writes tabs in strings as `\t`.

`NL` ends a logical line. `IN` and `OUT` enter and leave an indented suite. End of file terminates the last line and closes suites. Continue an incomplete expression on a deeper line after `:=`, an operator, an open delimiter, a comma, `where` or a quantifier colon. Indent continuations beyond the logical line’s starting column. For a split state header, the body still indents relative to the declaration’s starting column. A header's final colon opens its suite. Use `pass` alone for an empty suite, before any annotations. A trailing annotation at child alignment attaches to the header. A further-indented annotation attaches to the preceding statement.

`ID` excludes the following reserved words. `empty` is contextual in a population expression and remains available as a member name.

``` grammar
Bool Set abstract accepts action after all always among and as assumption at attribute before binds blocks changes checks citation closed closes contains creates effect ensures enters entity enum environment event evidence except exhaustive fallible false final finite first for generated generates given guarded if implementation imports in includes invokes leaves model never new nothing of old only opaque or otherwise override pass permits private reachable rejects requires result returns self shell some state static step tree true unique uses where while without
```

The productions below define the surface grammar. Quoted tokens are literal. Brackets mean optional, braces mean repetition, parentheses group and vertical bars separate alternatives. Apply the context and precedence restrictions below to the recognized form. An occurrence of the same word in different contexts, such as `invokes`, takes its meaning from the enclosing production.

``` grammar
file       = { decl }
decl       = import | model | entity | enum | effect | fact | action | state
           | claim | policy | closure | link | "pass" end
           | "checks" path "without" path end
import     = "imports" path [ "as" ( ID | "*" ) ] end
model      = access [ "abstract" ] "model" ID body
entity     = access [ "abstract" | "final" ] [ "finite" ] "entity" ID [ "(" path ")" ] body
enum       = access "closed" "enum" ID ":" ID { "," ID } end
effect     = access "effect" ID params ( body | end )
access     = [ "private" | "guarded" ]
body       = ":" NL IN decl { decl } { note } OUT
link       = "includes" path end | "uses" path "as" path end
           | "requires" "implementation" path end
closure    = "closes" inventory end | "closed" inventory body
           | "closed" "*" verb pattern ":" NL IN
             ( "pass" end | entry { entry } ) { note } OUT
           | "closed" "*" "changes" location ":" NL IN
             ( "pass" end | change { change } ) { note } OUT
inventory  = "action" "*" | "entity" "*" "(" path ")"
entry      = actor verb pattern end
```

``` grammar
change     = pattern "changes" location end
location   = ref "." "~" ID arguments
```

``` grammar
fact       = [ "abstract" ] [ "static" ] "attribute" name params
             [ ":=" ( "opaque" STRING | expr ) ] end
           | "given" [ "static" ] name ":" ( "some" "unique" | "all" )
             binder [ "where" expr ] end
state      = [ "abstract" ] "state" name params [ "where" expr ] body
claim      = ( "requires" | "ensures" )
             ( [ "static" ] name ":=" expr | expr ) end
action     = access [ "abstract" | "override" ] [ "static" ] "action" ID params
             [ "returns" type ] ( ":" NL IN clause { clause } { note } OUT | end )
name       = [ "~" ] ID
path       = ID { "." ID }
type       = element | "Set" "[" element "]"
element    = path | "Bool"
params     = "(" [ param { "," param } ] ")"
param      = "self" | ID ":" type
binder     = element "(" ID ")"
```

``` grammar
clause     = claim | policy | "pass" end | ( "accepts" | "rejects" ) "if" expr end
           | "returns" ( "some" ID ":" element | "all" binder )
             [ "where" expr ] [ "if" expr ] end
           | "changes" ( "nothing" | "only" loc { "," loc } ) end
           | [ "binds" ID ":" ] "invokes" [ "fallible" ] arm [ "otherwise" arm ] end
           | "generates" arm end
           | ( "invokes" | "generates" ) pattern "only" "while" expr end
           | ( "invokes" | "generates" ) "only" patterns [ "among" patterns ] end
           | "never" ( "invokes" | "generates" ) patterns end
arm        = ref args [ "while" expr ]
loc        = location | "new" ( path | "(" "result" ")" )
args       = "(" [ expr { "," expr } ] ")"
arguments  = "(" [ target { "," target } ] ")"
target     = "*" | expr
patterns   = pattern { "," pattern }
pattern    = ref [ arguments | "." "*" ] | "*"
ref        = ( ID | "self" | "result" ) { "." name }
```

``` grammar
policy     = ( "permits" | "blocks" ) ( rule end | ":" NL IN rule end { rule end } { note } OUT )
rule       = source verb selector [ "at" ref ]
           | "tree" verb selector
verb       = "creates" | "invokes" | "generates"
actor      = pattern | "environment"
source     = actor | "(" actor "except" actor { "," actor } ")"
selector   = pattern | "(" pattern "except" patterns ")"
```

``` grammar
expr       = disj [ "if" expr ]
disj       = conj { "or" conj }
conj       = relation { "and" relation }
relation   = compare | pattern "invokes" pattern
compare    = timed [ ( "=" | "!=" | "contains" ) timed ]
timed      = unary [ ( "before" | "after" ) ID ]
unary      = "!" unary | "(" expr ")" | ref [ args ] | "~" ID [ args ]
           | "true" | "false" | "first" | "empty"
           | ( "new" | "old" | "enters" | "leaves" ) "(" expr ")"
           | ( "always" | "never" | "reachable" ) expr
           | "generated" path args | quant
quant      = "for" ( "all" | "some" [ "unique" ] ) domain ":" expr
           | "some" path
domain     = binder | "self" | "action" ID [ "in" ref ]
           | "step" ID "of" pattern | "event" ID "of" path "(" [ ID { "," ID } ] ")"
```

``` grammar
end        = NL [ IN note { note } OUT ]
note       = "::" ( "assumption" STRING | "evidence" [ "exhaustive" ] check
             | "requires" "evidence" check { "or" check } ) NL
check      = ( "shell" | "citation" ) "(" value { "," value } ")"
value      = STRING | NUMBER | "*" | "..."
```

### Context and disambiguation

- Use an optional access modifier, then at most one of `abstract` and `final`, then optional `finite`, then `entity`. For example, `private final entity Account:` and `final finite entity Web(Server):` are valid headers. Ordinary and finite entities cannot extend each other. Only concrete entities can be final. Check the resolved parent even when qualified or imported.
- Imports are file-level. Models can nest at file or model scope. Entities, enums, effects and `requires implementation` belong to the enclosing file or model. Use `uses C as R` at file, model or entity scope. R must name an abstract entity or model. Put action seals inside the owner and descendant seals alongside the family. Direct-action inventories may appear at file, model or entity scope. Resolve their patterns against the active design. Placement supplies no policy authority.
- A file can contain named claims, dependency checks and root policy. A model or ordinary entity can own attributes, views, actions and claims. States belong to ordinary entities. Model members have no instance receiver. Explicit `static` is for entity members. A finite entity admits static declarations and role bindings only. An abstract declaration needs an abstract owner. Only an abstract attribute omits its right side. Only an abstract action may omit its suite.
- `self` as a formal parameter occurs once at the start of instance attributes and states. Actions receive it implicitly. Other parameters need names and types. Names are unique within a namespace. Reject shadowing, ambiguous unqualified lookup, overloading and duplicate slots except for explicit overrides or slot fulfillment. Match declaration paths before resolving projections. A predicate read requires parentheses. A `given` read takes none.
- Require named `:=` claims at file, model and entity level. Action and state bodies admit anonymous `requires` and `ensures`. States additionally admit policy. Effect suites admit policy and anonymous requirements at emission. Policies and evidence may qualify eligible declarations under their ownership rules. `tree` is available only on action blocks. Grouped inventory bodies accept only members of the specified kind.
- Require Boolean formulas for conditions and compatible element types for equality, return sets and membership. Calls in action clauses need actual arguments, including `()` for arity zero. `*` is a pattern, never a value. `some T` is population existence. `unique` modifies an ordinary existential binder only. `for all self` is the static receiver binder. Reject return clauses on void actions, unavailable results and parameter count mismatches.
- Member selection binds tightest, followed by negation, observation suffixes, comparison or membership, relational `invokes`, `and`, `or`, then `if`. Parenthesize mixed selector and Boolean expressions. `B if A` means A implies B and groups right. Quantifiers and temporal prefixes consume the remaining formula up to the enclosing delimiter. In a return filter the outermost `if` starts the case. Parenthesize implication within the filter.
- In a formula `invokes` relates selectors. At clause start it requires a direct call except in the two upper bounds `invokes only …` and `invokes … only while P`. `never` before a contract verb introduces a prohibition. Use `binds` only on positive invocations. Validate all selectors after substitution. Effect patterns must name effect families. Only evidence requirements admit wildcard arguments or alternative check patterns. A literal shell command needs a nonempty executable and string arguments. A literal citation requires a filename, one positive line number and at least one nonempty text argument. The exhaustive qualifier applies to shell checks.

<a id="results"></a>

## Ask a question and inspect its support

The following is the target `pudding` interface. The entry file defaults to `main.pudding` in the working directory. Analyze the whole entry by default. Use `--model M` to select a named model as the design. Reject an unknown name or any other declaration kind. Resolve positional targets within that design. Reject inactive, unknown or ambiguous targets.

In `pudding check [entry] [target] [--model M]`, the target narrows the obligations requested. Keep the same participants, policies, substitutions, premises and transitive prerequisites. A model targets its lexical contents, an entity its applicable obligations including actions, an action its contract checks and goals, and a claim its own obligation. With no target check the entire active design, including included models. Report the design and target separately. A focused pass certifies only the requested scope.

`pudding check Production` checks Production’s obligations in the file design. A sibling entity can participate. `pudding check --model Production` checks the deployment composed by Production. A formula that still refers to an inactive sibling is a link error.

Use qualified declaration IDs without markers or parentheses. For imported declarations prefix the lexical path with the canonical module path. For example, importing `services as svc` and including `svc.Operations` in Production preserves the ID `services.Operations.Billing.Ledger.summary`. Reports and evidence records use the full ID. CLI commands prefer an exact ID, then accept a unique suffix of whole path components such as `Ledger.summary` among eligible active declarations. On ambiguity list the matching IDs. Source lookup still follows lexical names and imports.

For an anonymous clause append `#kind[n]` to its owner’s ID. Count from 1 in source order among all clauses of that kind in the declaring body, including named clauses. If the first requirement is named and the second anonymous, the second still uses `#requires[2]`. Match evidence by resolved context and normalized content. An ordinal alone cannot establish a match.

A witness target names a predicate or the formula of a named claim, never an additional premise. Request concrete receiver bindings or report witnesses with their identity assignments. Reject ambiguity.

``` grammar
pudding scope --model Production --diff baseline
pudding check Production --json
pudding check --model Production --open-inventories
pudding check --model Production --depth 3 --review graph
pudding check --reuse-receipts
pudding check queue.pudding Queue.push
pudding check jobs.pudding --world production.json
pudding check jobs.pudding --start production.json
pudding explain Audit.covered
pudding receipts Catalog.lookup
pudding witness snapshot exposed
pudding witness reach complete
pudding why-not Assistant.noPII
pudding ways Assistant.noPII --supports --all
pudding ways DatabaseStorage --routes
pudding check Assistant.noPII --without Relay.block
```

| Command or option                              | Required behavior                                                                                                                                                                                                                                                                                                           |
|------------------------------------------------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `scope`                                        | Resolve ownership, participants, role choices, policies and expanded selectors. Show shorthand expansion, inherited access, gates opened or excluded, change sources and remaining barriers. Diff against a saved baseline, including newly matched members and changed routes even when another rule masks the difference. |
| `check`                                        | Check linking, consistency, feasibility, goals, evidence policy and coverage. A claim target retains its transitive prerequisites. `--syntax-only` stops after static validation, with no evidence or solver.                                                                                                               |
| `check --world FILE`                           | Audit a standalone snapshot for consistency and applicable goals. No start or history is implied. Report goals needing other observations as inapplicable.                                                                                                                                                                  |
| `check --start FILE`                           | Check the supplied initial observation, including `first` conditions, and every permitted evolution from it. Start coverage places no bound on future arrivals.                                                                                                                                                             |
| `check --reuse-receipts`                       | Reuse eligible [evidence receipts](#evidence) per check. All evidence requirements still apply.                                                                                                                                                                                                                             |
| `witness snapshot`                             | Exhibit a consistent world satisfying the named snapshot predicate. No history or assumption is added.                                                                                                                                                                                                                      |
| `witness reach`                                | Exhibit an allowed start and linked trace to the selected predicate. Depth zero counts. Report actual steps for a crossing.                                                                                                                                                                                                 |
| `explain` and `receipts`                       | Show a dependency graph from requirement through definitions, contracts, permissions and closure to support or missing evidence.                                                                                                                                                                                            |
| `why-not`                                      | Show a counterexample or unresolved obligation. Suggest minimal additional conditions from an explicit candidate set. Recheck consistency, feasibility, other goals and witnesses. Never suggest assuming the goal.                                                                                                         |
| `ways`                                         | Distinguish logical supports from operational routes. Claim completeness only for a finite exhausted candidate set. Summarize cycles, limits and unexplored alternatives.                                                                                                                                                   |
| `--without ID`                                 | Establish a baseline then remove the named support and recompute dependencies. Distinguish a counterexample, surviving alternative proof and unknown.                                                                                                                                                                       |
| `--open-inventories`                           | Repeat without action seals, descendant seals or direct-action inventories. Retain grants, blocks, action contracts, enum values and independent proofs. Show which conclusions lose support.                                                                                                                               |
| `evidence`, `report run.json`, `fmt . --check` | Run authorized checks alone, read a historical report without rerunning it, or compare formatting without edits.                                                                                                                                                                                                            |

`--json` and `--format json` select structured output. `--output run.json` saves it. Keep progress on standard error. Report source spans, IDs, selected revisions, substitutions, assumptions, proof dependencies, solver limits, evidence status and projected counterexamples separately. An agent must be able to distinguish an invalid model from a valid model with incomplete correspondence.

| Verdict      | Meaning                                                                                                                                                                        |
|--------------|--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| Satisfied    | Established within recorded scope. Show vacuity and any conditional dependencies.                                                                                              |
| Violated     | A validated countermodel or reachable execution refutes the obligation.                                                                                                        |
| Conflicted   | Inconsistent premises, incompatible contracts or an impossible required continuation.                                                                                          |
| Inconclusive | The analysis ran without a decisive proof or validated refutation. Report the reason, such as induction failure, exhausted search bounds, solver unknown or an actual timeout. |
| Unsupported  | The requested construct or analysis has no implementation for this case.                                                                                                       |

Both unresolved verdicts fail default acceptance. Keep missing or failed evidence separate from the logical verdict.

Default acceptance needs consistent starts, established realizability of active abstract entities, feasible promises, proved obligations and passing dependency checks. Every supplied check must pass, by fresh execution unless eligible reuse is requested. Enforce explicit evidence requirements. Report reliance on assumptions separately. Zero applicable goals can pass when all other checks succeed. Report the count and any empty witness domains. Never report usability from a vacuous universal.

**Snapshot applicability.** A consistent snapshot with zero applicable goals exits 0 if all other applicable checks pass. In text and JSON report the counts separately and explain each inapplicable goal. For example, `requires ~seeded := some Job if first` needs an initial world. With only that goal, `--world` reports 0 applicable and 1 inapplicable. Under `--start` the goal applies. Missing data for an applicable goal cannot make it inapplicable.

**Acceptance requires conclusive feasibility.** Prove each applicable action obligation for arbitrary admitted inputs and populations. Exhaustive finite reasoning qualifies when its coverage is itself established. A search limit alone cannot establish coverage. If only bounded checks succeed, report the affected actions, tested bounds and unresolved feasibility as `Inconclusive`. A full `pudding check` then exits 1 without acceptance, even with zero goals. Preserve independently proved goals. An action conflict needs a validated reachable case and proof that no legal continuation works.

- `--no-assumptions` rejects reliance on explicitly assumed claims. Check for an independent proof before rejecting the result.
- `--require-evidence` requires justified implementation correspondence for every claim in scope. A supported derivation can cover a conclusion. An assumption alone cannot supply evidence.
- Warn once with `W3004` (`redundant-local-grant`) when every contribution of a nonempty active grant already follows from local access alone. Show which other local actors remain eligible. Skip partial, mixed, dormant and uncertain cases. Reserve W3004 for protected gates. A grant opening another needed gate is useful. Never infer redundancy just from a block or overlapping grant.
- Report known paths by which an actor can influence a condition on its own access, including calls to helpers and changes to inputs of derived conditions. A possible influence need not suffice to make the condition true.
- Warn with `ineffective-exception` when an actor explicitly excepted from a grant retains the action through local defaults despite applicable blocks. Show a surviving case under the same state condition. Access in another state or general public access alone is insufficient. Check mixed grants too.
- Warn with `ineffective-grant` for a nonempty active grant that intrinsically contributes no gate admission, unless a more specific warning covers it. Account for unlisted actions and descendants. Silence is appropriate if a possible member could use the grant.
- `pudding check` reports warnings by default. Use `--fail-on-warning all` or select a type by code or name, e.g. `--fail-on-warning W3001` or `--fail-on-warning partial-grant`. Repeat for the union of selections. An unknown selector is a usage error (exit 3). A match fails acceptance (exit 1) while preserving diagnostic codes and formal verdicts. Invalid source still takes precedence over a warning (exit 2).
- `--offline` skips evidence and produces a model-only preview without acceptance. It conflicts with `--require-evidence`. Label the preview in text and set `acceptance.mode.offline` to true and `acceptance.accepted` to false in JSON, even when the formal check passes.

For example, let C close the route inventory, D block direct storage, R remove a relay, and F forbid the relay from storing. If these are the only two known routes and unknown routes may store, safety is exactly `C and D and (R or F)`. There are two minimal supports. Removing R while F holds should preserve the proof. A single solver explanation need not list both.

Exit 0 means success for the requested command, 1 a failed gate or absent requested witness, 2 invalid source, 3 usage or environment failure and 4 an internal error. A report reader's success says only that it rendered the saved result.

| Request                | Exit on a valid request                                                                                                                          |
|------------------------|--------------------------------------------------------------------------------------------------------------------------------------------------|
| `explain` or `why-not` | 0 when the explanation is delivered, including for a violated or unresolved goal.                                                                |
| `ways --supports`      | 0 when a verified proof is reported, even with no external premises. 1 when no proof is established. Preserve the reason.                        |
| `check --offline`      | 0 when the formal preview passes, 1 when it fails. For an acceptance gate use a full check and require `acceptance.accepted` in the JSON report. |

<a id="acceptance"></a>

## What an implementation must distinguish

A conforming implementation must preserve the judgments below. It must report an explicit limitation where analysis is incomplete. A search limit cannot weaken the language. The examples specify the target for implementation planning. The existing research tools check selected aspects only.

| Change one thing                                                                            | Required distinction                                                                                                                                                       |
|---------------------------------------------------------------------------------------------|----------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| Supply one conforming implementation and a second faulty one                                | Reuse the first proof for realizability if it covers the interface. Still report the second implementation’s failure.                                                      |
| Rename an import, then include another grant source                                         | Identical proof after renaming. Recompute active authority after inclusion.                                                                                                |
| Add a grant to a private action from a sibling action                                       | Reject the issuer even when it belongs to the same entity. Accept a matching grant declared directly by the owner.                                                         |
| Block all external invocations of Server                                                    | Check for a broker inside the design. A local helper with no admitted path cannot start independently.                                                                     |
| Add a private action and grant one local actor access                                       | Other local actions still pass its gate. Block all except the intended actor to restrict them.                                                                             |
| Place two actors beside a private entity in a model                                         | Both pass the entity gate. Its private members still need separate admission. File siblings and included models gain no such local access.                                 |
| Move a guarded grant or a block from a composition to an unrelated observer                 | Reject both. Accept both from a model including the two participants. A matching block wins.                                                                               |
| Add an early failed attempt before a required ready delivery                                | The selected `while` can still hold. The corresponding `only while` excludes this trace even if no early delivery survived.                                                |
| Call two helpers on the same input and have only one deliver an effect                      | The caller can count the delivery. The other helper cannot. A later outer refusal exports no delivery.                                                                     |
| Add an action under a grant to `invokes self`                                               | Show the newly matched action in the scope diff. Check other gates and blocks.                                                                                             |
| Restrict an owner grant to the enclosing gate with `at self`                                | Preserve admission there. Remove its contribution at the private action gate.                                                                                              |
| Add a private action to a destination wildcard issued by an external caller                 | Preserve valid grants, exclude the new private gate and emit W3001. Naming that private gate directly is invalid. Promoting W3001 fails the check without changing access. |
| Observe a direct change by an unlisted action                                               | Report a violation of the corresponding complete change inventory. Withdrawal of evidence alone leaves a coverage gap.                                                     |
| Delete a queue update guarantee                                                             | Expose a successful transition with both flags true. A frame that prevents every repair can instead make acceptance impossible.                                            |
| Add a second approval under another file or version                                         | Keep identities together. Separate witnesses cannot discharge a joint obligation.                                                                                          |
| Replace the quarantine promise with mandatory entry                                         | A repeated flag cannot succeed, even though first flagging remains possible.                                                                                               |
| Add a rejection to a parent `pass`, then replace the parent body with `accepts if true`     | The first override is valid. The second conflicts on a reachable rejecting input.                                                                                          |
| Demand a result from an empty population with no births                                     | With `accepts if true` the promise is infeasible. With both outcomes open only refusal remains.                                                                            |
| Allow a primary refusal with a bad backup                                                   | Check backup activation and result identity independently. An irreversible delivery precludes atomic refusal.                                                              |
| Introduce a dynamic target or add an unrelated call                                         | Unknown targets need coverage. A proved unrelated addition may require review without being a violation.                                                                   |
| Request reuse after a checker lists one unchanged input without declaring the list complete | Run the check again. Even an exhaustive result alone cannot establish freshness.                                                                                           |
| Extend a final parent in its own model or through a qualified name                          | Reject the declaration. With finality removed, consider legal outside descendants even behind a private parent boundary.                                                   |
| Invoke an inherited action through a base-typed alias on a Bank.Safe                        | Match `Bank.*` in the policy, inventory and contract alike. Changing the receiver to a plain outside Box removes that match.                                               |
| Run an `exhaustive` checker that exits zero without reporting coverage                      | Evidence is inconclusive. An ordinary check with only a zero exit would pass as sampled.                                                                                   |
| Match a citation against a comment containing the requested text                            | The citation can pass. The behavioral claim still needs independent coverage under `--require-evidence`.                                                                   |
| Issue a replacement while another key is Lost                                               | A Lost-state block on `Desk creates self` tests the new key. A block on `Desk creates Key` tests existing keys.                                                            |
| Make two writers individually safe and then merge their outputs                             | Verify the merge explicitly. Independent branch checks do not establish the merged invariant.                                                                              |
| Remove the only path to the target                                                          | A safety theorem may survive. A promised reachable witness must be rechecked.                                                                                              |

### Consolidation decisions and limits

Use one choice per ordinary role, receiver-free model members, explicit roots, direct call bounds, tree-wide effect and change bounds, attempt-based event quantification and atomic refusal. Implementation mapping and coverage are obligations at the deployment boundary. Open questions concern how to bind observations across tools, verify policy enforcement across independently owned overrides and establish coverage for opaque plugins. Report missing deployment support separately from the model proof.

Concurrent interleavings, timing guarantees, unbounded arithmetic, string operations, deletion, recursive execution, partial failure with escaped effects and progress under fairness have no built-in semantics. Represent the relevant distinctions explicitly, such as two local copies and a merge, a returned failure with a delivery, or a deadline with observable ticks. If that abstraction loses the property, require a model extension.

Pudding · Language version 0.1 · Draft specification · [Back to the beginning](#top)
