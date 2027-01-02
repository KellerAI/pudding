# Limitations

**A limitation never turns a verdict into `Satisfied` and never changes what the language means.** When the verifier cannot decide something, it says `Unsupported` or `inconclusive`, names a code from this page, and the run is not accepted. [`semantics.md`](semantics.md) states the meaning; this page states where the tool falls short of it.

**Defects of the verifier can break this rule.** The open ones are under [Known defects](#known-defects). A defect is different from a limitation, because nothing in the report shows it.

Two things to know when reading a report:

- **`Unsupported` means that the tool could not decide.** It does not mean that the design is wrong, nor that it is right.
- **A `reachable` claim is never reported as `Violated`.** The tool proves it or says `Unsupported`, even where the claim is false; see [below](#reachable-and-other-implementations).

A code appears in three places:

- next to a claim, as `limitation L-…`, with the verdict `Unsupported`;
- in brackets behind the detail of `consistency` or `feasibility`, whose status is then `inconclusive`;
- in the note of `pudding witness` or of a route in `pudding ways --routes`, where it says why nothing was found.

"Tool" below means that a better version of `pudding` could decide the case. "Inherent" means that no version could, or that the language asks for this answer.

| Code | In short | Tool or inherent |
| --- | --- | --- |
| [`L-steps`](#l-steps) | A form of claim or action that is not analyzed | Tool |
| [`L-induction`](#l-induction) | No proof, and no history that breaks it | Partly inherent |
| [`L-bound`](#l-bound) | Nothing found within the bounds on histories, or no way found to decide it | Tool |
| [`L-scope`](#l-scope) | No proof, and no example with this few objects | Tool |
| [`L-solver`](#l-solver) | Z3 gave up or ran out of time | Partly inherent |
| [`L-constraint`](#l-constraint) | An `ensures` could not be used | Tool |
| [`L-binding`](#l-binding) | Reads a `given` whose unique match is not established | Inherent (language rule) |
| [`L-conflict`](#l-conflict) | Would hold only because something is impossible | Inherent (language rule) |
| [`L-assumption`](#l-assumption) | Proved only with a marked line, under `--no-assumptions` | Inherent (asked for) |
| [`L-coverage`](#l-coverage) | The observations leave it open | Inherent in the data |
| [`L-replay`](#l-replay) | A counterexample failed its own check | Defect |
| [`L-internal`](#l-internal) | The verifier failed | Defect |

The codes are defined in `crates/pudding-verify/src/result.rs` (`Limit`). The examples are in [`tests/limitations/`](../tests/limitations), and the test suite checks their verdicts. Run them from that directory, and the commands that name a longer path from the top of the repository.

## Bounds

A proof covers any number of objects and steps. Counterexamples, witnesses and, unless the report says that it is proved, feasibility are searched within bounds:

| Bound | Default | Flag |
| --- | --- | --- |
| Objects per concrete type | 3 | `--scope N` |
| Outer steps in a history | 3 | `--steps N` |
| Time per solver query | 10 s | `--timeout MS` |

By default a query about steps gets less: 4 s for a proof and 5 s for a search. A shorter `--timeout` holds for all queries, and a longer one lengthens all of them in proportion.

The time of one `--timeout` is also what a run spends in total on queries that Z3 does not answer. After that each query gets only a fortieth of its limit. What is lost is reported as undecided. Queries that are answered do not count, so a large model can still take longer. Because this is measured time, a verdict near the limit can differ on a slower machine; it is then `Unsupported`, never wrong.

A bounded search that would not fit into memory is not started. It has room for 2,000 objects in one world, 50,000 rows of one relation, and 100,000 copies of what the quantifiers of one formula contain. The formula of one history may have 2,000,000 terms, which is estimated before a step is built and checked while it is. The report then says `L-scope`, for the goals that needed this search and for no others: what is proved stays proved. `--depth` is not a bound of the search. It is the review depth handed to evidence checkers.

## L-steps

**Meaning.** The claim or action has a form that the analysis of steps does not handle.

**When.** One claim mixes "some history" (`reachable`, `for some step`) with "every history" (`always`, `never`) or with the state at the moment; or a history that a `reachable` claim asks for exists, but not every implementation of the design has to allow it ([more](#reachable-and-other-implementations)).

```pudding
entity Door:
    attribute ~shut(self) := opaque "Shut"

    action close():
        changes only self.~shut()
        ensures self.~shut()

requires ~mixed := for all Door(d): (reachable d.~shut()) and d.~shut()
```

```console
$ pudding check L-steps.pudding
  Unsupported  mixed [goal]  (L-steps.pudding:8:1)
      limitation L-steps: it mixes what some history reaches with what is true at the moment
```

**What to do.** Write one claim per kind. Here, `reachable d.~shut()` alone is `Satisfied`, and `d.~shut()` alone is `Violated`.

**Tool.**

**Some object that something can happen to** (`L-steps`). `for some Door(d): reachable d.~shut()` asks for a door in every configuration, and a start may have none. The tool shows one history and cannot prove this. If one possible history with such a door is what you mean, write `reachable (for some Door(d): d.~shut())`, which does not depend on the current world and takes no `~`.

## L-induction

**Meaning.** The proof fails at some step, but no history from an admitted start was found that takes it.

**When.** The usual cause is a goal that is true but too weak to prove itself: the failing step starts in a world that never comes about. The report shows that step as `unreached counterexample`. It is not a counterexample. The other cause is a real violation beyond the bounds.

```pudding
entity Safe:
    attribute ~armed(self) := opaque "Armed"
    attribute ~open(self) := opaque "Open"

    ensures ~start := (!self.~armed() and !self.~open()) if (first or new(self))
    requires ~stays := !self.~open()

    closed * changes Safe.~armed():
        pass
    closed * changes Safe.~open():
        Safe.release changes Safe.~open()

    action release():
        rejects if !self.~armed()
        changes only self.~open()
        ensures self.~open()
```

```console
$ pudding check L-induction.pudding
  Unsupported  Safe.stays [goal]  (L-induction.pudding:6:5)
      unreached counterexample: inconclusive: self = safe1; before: safe1, with Safe.~armed(safe1), then Safe.release on safe1() [Safe.open(safe1) := true]; the first world meets the constraints, but it is not known to be reachable
      limitation L-induction: Safe.release may break it, but no history of up to 3 steps and 3 objects per type does so
```

**What to do.** Look at the first world of the unreached counterexample and state as a goal why it cannot happen. With `requires ~neverArmed := !self.~armed()` added, both goals are `Satisfied`, because goals are proved together. If the violation may be real, raise `--steps` or `--scope`.

A state that blocks calls of its own entity's actions is another case. Inside an action of that entity the tool does not use that the state still holds between the single acts of the action, so "a locked door stays as it is" is `Unsupported` as an action goal. Add the state as a guard (`rejects if self.~Locked()`), or state the result as an `ensures`.

The same happens with guarantees of callees. An action that calls `s.ask() otherwise s.fix()`, where both guarantee that `s` is ready, may do more after the call. The tool does not show that this keeps `s` ready. State it as an `ensures` of the caller.

**Partly inherent.** The tool does not invent missing invariants. A better tool would find some of them; none finds all.

## L-bound

**Meaning.** A search ended without a result, and that proves nothing.

**When.**

- No history within the bounds reaches what `reachable`, `for some step` or `pudding witness reach` asks for.
- A claim that some history exists cannot be settled by the histories tried, because of undeclared descendants or [stored facts](#existence-claims-beside-stored-facts-that-never-change).
- Feasibility of an action was not decided, for example because it can only finish with the help of an action that its contract does not call.
- A required call may, through further calls, leave something behind after which the caller cannot finish. The contract of the callee allows it, and the tool does not show a history in which it happens. Give the callee a narrower frame or an `ensures`, or let the caller repair it.

```pudding
entity Light:
    attribute ~one(self) := opaque "Stage one"
    attribute ~two(self) := opaque "Stage two"
    attribute ~three(self) := opaque "Stage three"
    attribute ~four(self) := opaque "Stage four"

    ensures ~start :=
        (!self.~one() and !self.~two() and !self.~three() and !self.~four()) if (first or new(self))
    # Each stage needs the one before to be committed. Otherwise one operation could go through all of them.
    ensures ~afterOne := old(self.~one()) if enters(self.~two())
    ensures ~afterTwo := old(self.~two()) if enters(self.~three())
    ensures ~afterThree := old(self.~three()) if enters(self.~four())

    action a():
        accepts if true
        changes only self.~one()
        ensures self.~one()
    action b():
        accepts if self.~one()
        rejects if !self.~one()
        changes only self.~two()
        ensures self.~two()
    action c():
        accepts if self.~two()
        rejects if !self.~two()
        changes only self.~three()
        ensures self.~three()
    action d():
        accepts if self.~three()
        rejects if !self.~three()
        changes only self.~four()
        ensures self.~four()

    closes action *

closes entity *(Light)
requires ~finishes := for all Light(l): reachable l.~four()
```

```console
$ pudding check L-bound.pudding
  Unsupported  finishes [goal]  (L-bound.pudding:37:1)
      limitation L-bound: no history of up to 3 steps and 3 objects per type was found for l = light1; this is no proof that there is none
```

**What to do.** Raise `--steps` or `--scope`. With `--steps 4` this goal is `Satisfied`.

**Tool.** Every search needs some bound, so a claim that no history exists should be written with `never`, which is proved without one.

## L-scope

**Meaning.** There is no proof, and no world with so few objects settles the question.

**When.** The constraints need more objects than `--scope` allows. Then `consistency` is inconclusive as well. Feasibility also reports this code when an action belongs to an abstract entity without any descendants, or is abstract without an implementation, and none could keep its contract: no input can occur yet, but the contract has to change.

```pudding
entity Item:
    attribute big(self) := opaque "Big"
    attribute red(self) := opaque "Red"

closes entity *(Item)

ensures ~bigRed := for some Item(i): i.big() and i.red()
ensures ~bigOnly := for some Item(i): i.big() and !i.red()
ensures ~redOnly := for some Item(i): !i.big() and i.red()
ensures ~neither := for some Item(i): !i.big() and !i.red()

requires ~lacking := !(for some Item(i): i.big() and i.red())
```

```console
$ pudding check L-scope.pudding
  consistency  inconclusive: only worlds with more than 3 objects per type could satisfy the constraints (L-scope)
  Unsupported  lacking [goal]  (L-scope.pudding:12:1)
      limitation L-scope: a start may break it, but none with up to 3 objects per type does
```

**What to do.** Raise `--scope`. With `--scope 4` a start exists and the goal is `Violated`.

The code also stands where a search is not possible at all because it would be too large: `--scope` is very high, a relation has very many arguments, or many quantifiers are nested. The limit is at about ten nested quantifiers over a type with three objects. Then lower `--scope`, or name parts of the formula in goals of their own.

**Tool.**

## L-solver

**Meaning.** Z3 answered `unknown` or ran out of time.

**When.** Mostly with chains of quantifiers over one type, such as orders and "for every one there is another".

```pudding
entity Event:
    attribute precedes(self, e: Event) := opaque "Happened before"

    ensures irreflexive := !self.precedes(self)
    ensures ~transitive :=
        for all Event(b):
            for all Event(c): self.precedes(c) if (self.precedes(b) and b.precedes(c))
    ensures ~alwaysLater := for some Event(b): self.precedes(b)

requires ~noEvents := !(some Event)
```

```console
$ pudding check L-solver.pudding
  Unsupported  noEvents [goal]  (L-solver.pudding:10:1)
      limitation L-solver: the solver could not decide: timeout
```

**What to do.** Try a larger `--timeout` or another `--seed`, or state intermediate facts as goals of their own. A longer timeout does not help in this example.

**Partly inherent.** The example is true only because every population is finite. An unbounded proof also covers infinite worlds, where it is false, so it cannot succeed. Other cases may be decided by a faster or luckier solver.

## L-constraint

**Meaning.** Some `ensures` could not be used. A counterexample might violate it, so the tool does not present one.

**When.** The constraint reads a singular `given` that is not established everywhere.

```pudding
entity Principal:
    attribute ~active(self) := opaque "Active"

entity Job:
    attribute ~ownerIs(self, p: Principal) := opaque "Ownership"
    given ~owner: some unique Principal(p) where self.~ownerIs(p)

    ensures ~start := (for some unique Principal(p): self.~ownerIs(p)) if (first or new(self))
    ensures ~ownerActive := self.~owner.~active()
    requires ~someActive := for some Principal(p): p.~active()
```

```console
$ pudding check L-constraint.pudding
  consistency  passed: a start exists, for example with no objects
  Unsupported  Job.owner#given [given]  (L-constraint.pudding:6:5)
      limitation L-constraint: the introduction of a Job by unknown actions of Job may break it, and these constraints could not be used: Job.ownerActive
  Unsupported  Job.someActive [goal]  (L-constraint.pudding:10:5)
      limitation L-constraint: the introduction of a Job by unknown actions of Job may break it, and these constraints could not be used: Job.ownerActive
```

**What to do.** Make the uniqueness provable, and write the constraint over the relation instead of the binding: `for all Principal(p): p.~active() if self.~ownerIs(p)`. The first alone is enough for this example ([`constraint-reads-binding.pudding`](../tests/limitations/constraint-reads-binding.pudding)): a constraint that reads a binding is used from the moment the binding is proved, also for `consistency`.

**Tool.**

## L-binding

**Meaning.** The claim reads a singular `given` whose unique match is not established. The tool never picks a match.

**When.** The implicit goal `Owner.name#given` is not `Satisfied` and there is no proof without the binding.

```pudding
entity Principal:
    attribute ~active(self) := opaque "Account is active"
    ensures ~allActive := self.~active()

entity Job:
    attribute ~ownerIs(self, p: Principal) := opaque "Ownership"
    given ~owner: some unique Principal(p) where self.~ownerIs(p)

    requires ~ownerActive := self.~owner.~active() and self.~ownerIs(self.~owner)
```

```console
$ pudding check L-binding.pudding
  Violated     Job.owner#given [given]  (L-binding.pudding:7:5)
  Unsupported  Job.ownerActive [goal]  (L-binding.pudding:9:5)
      needs what is not established: Job.owner#given
      limitation L-binding: `Job.owner` is not established
```

**What to do.** Fix the goal that is named after `needs what is not established`. Here, `ensures ~owned := for some unique Principal(p): self.~ownerIs(p)` makes both goals `Satisfied`.

**Inherent.** The language asks for this answer (decision Q17e).

## L-conflict

**Meaning.** The claim would follow from a contradiction, which proves nothing about the design.

**When.** The constraints admit no start, or every proof uses a guarantee or result of an action that is `Conflicted`, even one that is not part of the conflict. What contradicts itself is reported as `Conflicted`.

```pudding
entity Door:
    attribute ~open(self) := opaque "Door is open"

    action toggle():
        accepts if true
        ensures self.~open()
        ensures !self.~open()
        requires self.~open()
```

```console
$ pudding check L-conflict.pudding
  Unsupported  Door.toggle#requires[1] [goal]  (L-conflict.pudding:8:9)
      limitation L-conflict: it holds only because Door.toggle can never succeed
  Conflicted   Door.toggle [action]  (L-conflict.pudding:4:12)
```

**What to do.** Resolve the `Conflicted` entry first.

**Inherent.** The language asks for this answer (decision Q17h).

## L-assumption

**Meaning.** The claim holds, but relies on a line marked `:: assumption`, and `--no-assumptions` was given.

**When.** The line grants or demands something: `permits`, `accepts if`, a required `invokes` or a required `generates`. Without it the design would do less or owe less, so it stays in the design. A result is refused if its proof names the line, or if it is not established when all marked lines of this kind are withdrawn, alone or together with all other marked lines. In the second case the text says `one of the assumptions` if there are several, because it is not known which one is needed. What goes wrong without the lines is not shown, for it is not wrong with the design. All other marked lines are withdrawn, and the claim gets the verdict that it has without them if that is worse.

```pudding
effect Receipt():
    permits Desk.close generates self

final entity Desk:
    action close():
        accepts if true
        generates Receipt()
            :: assumption "The printer works"
        requires generated Receipt()
```

```console
$ pudding check L-assumption.pudding --no-assumptions
  Unsupported  Desk.close#requires[1] [goal]  (L-assumption.pudding:9:9)
      limitation L-assumption: its proof relies on the assumption Desk.close#generates[1]
```

**What to do.** Remove the mark if the line is a decision of the design, or check without `--no-assumptions`.

**Inherent.** The flag asks for this answer. These are limits of the tool:

- Marked lines of one kind are withdrawn all at once. Where a marked line demands something that only another marked line allows, such as a marked `invokes` of an action with a marked `accepts if`, the demand goes with the grant, and nothing is missed. If no proof names the grant either, `--no-assumptions` accepts the design. Proofs name what a goal uses, but not what shows that an action can finish or that a start exists. Withdraw the grant alone with `--without` to find out.
- `pudding explain` does not list a marked `permits` under `WHAT IT RESTS ON`, which has only what restricts the design. For a `reachable` goal it can leave out other lines too. `pudding check` names them after `relies on assumptions`.
- A design with marked lines of one kind is checked twice, and one with both kinds four times: as it is, without each kind, and without both.

## L-coverage

**Meaning.** Under `--world`, some completions of the observations satisfy the goal and others break it.

**When.** A relation or population that the goal reads has `partial` coverage. The text names it.

```pudding
entity Principal:
    pass

entity Job:
    attribute ~ownedBy(self, p: Principal) := opaque "Current assignment"
    requires ~oneOwner := for some unique Principal(p): self.~ownedBy(p)
```

`L-coverage.json`:

```json
{
  "entities": {
    "Job": {"instances": ["j1"], "coverage": "complete"},
    "Principal": {"instances": ["p1", "p2"], "coverage": "complete"}
  },
  "relations": {
    "Job.ownedBy": {"true": [["j1", "p1"]], "coverage": "partial"}
  }
}
```

```console
$ pudding check L-coverage.pudding --world L-coverage.json
  Unsupported  Job.oneOwner [goal]  (L-coverage.pudding:6:5)
      limitation L-coverage: the answer depends on rows of Job.ownedBy
```

**What to do.** Observe what is named, or declare its coverage `complete` if the export lists everything.

**Inherent.** The answer is not in the data.

## L-replay

**Meaning.** The solver found a counterexample or witness, and evaluating it without the solver did not confirm it. It is withheld.

**When.** Only through a defect in the encoding. No source is known that triggers it, so there is no example.

**What to do.** Report the source file. Treat the claim as undecided.

## L-internal

**Meaning.** The verifier failed on this model. Everything that depends on the failed analysis is undecided; the rest of the report stands.

**When.** Only through a defect. No source is known that triggers it, so there is no example. The test `a_defect_is_a_limitation` in `crates/pudding-verify/tests/steps.rs` provokes one artificially.

**What to do.** Report the source file and the message.

A failure outside the verifier ends the run with exit code 4 instead.

## Known defects

**One defect is known that can accept a design wrongly.** The tool passes over some descendants that nobody has declared. An entity that is not `final` may be extended, and an extension can be harder to reach than its parent, for example because it is `private`. If an action has to call its parameter, such an extension would refuse the call, and the action could not keep its promise. The tool accepts the design all the same:

```pudding
entity Box:
    action open():
        accepts if true
        changes nothing

entity Robot:
    action fetch(b: Box):
        accepts if true
        invokes b.open()
```

This is `ACCEPTED`. Add the legal extension `private entity Safe(Box):`, and `Robot.fetch` is `Conflicted`: it has to accept a safe, and may not open it. A *declared* extension is always taken into account. To avoid relying on the others, declare the entity `final`, list its descendants with `closes entity *(Box)`, or handle the refusal in the caller (`invokes fallible`, without owing a success).

**There may be more.** The search for wrong verdicts is not finished; how it was done is told below.

Defects that cost time or an answer, but give no wrong one:

- Some small models take many seconds, most of it in Z3: `tests/stress-findings/still-slow`.
- Actions that invoke each other over relations between two objects can make a history too large to search. Whether they ever succeed is then not known (`L-scope`): `tests/stress-findings/unrolling-too-large`.
- Up to `--jobs` searches run at the same time. One that would build something large waits while the others hold more than 2,500,000 terms together, about 2 GB, so more jobs do not take much more memory than one. A single search can still take about 800 MB in `pudding` and 2 GB in Z3, which is rare; `pudding` itself aborts if it gets none.
- Cost grows with the number of entities, even if nothing links them; see [the stress report](stress/report.md#speed).

The stress tests found wrong verdicts, aborts and slow runs. The wrong verdicts that they found are fixed, and nearly all are tests in `tests/adversarial/`. The last two wrong `Satisfied` were found on 2026-12-29, late in the campaign. One of them had stayed hidden because `pudding` and the reference interpreter made the same mistake. Two more defects were found on the same day, by an external review and by the audit that followed. An action that could not see enough to choose a legal result was accepted (a question that D72 has since retired, `tests/archive/observation/`). And a `reachable` goal for undeclared descendants was `Satisfied` by the promise of an action that was only known to finish in small worlds (`tests/adversarial/feasibility/promise-kept-only-in-small-worlds`). For a small model, `pudding-ref` gives a second opinion. It covers less than all models, though. It enumerates worlds, and in the last comparison (400 generated designs of about 18 lines, with 1.5 GB of memory for each) it finished only 64% of the 398 valid ones. For 31% it stopped at a bound before it had tried everything, and for 5% it gave no answer, nearly always because it ran out of memory. There an agreement of the two programs says little or nothing, and larger designs fare worse.

## Known gaps

These are unfinished or bounded parts of the tool. Each is visible in the report.

### What an action can know

Contracts speak of facts, and a specification may mention any of them. Whether the code behind an action could find out what its contract depends on is not checked. If a value is a secret, say so by the actions that reveal it: make them `private` or `guarded`, or block their calls. An analysis of what actors can learn is not part of v0.1.

If an action can finish after some answers of a call only by acting before the call, feasibility is inconclusive (`L-bound`). The same holds if it has to act before a call to meet the `while` of that call or a bound `invokes … only while` (`tests/atomicity/only-while/server`).

### Goals about attempts that a caller restricts

`generates P only while E` covers what is attempted anywhere beneath the action. A proof about an attempt looks at the action that makes it and not at its callers, so a goal that holds only because of a caller's bound is `Unsupported` (`L-induction`). If the action that makes the attempt states the bound itself, or if the promise is written there with `while` and it makes no other attempt, the goal can be proved. No wrong `Violated` comes of this, because each history is checked against the bounds of every caller.

### Quantified deliveries in an action

`generated E(x)` in `requires` and `ensures` of an action is decided for arguments that the invocation fixes. With an `x` that is quantified there, nothing is proved: the goal is `Violated` or `Unsupported`. Goals about steps are not affected.

### Operations that outside permissions keep apart

One operation of the outside caller may combine every action that it may invoke, and what a proof knows between two of them is only what every act keeps. If two actions cannot be combined because the first takes away the permission to call the second, the goal is true and stays `Unsupported` (`tests/atomicity/composed/authority-lost`). Put the condition into the action as a guard. To say that nobody combines them at all, state a constraint about consecutive commits; the report then lists it as an assumed transaction boundary (`tests/atomicity/composed/committed-between`).

### Whether a conditional call can happen, in a proof

A nested call is legal only if no block and no gate forbids it in the world in which it happens. A proof about all worlds uses rules that hold always. It does not use that a rule with a condition, for example a block in a state, forbids the call just there, so it follows calls that could never happen. The goal is then `Unsupported` and never wrongly `Violated`, because a counterexample is replayed under all rules (`tests/adversarial/inheritance/block-when-state-of-actor`). Put the condition into the called action as a guard.

### Descendants that nobody has declared

- One can lie behind a gate that has nothing to do with its parent, or be `private` itself. Then even an open action of the parent cannot be invoked on it from outside. The tool does not count that against a caller: for a required call `b.open()` on an open entity it takes only descendants into account that lie beside the parent, outside its models, or where they gain access. This is the one place where a possible descendant is passed over, and it can make the tool accept too much: see [Known defects](#known-defects).
- A `finite entity` that is not `final` gets no undeclared descendants with a place or overrides of their own, only unknown members of the family beside it.
- An undeclared descendant overrides nothing or everything that it inherits in a counterexample. Proofs cover every mixture.
- The reference interpreter has at most one object of an undeclared descendant with a place of its own at a time. It can miss a counterexample that needs two.

### Creation rules of a state

A proof uses such a rule only if the facts that it reads cannot have changed since the introduction. Otherwise the goal is `Unsupported`.

### Help that nobody asked for

If an action can keep its promise only by calling another one, and its contract does not mention the call, feasibility is inconclusive with `L-bound`: what the other action answers is not its choice. State the call with `invokes` (`tests/facts/frames/help-not-required` and `through-the-interface`). The same holds for an action that no inventory lists as a source of the change that it promises, while a listed action might be able to make it (`tests/facts/inventory/row-removed`).

### An `accepts if` that speaks of nothing

If no input within the scope makes any `accepts if` of an action true, the clause may be a mistake, and feasibility is inconclusive with `L-scope`. It passes only if the action is proved to finish in worlds of any size (`tests/outcomes/refusal/never-owed`, `guards/late-owed-never`). Raise `--scope`, or remove the clause.

### An action that nobody can invoke

If a private action has no possible caller and its contract cannot be kept, no input shows it. It is inconclusive with `L-induction`, not `Conflicted` (`tests/outcomes/refusal/uncallable`). Make somebody able to call it, or remove it.

### `reachable` and other implementations

`reachable P` has to hold whatever fills in the open parts (D77). `Satisfied` needs a route that every implementation takes, so each action on it needs an `accepts if` that holds there and an `ensures` for what the next step needs. Otherwise the goal is `Unsupported`:

```console
$ pudding check tests/outcomes/reachable/may-refuse.pudding
  Unsupported  Lamp.lit [goal]  (tests/outcomes/reachable/may-refuse.pudding:4:5)
      limitation L-steps: some implementations get there for self = lamp1, but nothing was found that makes all of them: Lamp.switch on lamp1(): Lamp.switch may refuse, because it has no `accepts if`
```

The tool looks for one fixed list of actions. It does not prove goals where every implementation gets there, but by different actions (`tests/outcomes/reachable/choice`). For objects of undeclared types it tries lists of at most three actions without parameters or calls. It never answers `Violated` for `reachable`: `may-refuse` is refuted by an implementation that always refuses, but the tool only says that it has no proof. To have the absence of a history proved, write `never P`.

### Existence claims beside stored facts that never change

`for all Latch(l): reachable …` needs a history for every latch. A stored attribute without `~` differs between latches and never changes. If the history that was found depends on such an attribute, each value needs a history of its own, and the tool does not look for them.

```pudding
entity Latch:
    attribute heavy(self) := opaque "Heavy"
    attribute ~shut(self) := opaque "Shut"
    ensures ~start := !self.~shut() if (first or new(self))

    action close():
        accepts if !self.heavy()
        rejects if self.heavy()
        changes only self.~shut()
        ensures self.~shut()

requires ~each := for all Latch(l): reachable l.~shut()
```

```console
$ pudding check stored-stable-facts.pudding
  Unsupported  each [goal]  (stored-stable-facts.pudding:12:1)
      limitation L-bound: no history of up to 3 steps and 3 objects per type was found for l = latch1 if Latch.heavy(latch1); this is no proof that there is none; each value of what never changes needs a history of its own, and the one that was found is for other values: Latch.close on latch1()
```

Here no declared action shuts a heavy latch, and the tool does not report that as the reason. `pudding witness reach stored-stable-facts.pudding Latch.shut` shows a history for one latch. Without the guard the attribute does not matter, and the goal is `Satisfied`.

### "Feasibility passed" can be a bounded result

Feasibility is checked for every input with up to `--scope` minus one objects per type before the step. The report states the number and says "a bounded search, not a proof"; in JSON it is `checks.feasibility_bound`. Unlike a `Satisfied` goal it says nothing about larger worlds, and no proof uses it.

Where an action needs only a few writes and a result, the tool also tries to prove that it can finish in worlds of any size. The report then says "proved for any number of objects", or names these actions (`checks.feasibility_proved`). It does not try for actions with required calls, deliveries or new objects. That an action is not named does not mean that it gets stuck somewhere.

```pudding
entity Lamp:
    attribute ~lit(self) := opaque "Lit"

    ensures ~atMostTwo :=
        for all Lamp(b):
            for all Lamp(c):
                (self = b or b = c or self = c) if (self.~lit() and b.~lit() and c.~lit())

    action light():
        accepts if true
        changes only self.~lit()
        ensures self.~lit()

closes entity *(Lamp)
```

```console
$ pudding check bounded-feasibility.pudding
  feasibility  passed: 1 actions have a legal outcome for every input, with up to 2 objects per type before (a bounded search, not a proof)
ACCEPTED
  bounded: not every action is proved to finish; this was searched with up to 2 objects per type before a step
$ pudding check bounded-feasibility.pudding --scope 4
  feasibility  failed: no legal result for some input of Lamp.light
  Conflicted   Lamp.light [action]  (bounded-feasibility.pudding:9:12)
NOT ACCEPTED
  - Lamp.light is Conflicted
```

**This is the one place where a run can be accepted on a bounded result.** The [specification](../spec/README.md) is stricter: it asks for an undecided result and no acceptance until the action is proved to finish. Raise `--scope` when a limit on the number of objects matters to the design.

### Witnesses for routes stop at the first history

`pudding ways --routes` looks for a history that takes each route. It examines only the first history that performs the act. If that one takes another route, the route is listed as `not witnessed within bounds: the search ends with the first history it finds, and that one takes another route`. Such a route may well be possible. Only the first 24 routes are searched. The `…` stand for lines left out.

```console
$ pudding ways examples/storage.pudding DatabaseStorage --routes --all
…
  unknown actions of Assistant -> Sink.persist -> generates DatabaseStorage
…
      not witnessed within bounds: the search ends with the first history it finds, and that one takes another route
  unknown actions of Blob -> Sink.persist -> generates DatabaseStorage
…
      not witnessed within bounds: the search ends with the first history it finds, and that one takes another route
…
```
