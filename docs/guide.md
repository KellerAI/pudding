# Guide: Pudding in 29 examples

These are the 29 examples of `examples/`, in the order of the edition of the specification that they were taken from. The present edition has 35: these, four of them with small differences, and six more. All 35 are in [`examples/spec-v01/`](../examples/spec-v01), exactly as published. For each: what it shows, the command, and what `pudding` answers. The outputs come from actual runs and are shortened to the verdicts and the reasons for not accepting. Run a command without shortening to see counterexamples and supports.

**Many examples are meant to fail.** Exit code 1 means that `pudding` found something the design does not guarantee. [`commands.md`](commands.md#verdicts-acceptance-and-exit-codes) explains verdicts and exit codes, and [`semantics.md`](semantics.md) says what everything means.

`examples/spec/` holds the originals from that earlier edition, in its older spelling. Four of them, `queue`, `startup`, `rollout` and `support`, used the keyword `assumes`, which v0.1 replaces by `ensures` with `:: assumption`.

## Words used below

- An **entity** is a type of object, an **attribute** a fact about it. `opaque` attributes are stored; others are defined by a formula. `~` marks a fact that can change.
- **`requires`** states a goal to prove. **`ensures`** adds a constraint that the design promises. `:: assumption` marks a constraint that the design relies on but does not control.
- **`changes only`** is a frame: the action and everything it calls may change nothing else. **`accepts if`** says when the action has to succeed, and **`rejects if`** when it has to refuse, so that nothing happens. Where neither speaks, it may do either, and a caller or a `reachable` goal cannot count on it. `pass` says nothing. If both hold on an input that comes about, the action is `Conflicted`.
- **`permits`** and **`blocks`** say who may do something. **`closed`** is an inventory: it says who does. **`closes`** is a seal: it says that a list of actions or subtypes is complete. Without a seal, undeclared actions and subtypes are possible, and proofs account for them. **`final entity`** says that nothing extends this entity.
- **`Child(Parent)`** adds to the parent. The actions of the child may call what it inherits, also if it is `private`, and may change inherited facts. What the parent promises, blocks and lists holds for the child. An override keeps when the parent accepts and refuses. It may add refusals only where the parent left the outcome open.

## The shape of a design

### 1. intent

The smallest complete question. `Job` has one stored attribute, `ownedBy`, and one goal: every job has exactly one owner. Nothing in the design makes that true, so the goal is `Violated` by a job without an owner. `~` marks what may change over time. A world without jobs satisfies the goal vacuously, which is why the counterexample contains a job.

```console
$ pudding check examples/intent.pudding
  Violated     Job.oneOwner [goal]  (examples/intent.pudding:7:5)
NOT ACCEPTED
  - Job.oneOwner is Violated
[exit 1]
```

### 2. queue

A persistent goal proved by induction. The queue starts empty and not full, and each of `push` and `pop` clears one flag, so the two flags are never both set. The proof needs the stated start, which is an assumption about an existing system, and two inventories (`closed * changes …`), which say that nothing else changes the flags. `blocks * creates Queue` excludes new queues. *Migrated from `assumes`.*

```console
$ pudding check examples/queue.pudding
  Satisfied    Queue.consistent [goal]  (examples/queue.pudding:7:5)
ACCEPTED
[exit 0]
```

### 3. services

Access across nested models. `Operations` is `private` and `Billing` inside it is `guarded`, so a caller must pass two gates. `Reports` is let in at both. `Preview` has a grant for the inner gate only, so it still cannot get in. No grant opens the private `Ledger.erase`, and a warning says so. But `Ledger.summary` is declared beside it and may call it, so `pudding ways … --routes` shows a way for `Reports` through `summary`. Whoever wants to exclude that writes a block. There is no goal; `pudding scope` shows who may call what.

```console
$ pudding check examples/services.pudding
  0 goals: this model states nothing to prove
ACCEPTED
[exit 0]
```

### 4. production

Choosing what is part of a design. `production.pudding` imports `services.pudding` and its model `Production` includes `Operations` and `Reports`, but not `Preview`. Only included declarations are active. `--model` names the model to select as the design.

```console
$ pudding check examples/production.pudding --model Production
  0 goals: this model states nothing to prove
ACCEPTED
[exit 0]
```

### 5. roles

An abstract design and its implementation. `Job` requires one owner and names it with `given ~owner`, which adds the implicit goal `Job.owner#given`: there must be exactly one match. `StoredJob.transfer` replaces the owner exactly, and its own goal is `Satisfied`. A job can still start or arrive without an owner, so the other two are `Violated`.

```console
$ pudding check examples/roles.pudding
  Violated     Job.owner#given [given]  (examples/roles.pudding:7:5)
  Violated     Job.owned [goal]  (examples/roles.pudding:6:5)
  Satisfied    StoredJob.transfer#requires[1] [goal]  (examples/roles.pudding:21:9)
NOT ACCEPTED
  - Job.owner#given is Violated
  - Job.owned is Violated
[exit 1]
```

### 6. deployment

Architecture without instances. A `finite entity` is a fixed participant, not a type with objects. `exposed` asks whether some server faces the public; `Web` does. The seal `closes entity *(Server)` says that these are all servers.

```console
$ pudding check examples/deployment.pudding
  Satisfied    exposed [goal]  (examples/deployment.pudding:11:1)
ACCEPTED
[exit 0]
```

## Worlds and collections

### 7. inventory

Stable and changing facts side by side. A warehouse is `ready` when it was sealed at registration and is stocked now. The goal asks for a ready warehouse unless the fleet is paused. Nothing guarantees one, so it is `Violated` in a world without any.

```console
$ pudding check examples/inventory.pudding
  Violated     Warehouse.coverage [goal]  (examples/inventory.pudding:7:5)
NOT ACCEPTED
  - Warehouse.coverage is Violated
[exit 1]
```

### 8. batch

Exact results. `admit` returns exactly the paid tickets of a batch, and its goal says the same for each ticket. The action list is sealed. An empty result is right when nothing was paid.

```console
$ pudding check examples/batch.pudding
  Satisfied    BoxOffice.admit#requires[1] [goal]  (examples/batch.pudding:10:13)
ACCEPTED
[exit 0]
```

### 9. startup

What holds at the start and on arrival. An assumption says that a server exists at the start, but not that it is online, so `available` is `Violated`. `coldArrival` asks that new servers arrive offline. `initialize` and `restore` promise that, but an undeclared action of `Server` may introduce one that is online. *Migrated from `assumes`.*

```console
$ pudding check examples/startup.pudding
  Violated     Fleet.available [goal]  (examples/startup.pudding:4:5)
  Violated     Fleet.Server.coldArrival [goal]  (examples/startup.pudding:10:9)
NOT ACCEPTED
  - Fleet.available is Violated
  - Fleet.Server.coldArrival is Violated
[exit 1]
```

## States and authority

### 10. writing

A state with a requirement. `Writing` holds whenever an agent holds an open writer, approved or not, and its body asks for approval. Both goals are `Violated`: a writer without approval still counts as writing, and an attempt can happen without it. Putting the approval into the state's condition would have hidden the problem.

```console
$ pudding check examples/writing.pudding
  Violated     authorizedWrites [goal]  (examples/writing.pudding:14:1)
  Violated     Agent.Writing#requires[1] [goal]  (examples/writing.pudding:11:9)
NOT ACCEPTED
  - authorizedWrites is Violated
  - Agent.Writing#requires[1] is Violated
[exit 1]
```

### 11. quarantine

A state that restricts whoever is in it: a quarantined agent may not call the network. Clearing the flag keeps the agent quarantined until `release`, so "flagged implies quarantined" is kept by every step. The warning W3005 points out that `flag` and `release` change the state on which their own right to call the network depends. Here that is intended.

```console
$ pudding check examples/quarantine.pudding
  Satisfied    Agent.containment [goal]  (examples/quarantine.pudding:16:5)
ACCEPTED
[exit 0]
```

### 12. permissions

Fine-grained rules. `Vault` may create keys and `Worker` may use them. Which secret a key holds is a fact, and a claim about it needs no permission; what is protected is the action that uses the key. There is no goal; the policy itself is the content.

```console
$ pudding check examples/permissions.pudding
  0 goals: this model states nothing to prove
ACCEPTED
[exit 0]
```

### 13. switches

One source of change. The inventory says that only `maintenance` changes the pause flag. `schedule` refuses while it is set. A guard may mention any fact, so `schedule` needs no right to look at the flag.

```console
$ pudding check examples/switches.pudding
  0 goals: this model states nothing to prove
ACCEPTED
[exit 0]
```

### 14. queue-policy

First of three queues: policy alone. A block keeps `Client` from calling `reset`. It says nothing about what the three actions change, and `reset` stays open to everybody else.

```console
$ pudding check examples/queue-policy.pudding
  0 goals: this model states nothing to prove
ACCEPTED
[exit 0]
```

### 15. queue-inventory

Second: an inventory alone. Everybody may call `reset`, and the design claims that only `push` and `pop` change `~empty` themselves. `reset` may still call one of them. A claim of completeness needs evidence, here from a helper program. `pudding` does not run programs that a design names unless you allow it, so the run is not accepted. The helper `verify-writers` is illustrative and does not exist in this repository.

```console
$ pudding check examples/queue-inventory.pudding
  0 goals: this model states nothing to prove
NOT ACCEPTED
  - evidence for Queue#closed[1] is blocked
[exit 1]
```

### 16. queue-both

Third: both, and a frame. `Client` may not call `reset`, `reset` changes nothing itself, and `changes nothing` excludes that something it calls does.

```console
$ pudding check examples/queue-both.pudding
  0 goals: this model states nothing to prove
ACCEPTED
[exit 0]
```

### 17. scoped

Bounds on calls. A successful `submit` must call `auth.check(job)`, may call nothing else on that `auth`, and never calls `Auth.reset`. Calls to other objects are not limited.

```console
$ pudding check examples/scoped.pudding
  0 goals: this model states nothing to prove
ACCEPTED
  bounded: not every action is proved to finish; this was searched with up to 2 objects per type before a step
[exit 0]
```

## Actions

### 18. latch

Implementing an abstract action. `Latch.close` overrides `Door.close` and owes everything the parent promises. The attributes `canClose` and `crosses` are behavioral: they ask what some history can do. `pudding witness reach examples/latch.pudding Latch.crosses` shows a latch that goes from open to closed.

```console
$ pudding check examples/latch.pudding
  Satisfied    Door.close#requires[1] [goal]  (examples/latch.pudding:6:9)
ACCEPTED
[exit 0]
```

### 19. registration

Introducing an object. `register` may introduce one patient and change nothing else, and it returns that patient with exactly the given name.

```console
$ pudding check examples/registration.pudding
  0 goals: this model states nothing to prove
ACCEPTED
  bounded: not every action is proved to finish; this was searched with up to 2 objects per type before a step
[exit 0]
```

### 20. retry

Why a start matters. `submit` returns the one job for a request, whether it already existed or is new. If two jobs for the request exist at the start, no result is right: the goal is `Violated` and `submit` gets stuck. With a guaranteed start and `submit` as the only creator of jobs, both hold; see `tests/decisions/Q5-induction-and-feasibility/guaranteed-start.pudding`.

```console
$ pudding check examples/retry.pudding
  can get stuck: Dispatch.submit
  Violated     Request.atMostOne [goal]  (examples/retry.pudding:5:5)
NOT ACCEPTED
  - feasibility failed
  - Dispatch.submit can get stuck
  - Request.atMostOne is Violated
[exit 1]
```

### 21. display

Denial as a value. `Authorizer.check` always succeeds and answers `Allow` or `Deny`; the viewer turns `Deny` into a refusal. The goal, that only visible jobs are displayed, is `Satisfied` because the answer is tied to visibility and nothing changes in between.

```console
$ pudding check examples/display.pudding
  Satisfied    Viewer.display#requires[1] [goal]  (examples/display.pudding:23:9)
ACCEPTED
  bounded: not every action is proved to finish; this was searched with up to 2 objects per type before a step
[exit 0]
```

### 22. lookup

Refusals and backups. `quick` passes on the refusal of `inspect` (`fallible`). `lookup` falls back to the archive (`otherwise`). `inspect` accepts the parcels that are not archived, and `read` those that are, so `lookup` can promise to accept every parcel. Without either `accepts if`, both could refuse, and `lookup` would be `Conflicted`.

```console
$ pudding check examples/lookup.pudding
  Satisfied    Kiosk.quick#requires[1] [goal]  (examples/lookup.pudding:24:9)
  Satisfied    Kiosk.lookup#requires[1] [goal]  (examples/lookup.pudding:31:9)
ACCEPTED
  bounded: not every action is proved to finish; this was searched with up to 2 objects per type before a step
[exit 0]
```

## Behavior over time

### 23. heartbeat

A promise to make a call. `protocol` asks that `heartbeat(b)` calls `b.receive` in every success, for each peer. The required call in the contract makes it so.

```console
$ pudding check examples/heartbeat.pudding
  Satisfied    Service.protocol [goal]  (examples/heartbeat.pudding:8:5)
ACCEPTED
  bounded: not every action is proved to finish; this was searched with up to 2 objects per type before a step
[exit 0]
```

### 24. storage

An unsafe route. The assistant cannot store data itself, but must call `Sink.persist`, which does. `noPII` says that nothing personal is ever stored beneath its calls. The counterexample is one call to `reply`.

```console
$ pudding check examples/storage.pudding
  Violated     Assistant.noPII [goal]  (examples/storage.pudding:19:5)
NOT ACCEPTED
  - Assistant.noPII is Violated
[exit 1]
```

### 25. opening

A requirement on every attempt. `start` announces that a server listens once it is ready. The goal speaks about every `Listen`, also from producers that the design does not list, and one of them can be early.

```console
$ pudding check examples/opening.pudding
  Violated     safeOpening [goal]  (examples/opening.pudding:12:1)
NOT ACCEPTED
  - safeOpening is Violated
[exit 1]
```

## Auditing and changing

### 26. audit

Questions for data. The three goals compare two populations: each old use has one replacement, each new use has one origin, and purposes are preserved. The design guarantees none of them, so a plain check says `Violated`. The goals are meant for `--world`, with an export of the real mapping; `tests/oracles/audit` has 16 such mappings.

```console
$ pudding check examples/audit.pudding
  Violated     Audit.covered [goal]  (examples/audit.pudding:13:5)
  Violated     Audit.accounted [goal]  (examples/audit.pudding:17:5)
  Violated     Audit.preserved [goal]  (examples/audit.pudding:21:5)
NOT ACCEPTED
  - Audit.covered is Violated
  - Audit.accounted is Violated
  - Audit.preserved is Violated
[exit 1]
```

### 27. rollout

An order of steps. Prepare the new endpoint, switch, then retire the old one. The guards allow only this order, so a route is available after every step. *Migrated from `assumes`.*

```console
$ pudding check examples/rollout.pudding
  Satisfied    Route.continuity [goal]  (examples/rollout.pudding:15:5)
ACCEPTED
[exit 0]
```

### 28. evidence

Links to a real system. `:: evidence` attaches checks to claims, and `:: requires evidence` in `Directory` obliges every implementation to have one. There is no goal. The helper programs are illustrative; without trust they are `blocked`, and the citation of `examples/catalog.py` is checked.

```console
$ pudding check examples/evidence.pudding
  0 goals: this model states nothing to prove
NOT ACCEPTED
  - evidence for Catalog is blocked
  - evidence for Catalog.listed is blocked
  - evidence for Catalog.lookup#ensures[1] is blocked
  - evidence for Catalog.lookup is blocked
  - evidence for Catalog#closes-actions is blocked
[exit 1]
```

### 29. support

What a claim rests on. `compliant` follows from the assumption `inspected` and nothing else. The last line, `checks … without …`, has `pudding` confirm that: without `inspected`, the claim must fail. *Migrated from `assumes`.*

```console
$ pudding check examples/support.pudding
  Satisfied    Package.compliant [goal]  (examples/support.pudding:5:5)
ACCEPTED
[exit 0]
```

## Where to go next

- To see why a goal holds, run `pudding explain FILE ID`. To see why it does not, run `pudding why-not FILE ID`.
- `tests/conformance/` and `tests/decisions/` hold small variations of these examples, each with a note on what it pins.
- [`limitations.md`](limitations.md) shows designs that `pudding` cannot decide.
