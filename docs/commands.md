# Commands

`pudding COMMAND --help` lists all flags. Files are given by path; claims by ID, as shown in reports, or by the end of an ID if that is unambiguous. Below, `…` marks lines left out, and the last line is the exit code. Commands are run from the root of the repository.

## `pudding check`: check a design

`pudding check ENTRY` checks everything in the entry file. `--model NAME` selects one model of it as the design instead, with what that model includes. `pudding check ENTRY TARGET` judges one model, entity, action or claim within the design; the report says so, because it is no acceptance of the whole. `--fail-on-warning all|CODE|NAME` lets a warning prevent acceptance.

`--world FILE` checks the goals against one snapshot of real data instead of all histories:

```console
$ cd tests/decisions/Q9-observations && pudding check jobs.pudding --world two-owners-partial.json
…
  observations (--world): two-owners-partial.json
…
  Violated     Job.oneOwner [goal]  (jobs.pudding:7:5)
…
      snapshot: failed: every completion of the observations breaks it
…
        Job.~ownedBy(j1, p1)  true
        Job.~ownedBy(j1, p2)  true
…
NOT ACCEPTED
  - Job.oneOwner is Violated
[exit 1]
```

`--start FILE` fixes the first world to a snapshot and checks what can follow:

```console
$ cd tests/decisions/Q5-induction-and-feasibility && pudding check open-start.pudding --start one-match.json
…
  observations (--start): one-match.json
…
  Satisfied    Request.atMostOne [goal]  (open-start.pudding:5:5)
…
      base: passed: every admitted start satisfies it
      steps: passed: every step keeps it
…
ACCEPTED
  bounded: not every action is proved to finish; this was searched with up to 2 objects per type before a step
[exit 0]
```

With `--no-assumptions`, results that rely on a line marked `:: assumption` are not accepted. The flag never accepts what a plain check refuses:

```console
$ pudding check examples/queue.pudding --no-assumptions
…
  Violated     Queue.consistent [goal]  (examples/queue.pudding:7:5)
…
      base: failed: an admitted start breaks it
      counterexample with self = queue1
…
        queue1: Queue         exists
        Queue.~empty(queue1)  true
        Queue.~full(queue1)   true
…
NOT ACCEPTED
…
[exit 1]
```

`--without ID` withdraws one declaration, to see whether anything depends on it:

```console
$ pudding check examples/queue.pudding --without Queue.pop#ensures[1]
…
  without: Queue.pop#ensures[1]
…
  Violated     Queue.consistent [goal]  (examples/queue.pudding:7:5)
…
      steps: failed: a history from an admitted start breaks it
…
NOT ACCEPTED
  - Queue.consistent is Violated
[exit 1]
```

`--open-inventories` withdraws every claim of completeness (`closed` and `closes`) and says which goals needed one:

```console
$ pudding check examples/queue.pudding --open-inventories
…
  inventories and seals withdrawn
…
  Violated     Queue.consistent [goal]  (examples/queue.pudding:7:5)
…
      open inventories: failed: it depended on Queue#closed[1], Queue#closed[2]
…
NOT ACCEPTED
  - Queue.consistent is Violated
[exit 1]
```

`--require-evidence` accepts only what is backed by evidence from the real system:

```console
$ pudding check examples/queue.pudding --require-evidence
…
  Satisfied    Queue.consistent [goal]  (examples/queue.pudding:7:5)
…
NOT ACCEPTED
  - seed has no evidence (--require-evidence)
  - Queue.start has no evidence (--require-evidence)
  - Queue.consistent has no evidence (--require-evidence)
  - Queue.push#accepts[1] has no evidence (--require-evidence)
  - Queue.push#rejects[1] has no evidence (--require-evidence)
  - Queue.push#ensures[1] has no evidence (--require-evidence)
  - Queue.push#changes[1] has no evidence (--require-evidence)
  - Queue.pop#accepts[1] has no evidence (--require-evidence)
  - Queue.pop#rejects[1] has no evidence (--require-evidence)
  - Queue.pop#ensures[1] has no evidence (--require-evidence)
  - Queue.pop#changes[1] has no evidence (--require-evidence)
  - Queue#closed[1] has no evidence (--require-evidence)
  - Queue#closed[2] has no evidence (--require-evidence)
[exit 1]
```

`--offline` runs no evidence and labels the result as a preview:

```console
$ pudding check examples/queue-inventory.pudding --offline
MODEL-ONLY PREVIEW — not an acceptance
…
  0 goals: this model states nothing to prove
…
  skipped-offline  Queue#closed[1]  (examples/queue-inventory.pudding:8:9)
…
  no evidence      Queue#closed[1]: its evidence is skipped-offline
…
MODEL-ONLY PREVIEW — not an acceptance
  - evidence was not run (--offline)
[exit 0]
```

## `pudding witness`: show that something is possible

`snapshot` finds a world that satisfies a claim. `reach` finds a history that leads to one.

```console
$ pudding witness snapshot examples/intent.pudding Job.oneOwner
Job.oneOwner holds in this world with self = job1
  principal1: Principal
  job1: Job
  Job.~ownedBy(job1, principal1)  true
It satisfies the constraints of the model. Whether a history reaches it is not claimed.
[exit 0]
$ pudding witness reach examples/latch.pudding Latch.crosses
Latch.crosses is reached with self = latch1
  start
    latch1: Latch
  after 1: Latch.close on latch1()
      Latch.closedNow(latch1) := true
    latch1: Latch
    Latch.~closedNow(latch1)
[exit 0]
```

## `pudding explain` and `pudding why-not`: ask for reasons

`explain` shows what a claim rests on. `why-not` shows what is in the way of a claim that is not established, and tries changes that could repair it.

```console
$ pudding explain examples/support.pudding Package.compliant
Package.compliant [goal]: Satisfied  (examples/support.pudding:5:5)
  requires self.sealed()

WHAT IT IS ABOUT
  Package.sealed [attribute]  (examples/support.pudding:2:15)
      stored: "Intake seal"

WHO MAY CHANGE THAT DIRECTLY
  creates Package: anyone

WHY IT HOLDS
  every world: every world that meets the constraints satisfies it

WHAT IT RESTS ON
  Each is needed: without any one of them there is a counterexample. Another proof may use others; see `pudding ways`.
  guarantees
    Package.inspected [guarantee]  (examples/support.pudding:3:5)
        ensures self.sealed()
        ASSUMPTION: All packages pass intake inspection
        evidence missing: an assumption supplies no evidence

EVIDENCE FOR THE CLAIM ITSELF
  missing: rests on Package.inspected without evidence
[exit 0]
$ pudding why-not examples/queue.pudding Queue.consistent --without Queue#closed[1]
Queue.consistent [goal]: Violated  (examples/queue.pudding:7:5)
…
WHY IT IS NOT ESTABLISHED
  reachable violation: an admitted start or history breaks it
  failing judgment "steps": a history from an admitted start breaks it
…
CHANGES TRIED (chosen by default from the decisions above)
  restore Queue#closed[1]: VERIFIED REMEDY
…
[exit 0]
```

## `pudding ways`: list alternatives

`--supports` lists the sets of declarations that prove a claim. `--routes` lists who can perform an act, directly or through calls.

```console
$ pudding ways examples/support.pudding Package.compliant --supports
one support of Package.compliant; `--all` looks for others
  1. Package.inspected
     Package.inspected [guarantee]  (examples/support.pudding:3:5)
         ensures self.sealed()
         ASSUMPTION: All packages pass intake inspection
1 restrictions in force; the proof was repeated 2 times with some of them withdrawn.
[exit 0]
$ pudding ways examples/storage.pudding DatabaseStorage --routes
routes to `generates DatabaseStorage`
…
DIRECT
  Sink.persist -> generates DatabaseStorage
…
      witnessed: a history of 1 step does it
          Assistant.reply on assistant1(blob1, sink1) [Sink.persist on sink1(blob1); attempts DatabaseStorage(blob1)]

INDIRECT
  Assistant.reply -> Sink.persist -> generates DatabaseStorage
…
      witnessed: a history of 1 step does it
          Assistant.reply on assistant1(blob1, sink1) [Sink.persist on sink1(blob1); attempts DatabaseStorage(blob1)]
…
[exit 0]
```

## `pudding scope`: show the resolved design

It lists owners, participants, policies and who may do what. `--diff FILE` compares with a saved `pudding scope --json`.

```console
$ pudding scope examples/switches.pudding
root: file switches.pudding

owners:
  file switches.pudding
  model Operations: maintenance, schedule, and unknown actions

inventories:
  Operations#closed[1]: closed * changes Operations.~paused(): Operations.maintenance changes Operations.~paused()

direct acts (what policy admits, not what happens):
  changes Operations.paused: Operations.maintenance, Operations.schedule (excluded by inventory), unknown actions of Operations (excluded by inventory)
    inventories: Operations#closed[1]
  invokes Operations.maintenance: anyone
  invokes Operations.schedule: anyone
  invokes unknown actions of Operations: anyone
[exit 0]
```

## `pudding evidence` and `pudding receipts`: link to real code

Pudding runs the programs that a design names only if you give `--trust-evidence`. Read the design first. Every check runs each time. With `pudding check --trust-evidence --reuse-receipts`, the receipt of a run that you made yourself can take the place of a new one, as long as the claim, the checker, its inputs and the settings are the same and the checker declared its inputs complete.

`pudding evidence` runs only these checks. It does not verify the design, so it never says that a design is accepted. It ends in `EVIDENCE PASSED` (exit 0) or `EVIDENCE NOT PASSED` (exit 1), and `accepted` is `null` in its JSON.

```console
$ pudding evidence examples/evidence.pudding
…
  blocked          Catalog.listed  (examples/evidence.pudding:10:9)
      :: evidence shell("verify-index", "catalog.json", "--jobs")
…
  passed           Catalog.listed  (examples/evidence.pudding:11:9)
      :: evidence citation("catalog.py", 42, "job_id", "catalog")
      the text is present
…
- evidence for Catalog is blocked
- evidence for Catalog.listed is blocked
- evidence for Catalog.lookup#ensures[1] is blocked
- evidence for Catalog.lookup is blocked
- evidence for Catalog#closes-actions is blocked
The design was not verified; `pudding check` does that.
EVIDENCE NOT PASSED
[exit 1]
$ pudding receipts examples/evidence.pudding
receipts for the whole file
…
  missing  Catalog.listed: no passing run is recorded
           :: evidence shell("verify-index", "catalog.json", "--jobs")
  matched  Catalog.listed: recorded 2026-12-31T18:12:48Z
           :: evidence citation("catalog.py", 42, "job_id", "catalog")
           passed 2026-12-31T18:12:48Z, sampled (the checker reports no coverage), depth all, review graph
…
Nothing was run. For what a proof rests on, see `pudding check`.
[exit 0]
```

The helper programs of that example are illustrative and not part of the repository.

## `pudding report`: show a saved report

```console
$ pudding check examples/intent.pudding --output report.json > /dev/null; pudding report report.json
pudding check examples/intent.pudding
…
  Violated     Job.oneOwner [goal]  (examples/intent.pudding:7:5)
…
NOT ACCEPTED
  - Job.oneOwner is Violated
[exit 0]
```

The report shows the settings of its run, such as the solver and whether evidence commands were trusted. It also compares the sources and observations with the files as they are now. If one of them changed or cannot be read, the report ends in `STALE` and names it. A report does not say where it ran, so show it from the same directory. What the run found stays as it was saved.

`--json` prints the same document for scripts. [`crates/pd/REPORT.md`](../crates/pd/REPORT.md) describes the format.

## `pudding fmt`: format sources

It rewrites files in canonical form. `--check` only lists the files that would change. Symbolic links are refused, so name the file itself.

```console
$ pudding fmt --check examples/queue.pudding examples/audit.pudding
examples/audit.pudding
pudding: 1 of 2 files would change
[exit 1]
```

The examples keep the line breaks of the specification, so several of them are not in canonical form.


## Verdicts, acceptance and exit codes

| Verdict | Meaning |
| --- | --- |
| `Satisfied` | Proved, for any number of objects and steps. |
| `Violated` | There is a counterexample, and it is shown. |
| `Conflicted` | The design contradicts itself: promises that exclude each other, or an action that can get stuck. |
| `Unsupported` | Not decided. The report names a limitation or a claim that has to be established first. |

A run is `ACCEPTED` when the design has a consistent start, every action has a legal outcome on every input (it succeeds where an `accepts if` says so, and refuses only where it may), every goal is `Satisfied`, and all supplied evidence passed. The check that actions can finish covers a bounded number of objects unless the report says "proved for any number of objects". If it is bounded, the report gives the bound, again below `ACCEPTED`. Everything else that is accepted is proved without bounds. A design that declares nothing is never accepted.

| Exit code | Meaning |
| ---: | --- |
| 0 | Accepted. A design that declares something but has no goals can be accepted too; the report says so. That actions have a legal outcome may be known only up to a bound; the report says that too. |
| 1 | Not accepted, or no witness found. |
| 2 | The source is invalid. |
| 3 | Wrong usage, or something is missing, such as Z3 or a file. |
| 4 | Internal error. |

Exceptions: `--offline` exits 0 if the formal result passes but never accepts. `explain`, `why-not` and `report` exit 0 whatever they show. `ways --supports` exits 1 if no proof is established, and says whether the claim is refuted or undecided.
