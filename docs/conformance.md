# Conformance report

**All 1,658 expectation files pass, and the second implementation agrees with the cases that it can compare, apart from three that are explained.** The numbers come from runs of `pudding` 0.1.0 with Z3 4.13.3 on 2027-01-01.

An expectation file states the exit code, and usually the verdicts, that a source must give. Most expectations were derived by hand from the specification and the decisions about it. A few were corrected after a run. Those in `tests/limitations/` record what the verifier does, and those in `tests/adversarial/` were checked against the second implementation. What this shows: the tool behaves as the documents were read. What it cannot show: that the documents were read as their author meant. It also does not show that every other design is judged correctly: the stress tests have found designs that `pudding` judged wrongly, and one way to be accepted wrongly is known and open ([known defects](limitations.md#known-defects)).

## Commands

```sh
PD_GOLDEN=full cargo test --release -p pd --test golden -- --nocapture          # every expectation file
cargo test --release -p pudding-ref --test corpus -- --nocapture                # the reference interpreter
cargo test --release -p pudding-verify --test agreement                         # bounded, unbounded and direct evaluation
cargo test --workspace                                                          # everything else
```

A single case runs as `cd DIR && pudding check NAME.pudding FLAGS`, with entry and flags from its `.toml` file, and `--model ROOT` if it has a `root`.

| Directory | Cases | Pass | Fail |
| --- | ---: | ---: | ---: |
| `examples/` | 29 | 29 | 0 |
| `tests/access-migration/` | 84 | 84 | 0 |
| `tests/adversarial/` | 306 | 306 | 0 |
| `tests/atomicity/` | 43 | 43 | 0 |
| `tests/authority/` | 90 | 90 | 0 |
| `tests/conformance/` | 35 | 35 | 0 |
| `tests/decisions/` | 122 | 122 | 0 |
| `tests/facts/` | 55 | 55 | 0 |
| `tests/inheritance/` | 57 | 57 | 0 |
| `tests/limitations/` | 18 | 18 | 0 |
| `tests/oracles/` | 464 | 464 | 0 |
| `tests/outcomes/` | 87 | 87 | 0 |
| `tests/static/` | 268 | 268 | 0 |
| **Total** | **1,658** | **1,658** | **0** |

## The 29 examples

Expected verdicts are recorded in `examples/expect/`. Constraints have no verdict and are not listed. For `evidence` and `queue-inventory` the helper programs are replaced by ones that report success and exhaustive coverage; without them both exit 1, as [`guide.md`](guide.md) shows.

| Example | Expected | Actual | Exit expected | Exit actual | |
| --- | --- | --- | ---: | ---: | --- |
| `intent` | `Job.oneOwner` Violated | `Job.oneOwner` Violated | 1 | 1 | pass |
| `queue` | `Queue.consistent` Satisfied | `Queue.consistent` Satisfied | 0 | 0 | pass |
| `services` | zero goals | zero goals | 0 | 0 | pass |
| `production` | zero goals | zero goals | 0 | 0 | pass |
| `roles` | `Job.owned` Violated, `Job.owner#given` Violated, `StoredJob.transfer#requires[1]` Satisfied | `Job.owned` Violated, `Job.owner#given` Violated, `StoredJob.transfer#requires[1]` Satisfied | 1 | 1 | pass |
| `deployment` | `exposed` Satisfied | `exposed` Satisfied | 0 | 0 | pass |
| `inventory` | `Warehouse.coverage` Violated | `Warehouse.coverage` Violated | 1 | 1 | pass |
| `batch` | `BoxOffice.admit#requires[1]` Satisfied | `BoxOffice.admit#requires[1]` Satisfied | 0 | 0 | pass |
| `startup` | `Fleet.Server.coldArrival` Violated, `Fleet.available` Violated | `Fleet.Server.coldArrival` Violated, `Fleet.available` Violated | 1 | 1 | pass |
| `writing` | `Agent.Writing#requires[1]` Violated, `authorizedWrites` Violated | `Agent.Writing#requires[1]` Violated, `authorizedWrites` Violated | 1 | 1 | pass |
| `quarantine` | `Agent.containment` Satisfied | `Agent.containment` Satisfied | 0 | 0 | pass |
| `permissions` | zero goals | zero goals | 0 | 0 | pass |
| `switches` | zero goals | zero goals | 0 | 0 | pass |
| `queue-policy` | zero goals | zero goals | 0 | 0 | pass |
| `queue-inventory` | zero goals | zero goals | 0 | 0 | pass |
| `queue-both` | zero goals | zero goals | 0 | 0 | pass |
| `scoped` | zero goals | zero goals | 0 | 0 | pass |
| `latch` | `Door.close#requires[1]` Satisfied | `Door.close#requires[1]` Satisfied | 0 | 0 | pass |
| `registration` | zero goals | zero goals | 0 | 0 | pass |
| `retry` | `Request.atMostOne` Violated | `Request.atMostOne` Violated | 1 | 1 | pass |
| `display` | `Viewer.display#requires[1]` Satisfied | `Viewer.display#requires[1]` Satisfied | 0 | 0 | pass |
| `lookup` | `Kiosk.lookup#requires[1]` Satisfied, `Kiosk.quick#requires[1]` Satisfied | `Kiosk.lookup#requires[1]` Satisfied, `Kiosk.quick#requires[1]` Satisfied | 0 | 0 | pass |
| `heartbeat` | `Service.protocol` Satisfied | `Service.protocol` Satisfied | 0 | 0 | pass |
| `storage` | `Assistant.noPII` Violated | `Assistant.noPII` Violated | 1 | 1 | pass |
| `opening` | `safeOpening` Violated | `safeOpening` Violated | 1 | 1 | pass |
| `audit` | `Audit.accounted` Violated, `Audit.covered` Violated, `Audit.preserved` Violated | `Audit.accounted` Violated, `Audit.covered` Violated, `Audit.preserved` Violated | 1 | 1 | pass |
| `rollout` | `Route.continuity` Satisfied | `Route.continuity` Satisfied | 0 | 0 | pass |
| `evidence` | zero goals | zero goals | 0 | 0 | pass |
| `support` | `Package.compliant` Satisfied | `Package.compliant` Satisfied | 0 | 0 | pass |

## The 35 examples of the specification

`examples/spec-v01/` has the examples of the [specification](../spec/README.md) exactly as published. They have no expectation files. A plain `pudding check` decides every goal in them, and none is `Unsupported`:

- 24 are `ACCEPTED`. For 7 of these (`display`, `extension`, `heartbeat`, `lookup`, `lost-key`, `registration`, `scoped`) the report adds `bounded`: that every action can finish was searched and not proved. The specification asks for no acceptance in that case.
- 9 are not accepted because a goal is `Violated`: `audit`, `intent`, `inventory`, `opening`, `retry`, `roles`, `startup`, `storage`, `writing`.
- 2 are not accepted because their evidence cannot be checked: `evidence` and `queue-inventory` name helper programs that do not exist here.

The 29 in `examples/` give the same with 18, 9 and 2, and 5 of the 18 are `bounded`.

## Decision regressions

One directory in `tests/decisions/` per decision ([what the labels mean](semantics.md)). Q2, Q10, Q12 and Q13 name no regression case; Q10 and D88 to D91 are covered by the tests of `crates/pudding-evidence`, and D85, D92 and the requests of the command line by `crates/pd/tests/requests.rs`.

| Decision | Cases | Pass | Fail |
| --- | ---: | ---: | ---: |
| `Q1-guarantees` | 4 | 4 | 0 |
| `Q3-atomic-steps` | 2 | 2 | 0 |
| `Q4-assumption-annotation` | 22 | 22 | 0 |
| `Q5-induction-and-feasibility` | 4 | 4 | 0 |
| `Q6-inheritance-and-selection` | 6 | 6 | 0 |
| `Q7-behavioral-formulas` | 5 | 5 | 0 |
| `Q8-initial-rows` | 4 | 4 | 0 |
| `Q9-observations` | 9 | 9 | 0 |
| `Q11-clause-ids` | 2 | 2 | 0 |
| `Q14-open-inventories` | 2 | 2 | 0 |
| `Q15-local-effects` | 2 | 2 | 0 |
| `Q16-given-scope` | 5 | 5 | 0 |
| `Q17a-inherited-writes` | 5 | 5 | 0 |
| `Q17b-private-method-grants` | 4 | 4 | 0 |
| `Q17d-forbidden-calls` | 2 | 2 | 0 |
| `Q17e-singular-given` | 3 | 3 | 0 |
| `Q17f-set-parameters` | 4 | 4 | 0 |
| `Q17g-atomic-rejection` | 5 | 5 | 0 |
| `Q17h-vacuity` | 3 | 3 | 0 |
| `Q17i-zero-goals` | 2 | 2 | 0 |
| `D84-observation-names` | 12 | 12 | 0 |
| `D86-coverage` | 11 | 11 | 0 |
| `D87-observed-conflict` | 4 | 4 | 0 |

## 11 conformance rows

These are the rows of "Conformance cases" in an earlier edition of the specification, in its order. The present edition has 28 rows, and nobody has yet listed which tests cover the others. The last column has the cases with their exit codes.

| Row | Change | Pass | Cases |
| ---: | --- | ---: | --- |
| 1 | Rename an import, then include another grant source | 5 of 5 | `before` 1, `renamed` 1, `included` 2 (the grant's model controls neither end, D41), `composed/before` 1, `composed/included` 0 |
| 2 | Add a grant to a private action from a sibling action | 2 of 2 | `after` 2, `before` 0 |
| 3 | Add a direct write to an authorized but unlisted action | 4 of 4 | `after-opened` 0, `after` 1, `before` 0, `coverage-gap` 1 |
| 4 | Delete a queue update guarantee | 3 of 3 | `before` 0, `guarantee-deleted` 1, `repair-forbidden` 1 |
| 5 | Add a second approval under another file or version | 2 of 2 | `after` 1, `before` 0 |
| 6 | Replace the quarantine promise with mandatory entry | 3 of 3 | `after-first-flag` 0, `after` 1, `before` 0 |
| 7 | Force a result when its declared population is empty and no birth is permitted | 3 of 3 | `after-stocked` 0, `after` 1, `before` 0 |
| 8 | Allow a primary refusal with a bad backup | 3 of 3 | `before` 0, `same-guard` 1, `wrong-parcel` 1 |
| 9 | Introduce a dynamic target or add an unrelated call | 3 of 3 | `before` 0, `dynamic-target` 1, `unrelated-added` 0 |
| 10 | Make two writers individually safe and then merge their outputs | 3 of 3 | `branches` 0, `merged` 1, `verified-merge` 0 |
| 11 | Remove the only path to the target | 4 of 4 | `after-safety` 0, `after-witness` 1, `before-safety` 0, `before-witness` 0 |

## Research oracles

Scripts from the design of the language, which are not in this repository, answered these questions with their own solver queries or enumerations. Here the same questions are written as Pudding sources and answered by `pudding`.

| Oracle | Original result | What `pudding` gives |
| --- | --- | --- |
| 36 revised semantic checks | 17 sat, 19 unsat | All 36 as expected, and 2 siblings. Two expectations (12 and 13) differ from the script, because the state it starts from is unreachable; the siblings add a way to reach it and reproduce its answer. |
| 288 permission cases | 64 allowed, 136 blocked, 88 malformed | 64 exit 0, 136 exit 1, 88 exit 2 |
| Audit mappings | 16, of which 4 covered, 2 also accounted, 1 also preserved | 16, 4, 2, 1 |
| Rollout | 1 of 6 orders is safe, 13 enabled pairs are safe | 1 of 6 orders satisfied; the target is reached in all 6; 13 of 13 pairs satisfied; 3 of 3 controls without the guard violated |
| Quarantine | 3 of 4 configurations reachable | 3 of 4 reached. As a claim about whole steps, "released only from AwaitingRelease" is `Violated`, because D15 lets one step do several things. |
| Two-file transitions | 66 transitions, 6 bad, none after the fix | Cases by start state and action cover 66 transitions. 5 of the 9 start states with `revoke` are violated, which account for the 6; 0 of 9 are violated after the fix. |
| 81 relational queries | 41 sat, 40 unsat | 57 translated into 40 cases. One is archived with the rules that it was about, and the other 39 are as expected. 24 are left out; `tests/README.md` says why. |

## Agreement with the reference interpreter

`pudding-ref` enumerates concrete worlds and steps instead of asking a solver. It was written from `semantics.md` alone and shares only the front end with `pudding`.

- It compared **631 cases** at 2 objects per type and 2 steps, more where a case needs it. Cases that are invalid source or are about evidence are not compared.
- **Three cases differ, each for a known reason** that stands in `KNOWN` in `crates/pudding-ref/tests/corpus.rs`. In two, the stuck input needs more objects than the interpreter tries. In one, a promise has no value, which the verifier counts as not kept and the interpreter as undefined.
- In 36 cases the enumeration hit its work limit. What it found up to there agrees; what it did not find proves nothing.

## What is not covered

- The 24 relational queries named above.
- Everything in [`limitations.md`](limitations.md). No goal of the 29 examples, or of the 35, meets a limitation.
- Feasibility is checked with up to 2 objects per type before a step, in these runs as in every default run.
