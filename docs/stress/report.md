# Stress and differential tests of Pudding v0.1

> **A record of a past campaign.** It ran before this repository was published. The revisions that it names are not in the history here, `pd` is the former name of `pudding`, and the language has changed since: actions were called methods, `reachable` was `sometime`, and the parts about hidden or unreadable facts concern rules that are retired. [`limitations.md`](../limitations.md#known-defects) says what is known to be wrong now.

State of 2026-12-29. Every mode was run on `9e9f68a`, the newest revision of the programs. **No run on it reported a critical or high disagreement.** In 4,736 valid generated models the interpreter decided 3,403 completely.

Earlier passes found three wrong `Satisfied` (critical) and three high defects. All are fixed. Two of the critical ones came up in the last passes, after thousands of models without such a finding, so more may remain. One of them the comparison could not see for a long time, because `pd` and the interpreter made the same mistake.

## What was run

Every run used `pudding-ref` with its default bounds (scope 2, 2 steps, 2 children, depth 2), `--work-limit 1500000`, and 30 s per process. `pd` had its defaults (scope 3, 3 steps, 10 s per query).

| Run | Revision | Amount | Time |
| --- | --- | ---: | ---: |
| Differential, seeds 1000, 200000, 7000000 | `3c56feb` | 4,500 models | 1,295 s |
| Differential with `--focus`, 2 of 6 feature sets | `3c56feb` | 600 models | 492 s |
| Fuzzing, seed 5 | `3c56feb` | 20,000 files | 238 s |
| Differential, seeds 1000, 40000000 | `d166223` | 3,000 models | 800 s |
| Metamorphic, 29 examples | `d166223` | 628 runs | 16 s |
| Metamorphic, 457 cases of `tests/` | `d166223` | 8,462 runs | 194 s |
| Metamorphic, 299 generated models | `d166223` | 6,388 runs | 848 s |
| Mutation of the 29 examples | `d166223` | 299 mutants | 19 s |
| Robustness | `3c56feb`, `d166223` | 88 cases | |
| Differential, seed 1000 | `5c546a9` | 1,500 models | 534 s |
| Differential, seeds 200000, 60000000 | `008238d` | 3,000 models | |
| Every mode, as below | `91720f7` | | |
| Differential, seeds 200000, 60000000 | `9e9f68a` | 3,000 models | 554 s |
| Differential with `--focus`, 6 feature sets | `9e9f68a` | 1,800 models | 707 s |
| Mutation of the 29 examples | `9e9f68a` | 299 mutants | 14 s |
| Metamorphic, 29 examples | `9e9f68a` | 628 runs | 11 s |
| Metamorphic, 457 cases of `tests/` | `9e9f68a` | 8,462 runs | 165 s |
| Metamorphic, 299 generated models | `9e9f68a` | 6,405 runs | 741 s |
| Fuzzing, seed 9 | `9e9f68a` | 10,000 files | 32 s |
| Robustness | `9e9f68a` | 88 cases | |

The seeds are the first of 1,500 consecutive ones. The times leave out minimizing. The summaries are in [`data/`](data), named after revision and run. The generator's models are valid in 99% of cases (2,980 of 3,000 at `9e9f68a`; 1,756 of 1,800 with `--focus`).

The interpreter was corrected before `91720f7`, so its answers there and later are not those of the earlier columns.

## Agreement

Verdicts of `pd` against the answer of the interpreter. "Incomplete" means that the interpreter stopped at a bound before it had tried everything.

| `pd` | Interpreter | `3c56feb`, 4,500 | `d166223`, 3,000 | `5c546a9`, 1,500 | `008238d`, 3,000 | `9e9f68a`, 3,000 | `9e9f68a`, focus, 1,800 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Satisfied | holds or witness | 2,146 | 1,448 | 698 | 1,434 | 1,527 | 1,057 |
| Satisfied | holds, incomplete | 928 | 638 | 352 | 552 | 508 | 510 |
| Satisfied | no witness (also incomplete) | 92 | 1 | 1 | 0 | 0 | 1 |
| Satisfied | counterexample | 1 | 1 | 0 | 4 | 0 | 0 |
| Satisfied | no answer | 116 | 69 | 38 | 56 | 59 | 116 |
| Violated | counterexample | 7,349 | 5,051 | 2,519 | 4,829 | 4,865 | 3,651 |
| Violated | holds | 3 | 1 | 1 | 5 | 5 | 3 |
| Violated | holds, incomplete | 21 | 13 | 7 | 11 | 13 | 12 |
| Violated | no answer | 365 | 231 | 129 | 191 | 201 | 290 |
| Unsupported | any | 1,134 | 766 | 411 | 782 | 767 | 923 |

- *Satisfied, counterexample:* all six in this table are mistakes of the interpreter, see below. With `--focus` there was a real one at `91720f7`, `proof-of-another-actor`.
- *Satisfied, no witness:* a search that finds nothing within its bounds refutes nothing. The wrong ones among them are the critical finding, 91 models at `3c56feb`. At `9e9f68a` such claims are searched again with one object per type; the one that remained is not refuted by that.
- *Violated, holds:* the comparison repeats these with larger bounds, and the interpreter then found the failure. Two seeds per 4,500 models stayed undecided (`violated-unconfirmed`), and three of 4,800 at `9e9f68a`.

The interpreter gave no answer for 170 of the 4,464 models at `3c56feb`, mostly because it ran out of its 1.5 GB of memory. For 1,135 its answer was incomplete. At `9e9f68a` it decided 3,403 of the 4,736 valid models completely and 1,136 incompletely, and gave no answer for 197.

## Incompleteness

`Unsupported` goals by limitation code, at `d166223` (3,000 models). "Decided" counts those that the interpreter answered completely.

| Code | Goals | Interpreter decided | Of these |
| --- | ---: | ---: | --- |
| `L-bound` | 449 | 383 | 282 witness, 100 no witness, 1 holds |
| `L-induction` | 121 | 90 | 88 holds, 2 counterexample |
| `L-conflict` | 106 | 54 | 45 holds, 9 witness; 23 more have no start |
| `L-steps` | 71 | 49 | 48 no witness, 1 witness |
| `L-binding` | 18 | 0 | 15 undefined |
| `L-internal` | 1 | 1 | holds; see seed 2125 below |

The largest loss is `L-bound` where a witness exists: "some history" claims in open families.

## Speed

Other work ran on the machine: at a load of 10 to 24 on 10 cores up to `5c546a9`, builds at `008238d`, and one more check at a time at `9e9f68a`. The times are upper bounds.

| Differential run | `pd` p50 | p95 | Maximum | Over 30 s |
| --- | ---: | ---: | ---: | ---: |
| `3c56feb`, seed 1000 | 499 ms | 3,963 ms | > 30 s | 14 |
| `3c56feb`, seed 200000 | 543 ms | 4,812 ms | > 30 s | 14 |
| `3c56feb`, seed 7000000 | 569 ms | 3,999 ms | > 30 s | 11 |
| `d166223`, seed 1000 | 342 ms | 4,268 ms | > 30 s | 16 |
| `d166223`, seed 40000000 | 455 ms | 3,727 ms | > 30 s | 6 |
| `5c546a9`, seed 1000 | 507 ms | 6,101 ms | > 30 s | 10 |
| `008238d`, seed 200000 | 242 ms | 4,095 ms | > 30 s | 2 |
| `008238d`, seed 60000000 | 480 ms | 7,726 ms | > 30 s | 14 |
| `9e9f68a`, seed 200000 | 124 ms | 1,451 ms | > 30 s | 2 |
| `9e9f68a`, seed 60000000 | 142 ms | 1,618 ms | > 30 s | 2 |
| `9e9f68a`, six focus runs | 139 to 581 ms | 1.7 to 13.2 s | > 30 s | 19 |
| `d446623`, seed 310000, 1,000 models | 66 ms | 575 ms | 9.8 s | 0 |
| `d446623`, seed 82000000, 1,000 models | 57 ms | 563 ms | 10.7 s | 0 |

The slowest models are the timeouts. Seven of them were run again at `3c56feb`, at the same time and with 110 s: six ended after 33 to 102 s, seed 1241 did not end. Their seeds are in the summaries.

One check at a time on an idle machine:

| Case | `008238d` | `9e9f68a` |
| --- | ---: | ---: |
| p50, first 200 models of seed 200000 | 160 ms | 77 ms |
| p95, first 200 models of seed 200000 | 2,466 ms | 703 ms |
| 10 independent entities | | 0.7 s |
| 20 independent entities | 15.2 s | 4.5 s |
| 30 independent entities | 123 s (`d166223`, busy) | 17.3 s |
| 50 independent entities | over 150 s (`d166223`, busy) | 116 s |
| Chain of 60 required calls, each with its own promise | 94 s | 23 s |
| `still-slow`, original | 37 s | 30 s |
| `solver-push-canceled`, original | 18 s, then exit code 3 | 18 s, with a report |
| `--world` and `--start` with 20,000 instances | | 0.2 s, `L-scope` |

After the solver work of `d446623`, again one check at a time on an idle machine. The first column is `542dc68`, the revision just before. "Jobs" is `--jobs`; the default on this machine is 4.

| Case | `542dc68`, Z3 4.13.3 | `d446623`, 4.13.3, 1 job | 4.13.3, 4 jobs | 5.5.0, 4 jobs |
| --- | ---: | ---: | ---: | ---: |
| 200 models of seed 200000, sum | 105 s | | 37 s | 54 s |
| p50 of these | 70 ms | | 52 ms | 50 ms |
| p95 | 690 ms | | 588 ms | 600 ms |
| Slowest | 26.5 s | | 8.9 s | 10.6 s |
| 10 independent entities | 1.0 s | 0.5 s | 0.2 s | 0.2 s |
| 20 independent entities | 6.5 s | 2.1 s | 0.8 s | 0.7 s |
| 30 independent entities | 24.0 s | 6.5 s | 2.3 s | 2.0 s |
| 50 independent entities | 114.8 s | 33.6 s | 11.3 s | 10.5 s |
| Chain of 60 required calls | 27.6 s | 16.4 s | 6.0 s | 5.7 s |
| `still-slow`, original | 44.2 s | 5.4 s | 5.1 s | 27.5 s |
| `still-slow`, shrunk | 11.2 s | 4.1 s | 4.0 s | 4.2 s |
| `solver-push-canceled`, original | 20.9 s | 19.8 s | 20.5 s | 14.9 s |

All verdicts of the 200 models are the same in every column. `solver-push-canceled` is not faster: its time goes into a few proofs that Z3 does not finish.

Seeds 310000 to 310999 and 82000000 to 82000999 were checked with `542dc68` and `d446623`. No decided verdict got lost and none was reversed. Five were gained: three times `M0.n2` (seeds 310597, 310968, 82000768) and once `T1.c25` (82000147) are `Satisfied` instead of `L-induction`, and `T1.m6` (310329) is `Conflicted`. The interpreter agrees with all five, with `T1.c25` only for one object per type. For seed 82000401 another of two minimal contradictions is reported. `diff` found no critical, high or medium disagreement on these seeds.

What changed up to `9e9f68a`: commands go to Z3 in batches, the values of a model are read at once, the premises of a proof are found by halving, and hypotheses about unrelated parts of the model stay out of a proof ([semantics](../semantics.md), B3).

Independent entities still cost more than each one alone. When undeclared callers are considered, there are about 2N obligations for each goal, and each has to say what does not change.

## Discrepancies

Reproducers are in `tests/stress-findings/NAME/`, each with the model, the output of both programs where there was any, and a diagnosis. Which commit fixed a defect is read from the commit messages, except for `d166223`; what was checked is that the result differs at `5c546a9`.

### Critical

| Reproducer | Fault | State | Diagnosis |
| --- | --- | --- | --- |
| `some-object-may-not-exist` | `pd` | Fixed (`d166223`) | `for some T(x): sometime P` was `Satisfied`, although a start without any `T` is admitted. 91 of 4,500 models at `3c56feb`, none later. |
| `unmentioned-participant-not-live` | `pd` | Fixed (`91720f7`) | A boundary at which a participant was not live counted for temporal claims that do not mention it: `sometime` was `Satisfied` without a witness, `always` and `never` `Violated` without one. The interpreter had the same defect. |
| `proof-of-another-actor` | `pd` | Fixed (`aa1af33`) | The proof that an introduction does no harm assumed that the arguments of one method exist, and was reused for external actors. |

### High

| Reproducer | Fault | State | Diagnosis |
| --- | --- | --- | --- |
| `callee-spoils-constraint` | `pd` | Fixed (`ae261ed`) | A callee may break a constraint through further calls, and the caller cannot repair it. Feasibility passed and the design was accepted. |
| `hidden-row-false-conflict` | `pd` | Fixed (`7c26d6c`) | A method was `Conflicted` because of a hidden state that never occurs. The same report proved that it never occurs. |
| `hidden-row-never-exists` | `pd` | Fixed | A method was `Conflicted` because of hidden rows of objects that it does not introduce. |

### Medium

| Reproducer | Fault | State | Diagnosis |
| --- | --- | --- | --- |
| `concrete-method-on-abstract-entity` | `pd` | Fixed (`bb56d02`) | Feasibility was inconclusive for ever. |
| `thirty-nested-quantifiers`, `huge-scope` | `pd` | Fixed (`0ca6c1b`) | Aborted when out of memory (signal 6). |
| `slow-unique-in-self-claim` | `pd` | Answers at `5c546a9` | Nine lines, no answer in 60 s before. |
| `unrelated-entity-loses-proof` | `pd` | Fixed | An entity without methods turns `Satisfied` into `Unsupported`. |
| `unrelated-method-gains-proof` | `pd` | Fixed | `sometime (x = x)` is `Unsupported` until the entity has some method. |
| `conflict-lost-at-larger-scope` | `pd` | Fixed | `Conflicted` with `--scope` 2 and 3, only `L-induction` with 4 and 5. |
| `solver-push-canceled` | `pd` | Fixed (`6570d64`) | Z3 answered "push canceled", and `pd` ended with exit code 3. Now that query is `Unsupported` (`L-solver`). |
| `still-slow` | `pd` | Faster (`d446623`) | 30 s, and 8 s for the shrunk model, mostly in Z3 while looking for an input without a legal result. Now 5 s and 4 s. |
| `unrolling-too-large` | `pd` | Fixed (`d446623`) | One history of methods that invoke each other takes gigabytes as a formula. Slow, and an abort where memory is limited. Now its size is counted while it is built, and feasibility is inconclusive (`L-scope`) after 17 s. |

At `9e9f68a`, 23 of the 4,736 valid models gave no answer in 30 s. Their seeds are in the summaries. Most were not examined one by one.

### Low

| Reproducer | Fault | State | Diagnosis |
| --- | --- | --- | --- |
| `oracle-ignores-unmentioned-self`, `oracle-ignores-unmentioned-choice` | `pudding-ref` | Fixed | It tested temporal claims also where a fixed participant is not live, if the claim does not mention it. |
| `oracle-external-sequence` | `pudding-ref` | Fixed | An external action was a sequence of actions instead of one. |

- `supports` may list `Job.owner#given`, which `--without` refuses because it is a goal (`tests/decisions/Q17e-singular-given/established`).
- A `z3` that never answers is given up after 30 s with exit code 3 (120 s before `d446623`), also with `--timeout 1000`.
- Seeds 2125 and 201495 gave `L-internal`, "failed to spawn thread", under a memory limit of 3 GB. The limit counted addresses that glibc sets aside for each thread. Fixed in `pd` (a missing thread is a missing solver) and in this tool.
- Seeds 1229 and 7000581 gave no report once each at `3c56feb`. Seed 1229 did not repeat it in 125 runs; seed 7000581 is one of the slow models.

### Mistakes of this tool

- 15 `unrelated-method-rejected`: the method was added below a parent that closes its method list. Corrected.
- `Satisfied` without a witness was not reported if the interpreter's search was incomplete, which hid `unmentioned-participant-not-live`. Such claims are now searched again with one object per type.
- One `scope-flip` was rated critical. It is `conflict-lost-at-larger-scope`, where no two answers contradict each other. Corrected.

## What passed

The same holds at `9e9f68a`, with the numbers given here unless others are named.

- Renaming, reordering, `pd fmt`, splitting into two files and other solver seeds never changed a verdict (1,371 + 87 + 894 runs with other seeds alone).
- An unlisted writer was always noticed (218 cases), and `--without` never left a claim resting on what was removed (723 cases).
- No mutant led to a critical or high disagreement: 288 valid ones of 299, see [`mutations.md`](mutations.md).
- 20,000 damaged files, and 10,000 others at `9e9f68a`: no crash, no hang, exit codes 0 to 3 only.
- 40 checks at once gave the same output, and 30 writers of receipts did not damage them. Malformed observation files and missing or broken `z3` programs give exit code 3 with a message.

## Hidden state

An external review found a method that was accepted although it cannot choose without knowing what it may not read. `pd` compared hidden worlds in pairs, and three of them can leave no common answer although each two do. The interpreter could not notice, because it let a method look at the whole world. Now both ask for one choice in all worlds that look the same, `pd` with a solver and the interpreter as a game over sets of worlds. `--focus hidden` generates models with private attributes on which results and writes depend.

| Run at `6f29607`, 2 jobs | Models | Critical, high | Others |
| --- | ---: | ---: | --- |
| `--focus hidden --seed 1 --count 2000` | 2,000, all valid | 0 | none |
| `--seed 80000000 --count 1500` | 1,500, 1,490 valid | 0 | 84 without an answer from the interpreter, 1 `violated-unconfirmed` |

- The version before the fix has 11 `feasible-stuck` and 1 `conflicted-feasible` among seeds 1 to 3000 with `--focus hidden`, so the campaign finds the defect.
- In the hidden models `pd` leaves 169 methods undecided. The interpreter finds 30 of them stuck and 138 able to finish.
- One disagreement during the work was a mistake of the interpreter: it let a method learn from a call to itself what only the same promise could tell it. Corrected (`tests/adversarial/observability/asks-itself`).
- A method that `pd` proves to finish for any number of objects must not be stuck in the interpreter (`proved-stuck`, critical): none. Nor did any of the 705 methods proved in `tests/` and `examples/` get stuck with `--scope` 4 or 5.
- An audit by hand found one more wrong `Satisfied` that no campaign had shown, because it needs three objects besides the acting one: `tests/adversarial/feasibility/promise-kept-only-in-small-worlds`.

## What was not tested

- **Refinement by overrides.** Conflicts that come from it are left out of the comparison.
- **Models where the interpreter gave no or an incomplete answer.** There an agreement says little.
- **Mistakes that `pd` and the interpreter share.** One was found only when the interpreter was corrected.
- **More than small models.** Generated ones have a median of 18 lines. Few use a singular `given` (46 of 4,500) or bind a result (43).
- **Source changes on cases with several files, `--root` or `--world`**: 97 of the 457 cases.

## What remains

1. The cost of many independent entities, which still grows faster than their number, and proofs that Z3 does not finish.
2. A search in smaller histories for a method whose history is too large.
3. Other seeds, above all with `--focus`: the last critical finding came from a feature set that had not run before.

To repeat the campaign:

```sh
cargo build --release --workspace
mkdir -p /tmp/stress-bin && cp target/release/pudding target/release/pudding-ref /tmp/stress-bin/
S="target/release/pudding-stress"; C="--bin /tmp/stress-bin --jobs 6 --timeout 30 --work-limit 1500000"
$S diff --seed 200000 --count 1500 $C --out diff-200000.json --save found --each 2
$S diff --seed 60000000 --count 1500 $C --out diff-60000000.json --save found --each 2
$S diff --focus steps,arrival,births --seed 1 --count 300 $C --out focus.json --save found --each 2
$S mutate $C --table docs/stress/mutations.md
$S meta --on examples $C; $S meta --on tests $C
$S meta --on generated --seed 500000 --count 300 $C --save found --each 2
$S fuzz --seed 9 --count 10000 --bin /tmp/stress-bin
$S robust --bin /tmp/stress-bin --timeout 150
```

`--focus` was run with `calls,results,refusals`; `given,wide`; `effects,behavior,calls`; `parent,abstract,override,calls,refusals`; `gates,policies,inventories,calls` and `steps,arrival,births`. The whole list takes about 70 minutes, much of it for minimizing slow models.
