# Test corpus

Sources, observation files and expectations for the regression suite. There is no Rust here: `crates/pd/src/golden.rs` discovers every `*.toml` below `tests/`, except in `archive/`, and runs the case it describes. `PD_GOLDEN=syntax|static|full` selects how much is asserted.

Most expectations were derived by hand from the specification, `docs/semantics.md` and the confirmed decisions. The exceptions are `limitations/`, which records what the verifier cannot decide, and `adversarial/`, see its own `README.md`. Labels such as D72, Q17 and "answer 4" number decisions about the language; [`docs/semantics.md`](../docs/semantics.md) says more. Notes also name scripts such as `check_semantics.py` or `pudding_states.py`. They come from the design of the language and are not in this repository. **When a case fails, first decide which side is wrong.** Start with [the ones I am unsure about](#expectations-i-am-unsure-about).

## Layout and counts

| Directory | Cases | Contents |
| --- | ---: | --- |
| `decisions/` | 106 | Regressions named in the confirmed decisions |
| `conformance/` | 35 | 11 rows of the conformance table |
| `static/` | 268 | 109 static rules, accepted and rejected |
| `oracles/check-semantics/` | 38 | 36 revised semantic checks, and 2 with a reachable bad state |
| `oracles/permissions/` | 288 | 288 permission cases and their generator |
| `oracles/audit/` | 16 | 16 mappings |
| `oracles/rollout/` | 30 | Orders and enabled pairs |
| `oracles/quarantine/` | 6 | Reachable configurations |
| `oracles/two-files/` | 47 | Revocation study |
| `oracles/relational/` | 39 | Relational queries |
| `limitations/` | 17 | One example per limitation, see `docs/limitations.md` |
| `access-migration/` | 84 | Who may invoke and create what, and what proofs rest on then |
| `authority/` | 90 | Wildcards, creation, roles, overrides, recursion |
| `inheritance/` | 57 | Open and final entities, extension |
| `facts/` | 55 | Facts, change inventories, the environment |
| `atomicity/` | 43 | Operations and calls |
| `outcomes/` | 87 | Acceptance, refusal and `reachable` |
| `adversarial/` | 300 | Models written to provoke wrong verdicts |
| **Total** | **1,606** | With the 29 in `examples/expect/`: 1,635 |

`Cases` counts expectation files. Several cases can share one source.

- `decisions/<Qn>-<slug>/` holds the regressions of the first decisions, and `decisions/<Dn>-<slug>/` those of later decisions. Files in one directory differ in one thing where the decision allows it.
- `conformance/<nn>-<slug>/` follows the rows of the "Conformance cases" table in an earlier edition of the specification, in order.
- `static/<rule>/` has `accept` and `reject` (or `reject-1`, `reject-2`, …). All run with `--syntax-only`, so acceptance does not depend on the solver.
- `facts/` has the controls of the decisions on facts, change inventories and the environment (D72, D73, D74, D76): `outage/`, `reporter/`, `mention/`, `inventory/`, `frames/` and `seals/`. Several restate `check_change_sources.py` and `check_environment.py`; the notes say which.
- `atomicity/` has the controls of the decisions on operations and calls (D51 to D55, D57 to D59): `boundary/`, `composed/`, `unlisted/`, `nested/`, `deliveries/`, `only-while/` and `backup/`. The expectations of `boundary/` and `composed/` were derived by hand from the decisions, because the verifier and the reference interpreter used to share the same mistakes there.
- `authority/` has the controls of the decisions on access: `wildcards/` (D95 and access 34), `empty/` (D97), `creation/` (D96), `roles/` (D79, D98), `overrides/` and `recursion/` (D93).
- `inheritance/` has `open/` and `final/` (D94), `extension/` (D80) and `finite/`, which restates finite checks from the design of the language.
- `outcomes/` has the controls of the decisions on acceptance and `reachable` (D77, D81 to D83): `refusal/`, `guards/`, `calls/`, `override/`, `reachable/` and `abstract/`. Verdicts were derived by hand from the decisions; the notes say which cases were changed after a run.
- `archive/` has cases of retired rules. Nothing runs them; each directory says why it is there.
- `oracles/` restates research experiments as sources.
  - `check-semantics/` has the 36 queries of `check_semantics.py`, numbered in their original order. `note` names the query and its original answer.
  - `permissions/` has the 288 two-boundary cases. `generate.py` writes `cases/`; `generate.py --check` compares without writing. Do not edit `cases/` by hand.
  - `audit/` has the 16 mappings for `examples/audit.pudding`: 4 pass `covered`, 2 of those pass `accounted`, 1 of those passes `preserved`.
  - `rollout/` has the six orders (safety and reachability), an unguarded model, the 13 enabled pairs and 3 controls with the guard removed.
  - `quarantine/` has the reachable set and one case that D15 changes.
  - `two-files/` has the before and after models, plus one case per pair of file states and action. Together these cover the 66 transitions, 6 of them bad.
  - `relational/` covers 57 of the 81 queries of `pudding_states.py`.

The 24 relational queries left out:

- Three about open and closed exports are the same as `decisions/Q9-observations`.
- The others need cardinality, ordering, epochs, comparison of two runs, or a loss of information between two models. They have no short, natural source in v0.1.

## Expectation files

`NAME.toml` describes `NAME.pudding` in the same directory. Paths are relative to that directory.

| Key | Meaning |
| --- | --- |
| `exit` | Required. Exit code of the command. |
| `note` | What the case pins and the passage it comes from. For people. |
| `entry` | Source file, when it is not `NAME.pudding`. |
| `root` | Model to select as the design, with `--model`. |
| `flags` | Extra arguments, for example `["--world", "f.json"]`. |
| `command` | Replaces `check`, for example `["witness", "reach", "Latch.closedNow"]`. |
| `goals` | Exact number of goals, singular `given` included. |
| `assumptions` | IDs of all listed assumptions. |
| `error_contains` | Part of a diagnostic, for `exit = 2`. |
| `evidence_doubles` | Helper programs replaced by one that reports success and exhaustive coverage. |
| `receipts_from` | Case to run first; its receipts are kept for this one. |
| `cites` | Unestablished claims that a dependent result must name. |
| `no_success` | Actions reported as having no successful invocation. |
| `stuck` | Actions reported with a reachable stuck input. |
| `not_applicable` | Claims reported as inapplicable to a snapshot. |
| `[[claim]]` | `id` and `verdict`. The ID of an action (`Door.toggle`) refers to its feasibility and is listed only when `Conflicted` or undecided (`Unsupported`). |
| `[[receipt]]` | `id` and `status` (`matched` or `missing`). |

**Older rules.** The expectations hold for the present rules only. `access-migration/` still has the suffix `-4` in the names of expectations from that time.

A claim that a case does not list is not asserted. `error_contains` holds a word that a clear message should include. For errors reported by the parser it has been matched to the actual message; for all other static errors it was a guess that has since been matched to the actual message by `PD_GOLDEN=full`.

Observation files use the shape in decision Q9. Two spellings are choices made here: names are qualified by their enclosing model (`Audit.OldUse.usedFor`), and enum values are written `Purpose.Web`.

## How far this has been checked

- Every source that should parse does parse with `pudding`, and every syntax error is reported (`PD_GOLDEN=syntax`).
- `syntax.py` agrees on all but two accepted sources: `static/layout-tabs/accept` and `static/layout-continuation/accept`. Decision Q16 departs from it in both.
- All cases pass with `PD_GOLDEN=full`, so `pudding` agrees with every verdict, exit code and rejection listed here. `docs/conformance.md` has the numbers.
- `pudding-ref`, a second implementation, agrees with the verdicts of the cases it can run (`cargo test -p pudding-ref --test corpus`).
- The totals 64/136/88, 4/2/1, 13 and 66/6 are recomputed while generating the files. That checks the expectations, not the translation to Pudding.

## Expectations I am unsure about

The documents leave these open. Each says what I assumed. `pudding` now behaves as assumed in all of them.

**Verdicts**

1. `decisions/Q6-inheritance-and-selection/humans-unsealed`: an unknown descendant is a real countermodel, so `Violated`. A tool that treats unknown descendants as missing analysis would say `Unsupported`.
2. `decisions/Q7-behavioral-formulas/each-latch`: `Satisfied`. It needs a witness for every fixed latch, not one found by bounded search. A first implementation may honestly report `Unsupported`.
3. `decisions/Q7-behavioral-formulas/heartbeat-fixed-peer`: `Violated`, by a success that omits the fixed peer, or by an empty peer population. The second is a weak reason and the report should not prefer it.
4. `decisions/Q17e-singular-given/inconclusive`: pins `Unsupported` because v0.1 does not strengthen invariants. The claim is true, so a stronger prover may say `Satisfied`.
5. `decisions/Q17e-singular-given/unconstrained`: the dependent goal is `Unsupported`. A tool that gives the unestablished binding a value could refute it instead.
6. `decisions/Q17g-atomic-rejection/attempt-survives` and `oracles/check-semantics/29-attempt-survives`: `Violated` needs a trace in which an action emits, and a later callee then refuses. I read "check all independent orders" as allowing it.
7. `decisions/Q17g-atomic-rejection/banned-call-attempt`: a call that is both required and banned is `Conflicted`, even though it would always be refused. Since D81 that holds only if the caller owes a success; here it says `accepts if true`.
8. `decisions/Q17h-vacuity/independent-counterexample`: the action is `Conflicted` and its goal `Violated` in the same report.
9. `decisions/Q1-guarantees/helper-then-flag-guaranteed`: the helper's goal stays `Satisfied` although its only caller is `Conflicted`.
10. `oracles/quarantine/entity-level-release`: `Violated`, because an unknown action may clear and release in one outer step (D15). The research script said the opposite of a step-per-call model. Confirmed by D52.
11. `decisions/Q3-atomic-steps/*`: written so that the answer does not depend on whether an external actor can combine several calls in one step. D57 has answered it since: they can.

**Flags and commands**

12. `decisions/Q4-assumption-annotation/*-no-assumptions` and `independent-route`: only exit codes are asserted. The documents do not say which verdict a goal shows when it fails only under `--no-assumptions`.
13. `decisions/Q9-observations/start-guard-under-world`: a snapshot whose only goal is inapplicable exits 0, like a model with no goals.
14. `decisions/Q9-observations/one-owner-unknown-jobs`: complete coverage of a relation is taken to include tuples of unobserved objects, so an unseen job would have no owner.
15. `conformance/03-unlisted-writer/coverage-gap`: `--require-evidence` applies to inventories and guarantees even when there are no goals.
16. `conformance/06-mandatory-entry/after-first-flag`: `witness reach` succeeds in a model where the same action is `Conflicted` on other inputs.
17. `witness snapshot` and `witness reach` exit 0 when a witness exists and need no passing `check`. `witness snapshot` still honors guarantees (`oracles/relational/ownership-no-principals`).
18. `decisions/Q11-clause-ids/after`: the status words `matched` and `missing` are mine.

**Static rules**

19. `static/layout-tabs/accept` has a raw tab inside a string. Q16 allows it, while the specification says strings use JSON escapes, which excludes raw tabs.
20. `static/old-not-in-guards`: rejects `old` in an entry guard. The specification implies it ("require an actual pair") without saying it.
21. `static/third-party-block`: rejects a block by `Clerk` on `Robot` creating `Door`. Confirmed by D41: `Clerk` controls neither end and composes neither.
22. `static/descendant-seal-beside-family/reject`: rejects a seal written inside the sealed parent. "Alongside the family" could be read more loosely.
23. `static/anchor-changing-reads/reject` and `static/behavior-not-in-guards/reject`: exit 2. Reporting an unsupported formula with exit 1 is the alternative.
24. `static/time-invokes-changing-selector`: a `given` used as a selector adds `~` to a relational `invokes`.
25. `oracles/permissions`: a grant for an unmarked gate is accepted and has no effect. Since the access migration `W3007` says so, unless the grant delegates something.

**A question that was open behind several cases** is answered: one operation of the outside caller can include several invocations (D57), so goals about consecutive worlds (`enters`, `leaves`, `old`) can fail through combinations that no declared action performs. `atomicity/composed/` has the cases.
