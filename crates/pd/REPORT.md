# Report format, version 2

Version 2 says `actions`, `action`, `actions_of`, `unknown_actions_of` and `action_seal` where version 1 said `methods`, `method`, `methods_of`, `unknown_methods_of` and `method_seal`.

`pudding check --json` and `pudding evidence --json` print this document. `--output FILE` saves it, and `pudding report FILE` shows a saved one without running anything. `src/report.rs` defines the format; `src/render.rs` turns it into text.

A reader must accept unknown members. `version` changes when a reader of the previous version could misread the document. Optional members are `null` when absent. Spans are `{file, line, column, end_line, end_column}`; lines and columns count from 1, columns in bytes, and the end is exclusive.

## Which document you have

| Member present | Meaning |
| --- | --- |
| `acceptance` | A report, described below. |
| `diagnostics` without `acceptance` | The source was only validated, or is invalid. |
| `result` | The answer of another command, such as `scope` or `explain`. |
| `error` | The command did not run (exit 3). `error.kind` is `environment`. |

All of them have `version`, `command` and `exit`. Wrong usage of the command line prints no document, only a message on standard error.

A validation document has `mode` (`syntax-only` or `full`), `files` (paths), `diagnostics` and `checks`. `checks` lists what was validated: `syntax`, and `static` when names, types and permissions were checked too. Without `static`, exit 0 means only that the files parse.

## Sections

| Member | Contents |
| --- | --- |
| `phases` | What the run did: `link`, `verification` (consistency, feasibility and goals), `evidence`. `pudding check` runs all three and `--offline` leaves out `evidence`; `pudding evidence` leaves out `verification`. `null` in reports of older versions. |
| `source` | `entry`, the design in `root` (the model of `--model`, `null` for the whole entry file), the target in `claim` with its `target_kind` (`model`, `entity`, `action`, `claim`, or `null` for another declaration), `empty` (nothing is declared that could be checked), `files` with `sha256`, role `selections` (`role`, `realization`), `observations` (file and digest for `--world` or `--start`) with `observation_mode` (`world` or `start`), `without`, `open_inventories`. |
| `settings` | What else the run was asked to do: `trust_evidence` (with `--trust-evidence`; nothing else grants trust), `reuse_receipts`, `review`, `depth`, `evidence_timeout_ms`, `jobs` (`null` if not given) and `z3` (the solver as it was named, `null` when none was needed). `null` in reports of older versions. |
| `stale_files` | Set by `pudding report`: the sources and observations that changed since the run or cannot be read. `null` if there are none. A report does not say where it ran, so relative paths are looked up from the working directory of `pudding report`. The rest of the document stays as it was saved, `acceptance` and `exit` included, so a script that reads a saved report must look here first. |
| `diagnostics` | Warnings and notes: `code`, `severity`, `message`, position, `help`, `related`. |
| `checks` | `link`, `consistency`, `feasibility` and `dependencies` (the `checks R without P` lines, `null` when there are none), each `{status, detail}`; the number of applicable `goals` and of `goals_inapplicable`; the IDs in `stuck`, `no_success` and `not_applicable`; `missing_context` with what each inapplicable goal `requires`. |
| `claims` | One entry per claim, described below. |
| `assumptions` | Everything in scope that is marked `:: assumption`, whatever kind of clause it is (constraint, action clause, policy, inventory or seal; a mark on a row is listed as its inventory): `id`, `reason`, `span`. Listed whether or not a proof needs it. |
| `inventories` | Seals and inventories that a proof used: `id`, `kind`, `relied_on_by`, `span`. |
| `evidence` | `items`, `gaps`, `covered`, `receipts`, described below. Never changes a verdict. |
| `solver` | `name`, `version`, `seed`, `scope`, `depth` (of the review: a number or `"all"`), `steps` (outer steps of the histories searched), `timeout_ms`. `null` when no solver ran. |
| `acceptance` | `accepted`, `target`, `mode` (`no_assumptions`, `require_evidence`, `offline`, `fail_on_warning`), `reasons`. **If `target` is not `null`, `accepted` is about that target alone.** `accepted` is `null` if the design was not verified, as with `pudding evidence`. |
| `exit` | The exit code of the run. |

A check or judgment `status` is `passed`, `failed`, `inconclusive`, `not_applicable` or `not_run`. Neither `inconclusive` nor `not_run` counts as passed.

- `stuck`: actions with a reachable input that leaves them no legal continuation. Prevents acceptance.
- `no_success`: consistent actions that can never succeed. Reported only.
- `usability`: remarks on actions that can never be invoked, guards that nobody evaluates, and attributes that no operation changes. Present only if there are any. No verdict depends on them.
- `not_applicable`: goals without meaning in this mode, such as start guards under `--world`. They neither passed nor failed, and `goals` does not count them.

`limitation.code` is one of `L-steps` (a form of claim or action that is not analyzed), `L-scope` (no proof, and no counterexample within the scope), `L-solver` (undecided or out of time), `L-constraint` (a constraint could not be used), `L-binding` (an unestablished singular `given`), `L-conflict` (it would hold only because of a contradiction), `L-assumption` (proved only with a marked line that grants or demands something, under `--no-assumptions`), `L-coverage` (the observations leave it open), `L-induction` (some step may break it, and no history was found that does), `L-bound` (a search within bounds found nothing), `L-replay` (a counterexample was not confirmed by evaluation) and `L-internal` (a defect in the verifier). `docs/limitations.md` explains each with an example.

### Claims

| Member | Contents |
| --- | --- |
| `id` | `Owner.name`, or a generated `Owner.member#kind[n]`. Ordinals move when clauses are inserted, so do not match saved results by them. |
| `kind` | `goal` (a `requires`), `given` (uniqueness of a singular `given`), `constraint` (an `ensures`) or `action` (feasibility or refinement of an action). |
| `verdict` | `Satisfied`, `Violated`, `Conflicted` or `Unsupported`. `null` only for a constraint: it is part of the model and nothing about it was proved. |
| `statement`, `span` | Source text and position. |
| `judgments` | Steps of the argument: `name`, `status`, `detail`. |
| `supports` | IDs used by the proof that was found. |
| `assumptions_relied_on` | The `supports` that are marked `:: assumption`. The proof does without a marked `ensures` if it can, so one is listed only when it is needed. No such proof is looked for with other kinds of clauses. |
| `transaction_boundaries` | Constraints in the proof that compare a committed world with the one before. An outside caller may combine any actions it is allowed in one commit, so these are what the proof assumes about where commits are. `null` if it needs none. |
| `unestablished` | Goals this claim needed that are not established. |
| `vacuity` | Why the claim holds without saying anything. |
| `limitation` | `code` and `text` for an `Unsupported` that `unestablished` does not explain. |
| `counterexample` | See below. |
| `open_inventories` | `null` without `--open-inventories`. See below. |

`open_inventories` says what happened to a goal when inventories and seals were withdrawn: `outcome` is `survived`, `depended` (there is a counterexample now), `undecided` (the proof used them, and there is neither another proof nor a counterexample) or `not-proved` (not proved with them either). `bounds` has the inventories and seals in the proof that was found with them, and `action` the step that they no longer exclude. With `reachable` that step ends a history from an admitted start; without it nobody has shown that it can happen.

`checks.goals` counts the claims of kind `goal` and `given`. Zero goals is a valid result. The text says "this model states nothing to prove" only if there are no inapplicable goals either.

A `counterexample` has `bindings` (`name`, `value`) for the variables of the claim, an optional `note`, and `worlds` in order. One world is a snapshot; several are a history from an admitted start. Each world has a `label`, the outer `step` that led to it (`null` for the first), the `events` inside that step, its `objects` (`name`, `entity`) and `facts` (`relation`, `arguments`, `value`). A `null` value means the claim fails either way.

### Evidence

`items` has one entry per supplied annotation: `id`, `annotation`, `status`, `detail`, `span`, `requested_coverage`, `reported_coverage`, `coverage` and `reused`. The annotation requests a coverage, the checker reports one (`null` if it does not), and `coverage` is what a passing check established: `exhaustive` or `sampled`. All three are `null` for a citation. `reused` is the time of the run whose receipt was used in place of a new one (`--reuse-receipts`).

| Status | Meaning |
| --- | --- |
| `passed` | Ran and passed. |
| `failed` | Ran and did not pass. Not a refutation of the claim. |
| `blocked` | Not run, because evidence commands are not trusted. |
| `stale` | Ran, but on files that differ from the current ones. |
| `unavailable` | The program or cited file is missing. |
| `inconclusive` | Timeout, malformed result, or a checker that reached no conclusion. |
| `skipped-offline` | Not run because of `--offline`. |

`gaps` lists claims in scope without evidence: `id`, `required`, `detail`. A gap with `required` comes from `:: requires evidence` and always prevents acceptance; the others do so only under `--require-evidence`. `covered` lists goals that need no evidence of their own because of a proof: `id`, `via` (what the proof rests on, empty if it rests on nothing beyond the declarations) and `detail`. `receipts` has `id`, `status` (`matched`, `missing`, `stale`) and `detail`, as things stand after the run. It includes claims without any check and receipts whose clause is gone.

## Acceptance and exit code

`Report::conclude` derives both. A run is accepted when every check passed or is not applicable, no action is stuck, every claim that is not a constraint is `Satisfied`, every item of evidence passed and no required gap remains. `--no-assumptions`, `--require-evidence` and `--fail-on-warning` add their conditions. `reasons` lists everything that prevents acceptance.

An accepted run exits 0 and any other exits 1, with one exception. `--offline` is never accepted, but exits 0 when the formal result passes, because the preview that was asked for succeeded. Scripts that gate on acceptance must read `acceptance.accepted` or not use `--offline`.

An empty design is never accepted and exits 1, with `--offline` too. `reasons` then has `the design is empty`.

`pudding evidence` has `command` set to `evidence`. It verifies no design, so `accepted` is `null` and `phases` has no `verification`. `reasons` lists what its evidence lacks. It exits 0 if the evidence passed and 1 if not. No claim inherits coverage from a proof. The text ends in `EVIDENCE PASSED` or `EVIDENCE NOT PASSED`. With `--offline` it lists what would run.

`pudding report` exits 0 if it can read the document, whatever the saved run found and whether or not files changed since; `exit` in the document has the exit code of that run.

`pudding check ENTRY TARGET` judges and reports only what the target owes: a claim itself, the contract of an action, everything declared in an entity or model, and what an entity inherits. The design is the same as without a target, so `link`, `consistency` and `feasibility` are about all of it and can prevent acceptance.

`pudding receipts` runs nothing and gives a `result` with `id` and `receipts`. Each entry has the members above, `annotation`, the `file` on disk and the stored `receipt`, whose format `crates/pudding-evidence/README.md` describes.

## Results of the inspecting commands

These commands give a `result` instead of a report. Their output does not depend on time or on the order of anything, so the same source gives the same bytes. A claim is named by its ID (`Owner.name`, `Owner.member#kind[n]`, without `~` or parentheses) or by the end of it if only one ID ends so. An ambiguous end exits 3 and lists the candidates. All commands look up IDs in this way, in the design that `--model` selects.

A *declaration* below is an object with `id`, `kind` (such as `guarantee`, `frame`, `block`, `grant`, `direct inventory`, `action seal`), `text`, `assumption` (the reason or `null`) and `span`. A *failure* has `class`, `text`, `judgment` (`name`, `detail`), `limitation`, `action` (the last step in one line), `counterexample` (a history or world that is admitted) and `unreached` (a step that defeats the proof, from a world that nobody has shown to be reachable). Do not present `unreached` as a counterexample.

| `class` | Meaning |
| --- | --- |
| `reachable-violation` | An admitted start or history breaks the claim. |
| `observed-violation` | Every completion of the snapshot breaks it. |
| `induction-gap` | Some step may break it, but no history was found that gets there. |
| `missing-coverage` | The observations leave it open. |
| `solver-inconclusive` | The solver gave up or ran out of time. |
| `bound-reached` | Neither proof nor counterexample within the bounds. |
| `missing-analysis` | This version cannot decide it. |
| `missing-dependency` | It needs a claim that is not established. |
| `assumed` | It is proved only with a marked line, and `--no-assumptions` was given. |
| `conflicting-premises` | The constraints contradict each other. |
| `infeasible` | An action cannot do what it promises. |

### `pudding scope`

`root` (empty for a file), `model` (the resolved design: `owners`, `types`, `relations`, `actions`, `claims`, `policies`, `inventories`, `seals`, `roles` and so on) and `authority` (per verb and target: `gates`, `delegations`, `blocks`, `inventories`, `direct_actors`). It says what policy admits, not what happens.

With `--diff FILE` the result compares FILE, a saved `pudding scope --json`, with the design now. It exits 0 with or without differences.

| Member | Contents |
| --- | --- |
| `baseline`, `baseline_root`, `root`, `identical` | What was compared. |
| `declarations`, `permissions`, `selections`, `inventories` | `added` and `removed` (`kind`, `id`, `declaration`), and `changed` (`kind`, `id`, and `members` with `before` and `after`). |
| `permissions.effective` | Targets of both designs whose direct actors differ: `gained`, `lost`, `changed` (other conditions). |
| `affected` | Goals that a change may concern: `id`, `basis`, `through`. |
| `proof_data` | Whether the baseline had supports. |

File names are not compared, so renaming a file or an import alias is no difference. A clause without a name is matched by owner, kind and text, and shown as `Owner.member#kind: text`, because its number moves when another clause is inserted.

`affected` is syntactic reach and is meant to err on the side of too many: a goal is listed if its formula, followed through definitions, names a changed item, or if constraints and actions connect the two. It is no verdict. To have it use proofs as well, add the report of `pudding check --json` for the baseline as the member `check` of the saved document: `jq --slurpfile c check.json '.check = $c[0]' scope.json`.

### `pudding explain`

It exits 0 whatever the verdict is. For a goal:

| Member | Contents |
| --- | --- |
| `id`, `kind` | The declaration, and `goal`. |
| `claims` | One claim as in a report per copy (an inherited goal has several). |
| `definitions` | What the claim speaks about: `id`, `kind`, `text`, `read_by`, `span`. |
| `permissions` | Who may change that directly, as in `authority`. `null` for a snapshot. |
| `supports` | For a proved claim: `minimal`, `unsure`, and the declarations of one support under `guarantees`, `contracts`, `frames`, `policies`, `inventories` and `seals`, each with `bears_on` and `evidence` (`status`, `detail`). |
| `failure` | For any other claim. |
| `needs` | Other claims it needs: `id`, `established`. |
| `evidence` | For the claim itself. `status` is one of the evidence statuses or `missing`. |

For a declaration that proofs rest on, the result is the declaration with `premise`, `used_by` and `evidence`. For an action it has `kind` `action`, `contract`, `feasibility` (`status` is `feasible`, `stuck`, `conflicted`, `never-succeeds` or `undecided`), `failure` and `span`.

### `pudding why-not`

It exits 0 whatever it finds.

| Member | Contents |
| --- | --- |
| `id`, `claim`, `withdrawn` | The claim as in a report, and what this run withdraws. |
| `failure` | `null` if there is nothing to explain, with a `note`. |
| `action` | `actors`, `changes` and `introduces` of the failing step. |
| `relevant` | Declarations that bear on it, with `in_force` and `why`. This is a pointer and not a result. |
| `candidates`, `default_candidates`, `candidates_left` | Changes to try, each a declaration with `change` (`restore` or `withdraw`); whether they were chosen by default; how many of those were left out. |
| `trials` | Sets of up to three changes: `changes`, `proves_claim`, `verified_remedy`, `problems`, `rechecked` (`name`, `passed`, `detail`). |
| `exhausted` | Whether every set of candidates was tried or contains a remedy. |
| `suggestions` | Ideas that were not tested. |

A candidate that is withdrawn in this run (`--without`, `--no-assumptions`, `--open-inventories`) is restored, and any other is withdrawn. `verified_remedy` requires that the claim is proved, that this does not merely assume it, that consistency and feasibility passed, that no other goal was lost or became vacuous, and that every action for which a history with a success was found still has one. Targets of `pudding witness` are not part of the source and are not checked again.

### `pudding ways --supports`

It exits 0, or 1 if the claim is not proved. `id`, `mode` (`supports`), `withdrawn`, `proved`, `status` (`proved`, `refuted` or `incomplete`), `supports` (`ids`, `minimal`, `unsure`, `cut`, `elements`), `complete`, `incomplete` (reasons), `considered` (restrictions in force) and `runs`.

A support is a set of restrictions that proves the claim, together with the declarations that only allow things. The proof is repeated with restrictions withdrawn, because a proof by induction is more than one solver query, so a core of one query is not a support. `minimal` means that there is a counterexample without any one of them; for those in `unsure` there was neither a proof nor a counterexample. `complete` is true only if `--all` was given and the enumeration ended: withdrawing one member of each support, in every minimal way, gave a counterexample.

### `pudding ways --routes`

It exits 0. The target is an effect, a stored relation, a type (who creates it) or an action. `id`, `mode` (`routes`), `verb`, `routes`, `excluded`, `gaps`, `complete` and `incomplete`.

| Member of a route | Contents |
| --- | --- |
| `actors`, `direct` | The outer actor first. The last one performs the act itself. |
| `from_outside` | Whether external actors may invoke the first one. |
| `authorized` | `always` or `conditionally`; the conditions are in `calls` and `action`, with the clauses that require them in `required_by`. |
| `contract` | `action` (`required` or `allowed`) and `feasible`: whether the actions on the route can keep their contracts. `null` is undecided. |
| `witnessed`, `history`, `witness_note` | Whether a bounded history was found that takes the route. A route without one is not shown to be impossible. |

`excluded` has actors with authority that an inventory or their own clauses rule out (`actor`, `reason`, `by`). `gaps` lists who may take part without being declared (`kind` is `unsealed-owner`, `unknown-descendants` or `external`). Without `--all` routes have at most one call, with it at most three. Routes with a repeated actor are never listed.
