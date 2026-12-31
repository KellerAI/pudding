# pudding-evidence

Connects the claims of a model to a real system. It runs the checks a design supplies with `:: evidence`, compares them with `:: requires evidence`, and lists what is not covered. Standard library only.

The result stands beside the formal verification and never changes a verdict. A check that fails withdraws support for its claim. It does not refute the claim.

```rust,ignore
let analysis = pudding_sema::analyze("design/main.pudding", None);
let options = EvidenceOptions { trusted: true, ..Default::default() };
let report = evaluate(analysis.model.as_ref().unwrap(), &analysis.sources, &options, &supports);
```

`evaluate` is the only function that executes programs. `evaluate_with` takes another `Runner`. `inspect_receipts` compares receipts with a design and `list_receipts` reads them; neither runs anything.

## Supplied checks

Every supplied check in scope runs and must pass, even if another check or a proof covers the same claim. All of these except `passed` prevent acceptance:

| Status | Meaning |
| --- | --- |
| `passed` | Exit status 0 and no objection in the result, or the cited text is present. |
| `failed` | Ran and did not pass. |
| `blocked` | Not run, because commands are not trusted, or a citation of a file outside the project. |
| `stale` | Ran, but on files that are not the current ones. |
| `unavailable` | The program or cited file is missing, or the program is not executable. |
| `inconclusive` | Timeout, death by a signal, a malformed result, or a checker that reached no conclusion. |
| `skipped-offline` | Not run because of `--offline`, which also skips citations. |

**`shell("program", "arg")`** runs the literal arguments without a shell, in the directory of the declaring file, with empty input. A program name with a slash is relative to that directory. Any other name is looked up in the absolute entries of `PATH`. After the timeout (60 s by default) the whole process group is killed.

**`citation("file", 42, "x", "y")`** needs every text on that line of a UTF-8 file, with the same case and spaces. The path is relative to the declaring file, and the file it leads to, through `..` and symbolic links, must lie in the directory of the entry file or below. Otherwise the check is `blocked` before anything is read; trust does not change that. A citation shows that text is present and nothing else, so it needs no trust and gives a claim no coverage under `--require-evidence`.

**`:: assumption "reason"`** supplies nothing. It neither meets a requirement nor covers a claim.

## Required evidence

A pattern matches argument by argument: `*` takes one, a final `...` takes any number, `or` separates alternatives. A match says nothing about the quality of a check. The declarations that owe the evidence are:

- for an abstract attribute or entity, everything that implements it in the selected design;
- for an action, the declaration that objects of each concrete heir run, which includes overrides;
- for a concrete entity, the entity and its concrete heirs;
- for anything else, the annotated declaration itself.

Requirements from several ancestors all apply. An unmet one prevents acceptance in every mode. An abstract declaration without an implementation is listed as a gap.

## Coverage

`--require-evidence` wants every claim, action clause, inventory and seal in scope covered:

- by a passing `shell` check attached to it. Evidence on an action, entity or attribute header does not cover the clauses inside. Evidence on a singular `given` covers its uniqueness goal;
- or, for a `requires`, through a proof, if everything that proof used is covered. The caller passes the proofs in a `SupportMap`. A proof that rests on nothing beyond the declarations covers its goal; a goal without a proof has no entry. Claims that only support each other stay uncovered. `evaluate_searching` also looks for proofs that do without the premises that lack evidence.

Inventories and seals say that a list is complete, so they need `exhaustive` coverage, reported by the checker. `Premise` in `src/coverage.rs` has a row for each kind of premise. Without the flag, gaps are listed and do not matter.

`EvidenceOptions::scope` selects claims or declarations. The selection includes what they rest on: supports, the definitions they read, and the headers of the declarations around them.

## Runner protocol (provisional)

Decision Q10 marks the protocol as proposed. It is defined in `src/protocol.rs` alone and may change.

**Trust** is granted for one run, with `--trust-evidence` on the command line. No environment variable and no project file can grant it. The caller sets `EvidenceOptions::trusted`.

**`PUDDING_CONTEXT`** names a JSON file:

| Member | Contents |
| --- | --- |
| `version` | `2` |
| `claim_id` | For display. The ordinal in it moves. |
| `normalized_claim` | Canonical text of the claim, or the interface for a header. |
| `resolved` | Definitions, expansions and members the claim depends on, one per line. |
| `subject`, `subject_kind` | Owning declaration, and what kind of clause or declaration this is. |
| `entry`, `root` | Entry file and selected model. `root` is empty for a whole file. |
| `roles` | `[{scope, role, implementation, origin}]` |
| `annotation` | `{kind, exhaustive, argv}` |
| `review` | `{depth, mode}`: a number or `"all"`, and `scoped`, `graph` or `source`. pudding only passes them on. |
| `inventory_rows` | `[{actor, verb, target, actions, resolved}]` for a direct inventory, names for a seal, otherwise `null`. |
| `working_dir` | Absolute path. |

**`PUDDING_RESULT`** names a file the checker may write:

```json
{"version": 2, "status": "pass", "coverage": "exhaustive",
 "inputs": [{"path": "src/queue.py", "sha256": "…"}],
 "input_sets": [{"directory": "src", "pattern": "*.py", "recursive": true, "members": ["src/queue.py"]}],
 "inputs_complete": true, "mapping": {}, "notes": "…"}
```

Only `version` and `status` (`pass`, `fail`, `inconclusive`) are required. Paths are relative to the working directory. Report every file the result depends on: pudding cannot know of others. `input_sets` has the sets of files the checker discovered by looking (`pattern` is `*` and `recursive` false if absent). `inputs_complete` declares that nothing else matters; only then can the receipt replace a run.

| Exit status | Result file | Status |
| --- | --- | --- |
| 0 | none or `pass` | `passed` |
| 0 | `fail` | `failed` |
| 0 | malformed | `inconclusive` |
| any | `inconclusive` | `inconclusive` |
| not 0 | anything else | `failed` |

Coverage is `sampled` unless the checker reports `exhaustive`. If the annotation asks for `exhaustive` and a passing checker reports anything else or nothing, or writes no result, the check is `inconclusive`. A failure stays a failure.

## Receipts

A run leaves a receipt in `.pudding-receipts/` next to the entry file. `<slot>.json` is the baseline, the strongest passing run. `<slot>.latest.json` is a later run that failed or was weaker, and disappears when a new baseline is stored.

A slot is derived from the entry file, the root, the claim and the arguments. An anonymous clause counts as the same claim if its owner, kind and normalized text are the same. Its ordinal plays no part, so a receipt follows a clause that moves and never supports one inserted in its place. Named declarations are matched by name.

| Members | |
| --- | --- |
| `version`, `digest` | Format version; SHA-256 of the compact JSON without `digest`. |
| `entry`, `root`, `roles` | The selected design. |
| `claim_id`, `subject`, `kind`, `anonymous`, `normalized_claim`, `resolved` | The claim. |
| `check`, `requested_coverage`, `arguments` | The annotation. |
| `declaring_file`, `declaring_sha256`, `working_dir` | Where it is declared. |
| `runner`, `program_sha256`, `depth`, `review` | What ran it, and the settings. |
| `result`, `reported_coverage`, `mapping`, `notes`, `failure` | What it found. |
| `inputs` | `[{path, sha256, origin}]`: reported by the checker, named by an argument, or cited. |
| `input_sets`, `inputs_complete`, `build` | As the checker reported them; the digest of the pudding program that ran it. |
| `timestamp`, `time` | Seconds since 1970, and the same as text. |

A receipt is stale once the claim, what it resolves to, the annotation, the roles, the declaring file, the program, an input, the runner or a review setting changes. Stale receipts are never relied on; the check that runs anyway renews them.

A run is weaker than the baseline if its coverage, depth or review mode is lower. It does not replace the baseline, and the report says so. The check itself still counts as passed. A baseline for another text of a named claim does not limit new runs.

A current receipt does not replace a run, because every supplied check runs. `EvidenceOptions::reuse_receipts` (`--reuse-receipts`) changes that for receipts whose checker declared its inputs complete. It still needs trust and is off by default. The specification has the conditions, under "Reusing a receipt".

Receipts of another format are never read as results. The check runs again and replaces them.

A receipt is a regular file of at most 16 MiB. Neither it nor `.pudding-receipts/` may be a symbolic link: nothing is read or stored through one.

A receipt is a record and not a signature: whoever can edit the project can forge one. The digest finds damage only. So a receipt stands in for a run only if the same user made that run.

`EvidenceOptions::records` names a directory outside the project. A passing run whose checker declared its inputs complete is on record there, as a digest of the whole receipt, of the working directory and of the path of the checker. `pudding` uses `$XDG_STATE_HOME/pudding/runs`, or else `~/.local/state/pudding/runs`. A later run that does not pass removes the record. Without a matching record the check runs again. Records do not count if their directory lies in the project, is a link, belongs to another user or lets others write to it, and there are none on systems other than Unix.
