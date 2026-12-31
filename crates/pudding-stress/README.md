# pudding-stress

Looks for wrong answers of `pudding` by comparing it with `pudding-ref`, with itself on changed models, and on hostile input. Results of the last campaign are in `docs/stress/report.md`, reproducers in `tests/stress-findings/`.

It runs both programs as separate processes and rewrites sources with a small line-based tree of its own (`src/tree.rs`), so it shares no parser, printer or encoder with what it tests. Everything it draws comes from `--seed`.

## Modes

```sh
cargo build                                     # pudding, pudding-ref and this tool
S=target/debug/pudding-stress

$S gen    --seed 42 --count 1                   # print a generated model
$S diff   --seed 1 --count 3000 --save tests/stress-findings --out diff.json
$S meta   --on generated --seed 1 --count 300   # or --on examples, --on tests
$S mutate --table docs/stress/mutations.md
$S fuzz   --seed 1 --count 20000
$S robust --timeout 120
```

| Mode | What it does |
| --- | --- |
| `diff` | Generates models and compares every goal and action of `pudding check` with the interpreter. |
| `meta` | Changes a model in a way with a known effect: renaming, reordering, `pudding fmt`, an unrelated entity, action or attribute, a split into two files, other solver seeds, larger bounds, an unlisted writer, `--without` each support. `--only NAME` runs one of them. |
| `mutate` | Changes one clause of each example, runs both tools and writes the table. |
| `fuzz` | Damages corpus files. `pudding` must exit 0 to 3 within the timeout, without a panic. |
| `robust` | Extreme sizes, import chains and cycles, runs at the same time, broken `z3` programs, bad observation files. |

Flags for all modes: `--jobs`, `--timeout SECONDS` per process, `--focus FEATURE,...` to switch features of the generator on in every model (listed in `FEATURES`, `src/gen.rs`), `--bin DIR` with other builds of the two programs (use a copy during long campaigns, so that a rebuild does not replace them), `--work DIR` for temporary files, `--out FILE.json`. For comparisons: `--scope`, `--steps` and `--work-limit` bound the interpreter, `--pd-scope` and `--pd-steps` are passed to `pudding`. `--save DIR` minimizes and saves up to `--each` findings per kind, with at most `--budget` checks each.

## What counts as a finding

| Severity | Kinds |
| --- | --- |
| critical | `satisfied-refuted`, `satisfied-on-empty`: proved, but false. `violated-holds`: refuted, but the interpreter exhausts the size of the history without a failure, also with three children and depth 3. `*-flip`: two decided verdicts contradict each other. `unlisted-writer-silent`, `open-inventory-cited`, `without-still-cited`. |
| high | `conflicted-feasible`, `feasible-stuck`, `no-success-succeeds`, `inconsistent-start`, `consistent-no-start`, `satisfied-unwitnessed`, `seed-unstable`, `without-proves-more`. |
| medium | Crashes, timeouts, `L-internal`, `L-replay`, an `Unsupported` without a reason, `*-unstable` (a decided verdict got lost), `*-rejected`. |
| low | The interpreter was undecided, refused the scope or ran out of memory. |

A finding is a disagreement. Which side is wrong needs a look at the semantics. The interpreter ignores fixed participants that a temporal claim does not mention, so `satisfied-refuted` with an empty start may be its mistake (`tests/stress-findings/oracle-ignores-unmentioned-self`).

Each saved finding is a directory with `model.pudding`, `finding.json` and the output of both programs. It must hold no `.toml` file, because the golden harness treats every such file under `tests/` as an expectation.

`cargo test -p pudding-stress` runs each kind of campaign with a few models.
