# Contributing

Pudding starts with issues only. Pull requests are limited to the team until it [opens them](#when-pull-requests-open).

The most useful issue is a wrong verdict: a design that `pudding` judges differently from what [`docs/semantics.md`](docs/semantics.md) says. Other bugs and questions are welcome too. Report a security problem as [`SECURITY.md`](SECURITY.md) says, not in an issue.

Maintainers: `@trehansiddharth` (language owner), `@jonathan-kellerai` (second reviewer and release owner), `@mkethineni-kellerai` (backup).

## Report a wrong verdict

Use the form ["Wrong verdict"](https://github.com/KellerAI/pudding/issues/new?template=wrong-verdict.yml). It asks for

- the model, as small as you can make it
- the report of `pudding check --json`
- the output of `pudding --version`, which also names the Z3 that was used
- the verdict that you expected
- the reason, if possible with the passage of `docs/semantics.md`

`Unsupported` and `inconclusive` say that `pudding` could not decide. They are not wrong verdicts; [`docs/limitations.md`](docs/limitations.md) lists when they happen. The reference interpreter gives a second opinion on a small model ([how to run it](#tests)).

An issue is public. Leave out what must not be, such as names from a real system.

### Offer your model as a test

A report is welcome without this. A maintainer then writes a new test from the behaviour that you describe, and your model is not copied.

If you want your model in the test suite, exactly as you reported it, first read the [Developer Certificate of Origin 1.1](https://developercertificate.org/). Then put this text into the last field of the form, with your name and an address. Under clause (d) of the certificate both stay public.

```text
I offer the model in this report, unchanged, to Pudding under the Apache License 2.0.
For this model I certify all that the Developer Certificate of Origin 1.1 states
(https://developercertificate.org/), including clause (d) on the public record.

Signed-off-by: YOUR NAME <YOUR ADDRESS>
```

With this text you submit the model for inclusion, in the sense of sections 1 and 5 of the [license](LICENSE). The maintainers copy nothing else from issues until pull requests are open: no other model, no code and no patch, even if it says "you may use this".

For maintainers: add an offered model unchanged, keep this text in the commit message, and sign the commit under clause (c). If you change the model, your signature certifies the result.

## When pull requests open

The team opens them by an explicit decision, after it has seen each of these work:

1. `tools/check` is a required check. It has passed a good change and rejected a planted failure.
2. It has run on a pull request from a fork, with a read-only token and no secrets. A maintainer opens that one from a fork of their own.
3. The protection of the default branch has refused a merge without an approving review from a code owner other than the author, has rejected a stale approval, and has let one reviewed change land. The code owners are the three people above, and any one of them can approve a pull request written by someone else. GitHub does not let an author approve their own pull request.
4. The DCO check has refused an unsigned commit.

The team decides within 30 days after the repository becomes public: it opens pull requests, or says here which of the four is missing. The date alone opens nothing.

## Rules for pull requests

These apply once pull requests are open.

- Every commit from outside the team is signed off under the [Developer Certificate of Origin 1.1](https://developercertificate.org/) (`git commit -s`), starting with the first pull request from outside. Older commits are not signed off.
- A person signs. An agent or a bot never adds `Signed-off-by`. Name a tool that helped with `Co-Authored-By`.
- There is no contributor license agreement. Your contribution is under Apache-2.0, like everything else here.
- Run `tools/check`, and describe the change with the five points in [`AGENTS.md`](AGENTS.md).

## Build

You need a stable Rust toolchain and [Z3](https://github.com/Z3Prover/z3). It is tested with Rust 1.101.0 and Z3 4.13.3. The `sha2` crate needs at least Rust 1.88; older versions than 1.101 were not tried. The first build downloads a few small crates, pinned in `Cargo.lock`; after `cargo fetch` it works with `--offline`. Z3 is a separate program and not needed for the build.

Format with `cargo fmt`; the settings are in `rustfmt.toml`.

```sh
cargo build --release
export PATH="$PWD/target/release:$PATH"
pudding --version    # also shows which Z3 is used
```

Z3 4.13.3 is in Debian 13 (`apt install z3`). For macOS and other systems, take the archive for your platform from the [release page](https://github.com/Z3Prover/z3/releases/tag/z3-4.13.3) and put `bin/z3` on `PATH`, or name the program with `--z3` or the variable `PUDDING_Z3`. Homebrew installs the newest version. All tests pass with 5.5.0 too, but it is slower on hard designs; `pudding` remarks on any version other than 4.13.3.

`pudding` runs up to four solvers at a time, `--jobs N` changes that. `--dump-smt DIR` writes everything that Z3 is asked into files that `z3 FILE` can run again.

## Layout

| Path | Contents |
| --- | --- |
| `crates/pd` | The command line, reports, and the runner of the test corpus |
| `crates/pudding-syntax` | Lexer, parser, printer |
| `crates/pudding-sema` | Names, types, permissions; the resolved model |
| `crates/pudding-verify` | Proofs, counterexamples, feasibility, witnesses |
| `crates/pudding-smt` | Terms and the Z3 process |
| `crates/pudding-evidence` | Evidence checks and receipts |
| `crates/pudding-ref` | A second, solver-free implementation for small models, used to test the first |
| `crates/pudding-util` | JSON, SHA-256, a small TOML reader |
| `crates/pudding-stress` | Generates and changes models to look for wrong answers; see its [`README.md`](crates/pudding-stress/README.md) |
| `spec/` | The specification of the language as HTML and as Markdown |
| `examples/` | The 29 examples; `spec/` has their originals from an earlier edition of the specification, `spec-v01/` the 35 of the present one, `expect/` the expected results |
| `tests/` | The test corpus; see [`tests/README.md`](tests/README.md). `tests/adversarial/` has models written to provoke wrong verdicts |
| `tools/` | Scripts that extract examples, rewrite sources in an older spelling, and check the access rules independently |

## Tests

```sh
cargo test --workspace                                                    # takes minutes
PD_GOLDEN=full cargo test --release -p pd --test golden -- --nocapture    # every expected verdict
cargo test --release -p pudding-ref --test corpus -- --nocapture          # the reference interpreter
```

The first command already checks that no case gets a wrong verdict. `PD_GOLDEN=full` also requires that every case gets the exact expected one.

The stress tool compares `pudding` with the reference interpreter on generated models:

```sh
cargo build && target/debug/pudding-stress diff --seed 1 --count 300
```

The reference interpreter can be run on its own. It enumerates every history within small bounds:

```console
$ cargo run --release -q -p pudding-ref -- examples/queue.pudding --scope 2 --steps 2
Queue.consistent: holds
action Queue.push: feasible
action Queue.pop: feasible
2 starts, 9 worlds. {"scope":{"Queue":2},"steps":2,"children":2,"depth":2,"complete":true}
[exit 0]
```
