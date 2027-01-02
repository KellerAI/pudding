# Pudding

<p align="center"><img src="docs/logo.svg" width="140" alt="The Pudding logo: a smiling custard pudding"></p>

> **Research preview.** There are known cases where it gives a wrong answer. Do not rely on its results as your only assurance. See [limitations](docs/limitations.md).

Pudding is a language for describing how a system is supposed to behave, and a tool that checks whether a design lives up to that description. You write down the parts of the system, who is allowed to do what, what each operation promises, and the properties that must always hold. The tool then tries to prove each property for every behaviour the design allows. When a property fails, it shows you a concrete sequence of events that breaks it.

```python
entity File:
    attribute protected(self) := opaque "Secrets, credentials, production config"

# Writing a file is an effect. Only the editor tool may cause it.
private effect Write(f: File):
    permits Editor.write generates self

entity Editor:
    action write(f: File):
        rejects if f.protected()         # the tool refuses protected files
            # A test shows that the real editor, editor.py, refuses them too.
            :: evidence shell("python3", "-m", "unittest", "test_editor.TestEditor.test_refuses_protected")
        generates only Write(f)
            # Another shows that it writes nothing but the file it was given.
            :: evidence shell("python3", "-m", "unittest", "test_editor.TestEditor.test_writes_only_its_target")

entity Agent:
    action run(f: File, tool: Editor):
        generates only Write(f)          # whatever it does, it writes only through tools

# The goal: no protected file is ever written, whatever the agent tries.
requires noProtectedWrites :=
    never (for some File(f): f.protected() and generated Write(f))
```

```console
$ pudding check docs/examples/agent-files.pudding --trust-evidence
…
  Satisfied    noProtectedWrites [goal]  (docs/examples/agent-files.pudding:22:1)
      requires never (for some File(f): f.protected() and generated Write(f))
      histories: passed: it holds of every history
      supported by: Editor.write#generates-only[1], Editor.write#rejects[1]
…
  passed           Editor.write#rejects[1]  (docs/examples/agent-files.pudding:12:13)
…
  passed           Editor.write#generates-only[1]  (docs/examples/agent-files.pudding:15:13)
…
  covered          noProtectedWrites via Editor.write#generates-only[1], Editor.write#rejects[1]
…
ACCEPTED
```

The result says that one guard in the editor's `write` action is enough: with it in place, no protected file is ever written, whatever the agent does. An agent planning your code or setup can reach that conclusion the same way, and knows where the guard has to go before it writes anything.

The proof rests on two statements about the editor, and each has a `:: evidence` line under it. Those name the checks that tie the statement to the real code, here two unit tests of a small editor in [`docs/examples/`](docs/examples). A check is any command that reports success, so it could as well be a pytest run or a Lean proof. Pudding accepts the design only if the checks pass.

Pudding was built with coding agents in mind. An agent can write a design, run the check, read what failed and why, and try again, all from the command line and with structured output. People can use it the same way.

The full language is described in the [specification](spec/pudding-specification.md).

## Try it

You need a stable Rust toolchain and [Z3](https://github.com/Z3Prover/z3) 4.13.3 on your `PATH` (`apt install z3` on Debian 13, or the archive from the [release page](https://github.com/Z3Prover/z3/releases/tag/z3-4.13.3)).

```console
$ cargo build --release
$ export PATH="$PWD/target/release:$PATH"
$ pudding check docs/examples/agent-files.pudding --trust-evidence
```

That prints the full report for the example above and ends with `ACCEPTED`. `--trust-evidence` lets Pudding run the commands that the file names, here two Python unit tests, so read a design before you pass it. Without the flag the goal is still proved, the two checks are reported as blocked, and the run is not accepted.

To see a counterexample without editing the file, withdraw the refusal from the command line:

```console
$ pudding check docs/examples/agent-files.pudding --without 'Editor.write#rejects[1]'
…
  Violated     noProtectedWrites [goal]  (docs/examples/agent-files.pudding:22:1)
…
      counterexample
        after 1: Editor.write on editor1(file1)
          attempts Write(file1)
…
NOT ACCEPTED
  - noProtectedWrites is Violated
…
```

### Using it on your own project

That is one example from start to finish. On a project of your own the work goes in four steps:

1. **State the intent.** Write a small model of the world you want: the things in it and the properties that must hold. Nothing about implementation yet.
2. **Describe the design.** Add the architecture: components, permissions, operations and what each one promises.
3. **Check it.** Pudding tries to prove that the design satisfies the intent. Where it cannot, it shows a counterexample or says what is missing.
4. **Connect it to the code.** Attach tests or proofs to the statements the proofs rest on. Pudding reports which are covered and which are not.

Some places where this pays off:

- **Agent permissions.** Say what an agent may touch and through which tools, then ask whether any chain of calls gets around it.
- **Rules that span an architecture.** "Personal data never reaches this database" concerns every component that can write there. Pudding proves it for the design or shows the route that breaks it.
- **State machines and workflows.** Approvals, retries, rollouts. Write the transitions once, prove what must never happen, and give the model to whoever implements it. The statements a proof rests on tell you which tests the implementation needs.

## Commands

Each of these runs as written from the root of the repository. Add `--json` to any of them for structured output.

**`check`** proves every goal of a design, or shows a counterexample, and reports on the attached checks.

```sh
pudding check docs/examples/agent-files.pudding
```

**`explain`** shows why a goal holds and every statement its proof rests on.

```sh
pudding explain docs/examples/agent-files.pudding noProtectedWrites
```

**`why-not`** shows what stands in the way of a goal that does not hold. Here the editor's guard is withdrawn first, so there is something to explain.

```sh
pudding why-not docs/examples/agent-files.pudding noProtectedWrites --without 'Editor.write#rejects[1]'
```

**`ways --supports`** lists the sets of statements that prove a goal.

```sh
pudding ways docs/examples/agent-files.pudding noProtectedWrites --supports
```

**`ways --routes`** lists who can perform an act, directly or through calls. This one asks who can write a file.

```sh
pudding ways docs/examples/agent-files.pudding Write --routes
```

**`scope`** prints the design as the tool understands it: who owns what, and who may do what.

```sh
pudding scope docs/examples/agent-files.pudding
```

**`witness`** finds a world in which a statement is true, to show that it can be.

```sh
pudding witness snapshot examples/intent.pudding Job.oneOwner
```

**`evidence`** runs the checks that link a design to code. It does not verify the design and ends in `EVIDENCE PASSED` or `EVIDENCE NOT PASSED`. The helper programs of this example are not in the repository, so it reports them as blocked.

```sh
pudding evidence examples/evidence.pudding
```

**`fmt`** rewrites a file in canonical form. With `--check` it only says whether it would.

```sh
pudding fmt --check docs/examples/agent-files.pudding
```

[`docs/commands.md`](docs/commands.md) has the output of each and the remaining flags.

## Reading the result

| Verdict | Meaning |
| --- | --- |
| `Satisfied` | Proved, for any number of objects and steps. |
| `Violated` | There is a counterexample, and it is shown. |
| `Conflicted` | The design contradicts itself, or an action can get stuck. |
| `Unsupported` | The tool could not decide. This says nothing against the design. |

A run ends with `ACCEPTED` when every goal is `Satisfied`, nothing is `Conflicted`, and all supplied checks passed. A design that declares nothing is never accepted.

## What it does not do

- It does not read or analyse source code. The link to code is the checks you attach.
- A proof is about the model. What the model leaves out, the proof does not cover.
- It has known defects, including designs it accepts that it should not. [`docs/limitations.md`](docs/limitations.md#known-defects) lists them.
- The specification is a draft, and the tool does not implement all of it yet.

## Documents

| | |
| --- | --- |
| [`spec/`](spec/README.md) | The specification of the language |
| [`docs/guide.md`](docs/guide.md) | The language by example |
| [`docs/commands.md`](docs/commands.md) | Every command, with output and exit codes |
| [`docs/semantics.md`](docs/semantics.md) | What a model means, and how it is verified |
| [`docs/limitations.md`](docs/limitations.md) | What the tool cannot decide, and known defects |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | Building, tests and the layout of the repository |

## Licence

Everything in this repository, the specification in `spec/` included, is licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).
