#!/usr/bin/env python3
"""Emit the 288 two-boundary permission cases as .pudding files with expectations.

    python3 tests/oracles/permissions/generate.py           rewrite cases/
    python3 tests/oracles/permissions/generate.py --check   compare cases/ with a fresh run

Source: the `grants` function of the earlier permission experiments. An external caller
crosses two nested gates, Outer and Inner. Each gate is unmarked, guarded or private.
Each has a grant from any subset of {its own declaration, elsewhere}. A block may apply.
3 * 3 * 4 * 4 * 2 = 288 combinations: 64 allowed, 136 blocked, 88 malformed.

The verdict is computed here from the access rules in the specification ("Access and
authority"), not read from the research script. Both actions owe a success for every input
(`accepts if true`, D82): the case asks whether the call can be made, not whether somebody
may refuse it. Output is deterministic.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ACCESS = ("open", "guarded", "private")
SOURCES = ((), ("owner",), ("elsewhere",), ("owner", "elsewhere"))
EXPECTED = {"allowed": 64, "blocked": 136, "malformed": 88}


def verdict(gates, denied):
    if any(access == "private" and "elsewhere" in grants for access, grants in gates):
        return "malformed"
    admitted = all(access == "open" or grants for access, grants in gates)
    return "allowed" if admitted and not denied else "blocked"


def source(gates, denied):
    (outer, outer_grants), (inner, inner_grants) = gates
    prefix = lambda access: "" if access == "open" else access + " "
    lines = [f"{prefix(outer)}model Outer:"]
    if "owner" in outer_grants:
        lines.append("    permits Client invokes self")
    lines.append(f"    {prefix(inner)}model Inner:")
    if "owner" in inner_grants:
        lines.append("        permits Client invokes self")
    lines += ["        action run():", "            accepts if true", "            changes nothing", "", "model Client:"]
    if "elsewhere" in outer_grants:
        lines.append("    permits self invokes Outer")
    if "elsewhere" in inner_grants:
        lines.append("    permits self invokes Outer.Inner")
    if denied:
        lines.append("    blocks self invokes Outer.Inner")
    lines += ["    action go():", "        accepts if true", "        invokes Outer.Inner.run()"]
    return "\n".join(lines) + "\n"


def expectation(result, gates, denied):
    say = lambda gate: f"{gate[0]} with grants from {' and '.join(gate[1]) or 'nobody'}"
    note = (f"pudding_next.grants: outer gate {say(gates[0])}; inner gate {say(gates[1])}; "
            f"{'a matching block' if denied else 'no block'}. {result.capitalize()}.")
    if result == "malformed":
        return f'exit = 2\nerror_contains = "private"\nnote = "{note}"\n'
    if result == "allowed":
        return f'exit = 0\ngoals = 0\nnote = "{note}"\n'
    return (f'exit = 1\ngoals = 0\nnote = "{note}"\n\n'
            '[[claim]]\nid = "Client.go"\nverdict = "Conflicted"\n')


def cases():
    counts, files = Counter(), {}
    label = lambda gate: gate[0] + "-" + ("both" if len(gate[1]) == 2 else (gate[1] or ("none",))[0])
    for a, g, b, h, denied in product(ACCESS, SOURCES, ACCESS, SOURCES, (False, True)):
        gates = ((a, g), (b, h))
        result = verdict(gates, denied)
        counts[result] += 1
        stem = f"{label(gates[0])}__{label(gates[1])}" + ("__blocked" if denied else "")
        files[stem + ".pudding"] = source(gates, denied)
        files[stem + ".toml"] = expectation(result, gates, denied)
    if counts != EXPECTED or len(files) != 2 * 288:
        raise SystemExit(f"unexpected counts: {dict(counts)}, {len(files)} files")
    return files, counts


def main():
    files, counts = cases()
    out = HERE / "cases"
    on_disk = {p.name: p.read_text() for p in out.iterdir()} if out.is_dir() else {}
    if "--check" in sys.argv[1:]:
        if on_disk != files:
            raise SystemExit("cases/ is out of date; rerun generate.py")
    else:
        out.mkdir(exist_ok=True)
        for name in on_disk.keys() - files.keys():
            (out / name).unlink()
        for name, text in files.items():
            (out / name).write_text(text)
    print(", ".join(f"{counts[k]} {k}" for k in EXPECTED))


if __name__ == "__main__":
    main()
