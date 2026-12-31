#!/usr/bin/env python3
"""How large bounded histories get: histories.py OUT.jsonl

One entity with n methods, one relation of a given arity, and required calls from each method to
r methods that call nothing. A goal that some history exists, which none does, makes the search go
through all lengths and unrollings. One line per setting and history, as the profile reports it.
"""

import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PD = os.environ.get("PD", os.path.join(ROOT, "target/release/pudding"))


def model(arity, methods, required):
    more = "".join(f", y{i}: A" for i in range(1, arity))
    row = ", ".join(["*"] * (arity - 1))
    out = f"entity A:\n    closes action *\n    attribute ~r(self{more}) := opaque \"R\"\n    attribute ~hit(self) := opaque \"N\"\n"
    out += "    ensures ~start := !self.~hit() if (first or new(self))\n    requires reached := reachable (for some A(x): x.~hit())\n"
    for i in range(required):
        out += f"    action leaf{i}():\n        changes only self.~r({row})\n"
    for i in range(methods):
        out += f"    action m{i}():\n        changes only self.~r({row})\n"
        out += "".join(f"        invokes self.leaf{j}()\n" for j in range(required))
    return out


def main():
    base = dict(arity=2, methods=2, required=1, scope=3)
    settings = [base]
    for key, values in dict(arity=[1, 3], methods=[1, 4, 8], required=[0, 2, 3], scope=[2, 4, 5]).items():
        settings += [{**base, key: v} for v in values]
    with open(sys.argv[1], "w") as out, tempfile.TemporaryDirectory() as d:
        for s in settings:
            path, prof = os.path.join(d, "m.pudding"), os.path.join(d, "p.json")
            with open(path, "w") as f:
                f.write(model(s["arity"], s["methods"], s["required"]))
            env = {**os.environ, "PD_PROFILE": prof, "PD_PROFILE_LIMIT": "120"}
            done = subprocess.run([PD, "check", path, "--jobs", "1", "--scope", str(s["scope"])], env=env, capture_output=True, text=True)
            p = json.load(open(prof))
            seen = set()
            for phase, label, _ in p["items"]:
                if label.startswith("history ") and "/problem/" not in phase and label not in seen:
                    seen.add(label)
                    row = {k: int(v) for k, v in (w.split("=") for w in label.split()[1:])}
                    out.write(json.dumps({**s, **row}) + "\n")
            print(s, "exit", done.returncode, "wall_ms", p["wall_ms"], p["memory_kb"], "histories", len(seen), flush=True)


if __name__ == "__main__":
    main()
