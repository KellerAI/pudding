#!/usr/bin/env python3
"""Would simple helper goals make a proof go through?  helpers.py [--pairs] FILE.pudding...

For every opaque attribute and stored state a goal that it always holds and one that it never does is
added to its entity, with one that there are no objects of it, and with --pairs an implication between any two of the same entity. The verifier
gives up those that no step keeps, so wrong ones do no harm. Prints how the claims that were
`L-induction` end, without and with them.
"""

import json
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PD = os.environ.get("PD", os.path.join(ROOT, "target/release/pudding"))
PLACE = re.compile(r"^(\s*)(?:(?:private|guarded) )*(?:attribute|state) ~(\w+)\((self)?((?:, )?[^)]*)\)( := opaque.*|:)$")
OPEN = re.compile(r"^(\s*)(?:(?:private|guarded|abstract) )*(?:entity|model) ")


def with_helpers(source, pairs):
    out, places, n = [], [], 0

    def goals():
        nonlocal n
        lines = []
        atoms = []
        for pad, name, own, params in places:
            typed = [p.split(":") for p in params.strip(", ").split(",") if p.strip()]
            who = "self." if own else ""
            over = "".join(f"for all {t.strip()}(z{i}): " for i, (_, t) in enumerate(typed))
            atom = f"{who}~{name}({', '.join(f'z{i}' for i in range(len(typed)))})"
            atoms.append((pad, over, atom, not typed and own))
        formulas = [(pad, f"{over}{sign}{atom}") for pad, over, atom, _ in atoms for sign in ("", "!")]
        if pairs:
            plain = [(pad, atom) for pad, _, atom, simple in atoms if simple]
            formulas += [
                (pad, f"{s}{b} if {t}{a}") for i, (pad, a) in enumerate(plain) for j, (_, b) in enumerate(plain) if i < j
                for s in ("", "!") for t in ("", "!")
            ]
        for pad, f in formulas:
            n += 1
            lines.append(f"{pad}requires ~zz{n} := {f}")
        if any(own for _, _, own, _ in places):
            # There never is one.
            n += 1
            lines.append(f"{places[0][0]}requires zz{n} := self != self")
        return lines

    # Goals go to the end of the block that declares the places.
    indent = None
    for line in source.split("\n") + [""]:
        depth = len(line) - len(line.lstrip())
        if places and (line.strip() == "" or depth < indent):
            out += goals()
            places = []
        m = PLACE.match(line)
        if m:
            places.append((m.group(1), m.group(2), m.group(3), m.group(4)))
            indent = len(m.group(1))
        out.append(line)
    return "\n".join(out)


def check(source):
    with tempfile.NamedTemporaryFile("w", suffix=".pudding", delete=False) as f:
        f.write(source)
    p = subprocess.run([PD, "check", f.name, "--json"], capture_output=True, text=True)
    os.unlink(f.name)
    r = json.loads(p.stdout)
    if not r.get("claims"):
        return None, [d.get("message") for d in r.get("diagnostics", [])][:3]
    return {c["id"]: (c["verdict"], (c.get("limitation") or {}).get("code")) for c in r["claims"]}, None


def main():
    names = sys.argv[1:]
    pairs = "--pairs" in names
    for path in (n for n in names if not n.startswith("--")):
        source = open(path).read()
        before, _ = check(source)
        after, wrong = check(with_helpers(source, pairs))
        for id_, (_, code) in (before or {}).items():
            if code == "L-induction":
                row = {"file": path, "claim": id_, "after": after.get(id_) if after else wrong}
                if after:
                    row["helpers_kept"] = sum(1 for k, v in after.items() if ".zz" in k and v[0] == "Satisfied")
                print(json.dumps(row), flush=True)


if __name__ == "__main__":
    main()
