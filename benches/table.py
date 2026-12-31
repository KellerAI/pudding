#!/usr/bin/env python3
"""Markdown tables from what run.py recorded: table.py FILE.jsonl [FAMILY...]"""

import collections
import json
import math
import statistics
import sys


def fit(points):
    """Exponent of time over declarations, from the largest sizes that finished."""
    points = [(n, t) for n, t in points if n and t and t >= 0.2][-3:]
    if len(points) < 2:
        return None
    xs, ys = [math.log(n) for n, _ in points], [math.log(t) for _, t in points]
    mx, my = statistics.mean(xs), statistics.mean(ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


def declarations(row):
    c = row["profile"]["counters"]
    return sum(c[k]["sum"] for k in ("types", "relations", "actions", "claims") if k in c)


def gave_up(row):
    """A run that ended by itself without deciding any claim."""
    claims = (row["result"] or {}).get("claims", {})
    return bool(claims.get("Unsupported")) and not set(claims) & {"Satisfied", "Violated", "Conflicted"}


def shown(runs):
    if not runs:
        return ""
    if runs[0]["ended_by"]:
        r = runs[0]
        return f"> {r['wall_s']:.0f} s" if r["ended_by"] == "time" else f"{r['ended_by']} after {r['wall_s']:.0f} s"
    if gave_up(runs[0]):
        return f"nothing decided after {runs[0]['wall_s']:.0f} s"
    walls = [r["wall_s"] for r in runs]
    return f"{statistics.median(walls):.1f}" + (f" ({min(walls):.1f}-{max(walls):.1f})" if len(walls) > 1 else "")


def main():
    rows = [json.loads(line) for line in open(sys.argv[1])]
    models = list(dict.fromkeys(r["model"] for r in rows if not sys.argv[2:] or r["model"] in sys.argv[2:]))
    for model in models:
        mine = [r for r in rows if r["model"] == model]
        jobs = sorted({r["jobs"] for r in mine if r["mode"] == "plain"})
        by = collections.defaultdict(list)
        for r in mine:
            by[r["size"], r["mode"], r["jobs"]].append(r)
        print(f"\n**{model}**\n")
        print("| Size | Decl. | " + " | ".join(f"{j} job{'s' * (j > 1)}, s" for j in jobs)
              + " | Memory, MB | Largest groups of the profile |")
        print("| ---: | ---: |" + " ---: |" * (len(jobs) + 1) + " --- |")
        for size in sorted({r["size"] for r in mine}):
            p = next((r for r in mine if r["size"] == size and "profile" in r), None)
            groups = ""
            if p:
                g = p["profile"]["groups_ms"]
                total = sum(g.values())
                groups = ", ".join(f"{k} {100 * v / total:.0f}%" for k, v in list(g.items())[:4])
                groups += "" if p["profile"]["finished"] else " (unfinished)"
            memory = "/".join(str(max((r["together_kb"] for r in by[size, "plain", j]), default=0) // 1024) for j in jobs)
            print(f"| {size} | {declarations(p) if p else ''} | "
                  + " | ".join(shown(by[size, "plain", j]) for j in jobs) + f" | {memory} | {groups} |")
        for j in jobs:
            count = {r["size"]: declarations(r) for r in mine if "profile" in r}
            done = [(count.get(s), statistics.median(r["wall_s"] for r in by[s, "plain", j])) for s in
                    sorted({r["size"] for r in mine}) if by[s, "plain", j] and not by[s, "plain", j][0]["ended_by"]
                    and not gave_up(by[s, "plain", j][0])]
            e = fit(done)
            if e:
                print(f"\nExponent at {j} job{'s' * (j > 1)}, over declarations, last three: {e:.1f}")


if __name__ == "__main__":
    main()
