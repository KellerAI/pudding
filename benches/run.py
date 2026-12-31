#!/usr/bin/env python3
"""Measure `pudding check` on models of growing size, one run at a time.

    benches/run.py --out x.jsonl --sizes 5,10,20 FAMILY...
    benches/run.py --out ... --files a.pudding b.pudding

For each model: plain runs with each number of --jobs (wall clock, CPU, peak memory of pudding and of all
solvers together, sampled), then one run that records a profile, of which a summary is kept. A family
stops at the first size that does not finish within --cap seconds or --memory megabytes. One line of
JSON is appended per run.
"""

import argparse
import collections
import hashlib
import json
import os
import signal
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CLOCK = os.sysconf("SC_CLK_TCK")


def processes():
    """Parent and resident kilobytes of every process."""
    out = {}
    for pid in filter(str.isdigit, os.listdir("/proc")):
        try:
            with open(f"/proc/{pid}/stat") as f:
                rest = f.read().rsplit(")", 1)[1].split()
            out[int(pid)] = (int(rest[1]), int(rest[21]) * os.sysconf("SC_PAGE_SIZE") // 1024)
        except (OSError, IndexError):
            pass
    return out


def family_memory(pid):
    """Resident kilobytes of a process and of everything below it."""
    all_, below = processes(), collections.defaultdict(list)
    for p, (parent, _) in all_.items():
        below[parent].append(p)
    own, open_, total = all_.get(pid, (0, 0))[1], list(below[pid]), 0
    while open_:
        p = open_.pop()
        total += all_[p][1]
        open_ += below[p]
    return own, total


def busy():
    """Processor seconds used on the whole machine since it started."""
    with open("/proc/stat") as f:
        n = [int(x) for x in f.readline().split()[1:]]
    return (sum(n) - n[3] - n[4]) / CLOCK


def quiet(patience=60):
    """Wait until the rest of the machine uses less than two of its processors. Returns what it uses."""
    end = time.monotonic() + patience
    while True:
        before = busy()
        time.sleep(0.5)
        used = (busy() - before) / 0.5
        if used < 2 or time.monotonic() > end:
            return used


def run(command, cap, limit_mb, env=None):
    """Run to the end or to a limit. Returns what was measured and standard output."""
    others, machine = quiet(), busy()
    with tempfile.TemporaryFile() as out:
        begin = time.monotonic()
        child = subprocess.Popen(
            command, stdout=out, stderr=subprocess.DEVNULL, env={**os.environ, **(env or {})}, start_new_session=True
        )
        peak, ended, pause = [0, 0, 0], None, 0.002
        while True:
            pid, status, usage = os.wait4(child.pid, os.WNOHANG)
            if pid:
                break
            own, solvers = family_memory(child.pid)
            peak = [max(peak[0], own), max(peak[1], solvers), max(peak[2], own + solvers)]
            over = "time" if time.monotonic() - begin > cap else f"exceeded {limit_mb / 1024:g} GB" if peak[2] > limit_mb * 1024 else None
            if over and not ended:
                ended = over
                os.killpg(child.pid, signal.SIGKILL)
            time.sleep(pause)
            pause = min(pause * 1.5, 0.02)
        wall = time.monotonic() - begin
        child.returncode = status
        machine = busy() - machine
        out.seek(0)
        text = out.read()
    return {
        "wall_s": round(wall, 3),
        # Of pudding and the solvers that it has waited for.
        "cpu_s": round(usage.ru_utime + usage.ru_stime, 3),
        "pd_kb": peak[0],
        "solvers_kb": peak[1],
        "together_kb": peak[2],
        "exit": os.waitstatus_to_exitcode(status),
        "ended_by": ended,
        # Processors that others used right before, and seconds that they used meanwhile. Unknown when
        # solvers were killed, whose time is not in cpu_s.
        "others_before": round(others, 2),
        "others_cpu_s": None if ended else round(max(0, machine - usage.ru_utime - usage.ru_stime), 1),
    }, text


def verdicts(text):
    """What the report says, without anything that may vary."""
    try:
        report = json.loads(text)
    except ValueError:
        return None
    count = collections.Counter(c.get("verdict") or "none" for c in report.get("claims", []))
    return {"claims": dict(sorted(count.items())), "digest": hashlib.sha256(text).hexdigest()[:12]}


# Where a phase belongs, by the first of these that its path contains.
GROUPS = [
    ("support search", "/support/"),
    ("support search", "goals about pairs/withdrawal"),
    ("first proof", "/induction/"),
    ("refutation", "refutation or limit"),
    ("claims about histories", "claims about histories"),
    ("successful visit", "successful visit"),
    ("refinement", "/refinement"),
    ("feasibility", "/feasibility"),
    ("action goals", "/action goal"),
    ("reconsider", "/reconsider"),
    ("dependency checks", "/dependency check"),
    ("consistency", "/consistency"),
    ("base", "/base"),
    ("vacuity", "/vacuity"),
    ("engine", "/whole-model engine"),
    ("report", "pd/report"),
    ("load", "pd/load"),
]


def summary(profile):
    """The parts of a profile that are worth keeping."""
    p, wall = profile, profile["wall_ms"]
    groups, cross = collections.Counter(), collections.defaultdict(lambda: [0, 0.0])
    for path, x in p["phases"].items():
        name = next((g for g, part in GROUPS if part in path + "/"), "other")
        groups[name] += x["own_ms"]
        leaf = path.rsplit("/", 1)[-1]
        cross[leaf][0] += x["count"]
        cross[leaf][1] += x["own_ms"]
    col = {name: i for i, name in enumerate(p["query_columns"])}
    q = p["queries"]
    at = lambda name: [r[col[name]] for r in q]
    results = collections.Counter(at("result"))
    by_group = collections.defaultdict(lambda: [0, 0.0, 0])
    for r in q:
        name = next((g for g, part in GROUPS if part in r[0] + "/"), "other")
        e = by_group[name]
        e[0], e[1], e[2] = e[0] + 1, e[1] + r[col["solve_ms"]] + r[col["load_ms"]], e[2] + r[col["sent"]]
    histories = [
        {k: int(v) for k, v in (w.split("=") for w in label.split()[1:])}
        for _, label, _ in p["items"]
        if label.startswith("history ")
    ]
    history = max(histories, key=lambda h: h["terms"], default=None)
    items = sorted((i for i in p["items"] if not i[1].startswith("history ")), key=lambda i: -i[2])
    return {
        "finished": p["finished"],
        "wall_ms": wall,
        "memory_kb": p["memory_kb"],
        "groups_ms": {k: round(v, 1) for k, v in groups.most_common()},
        "own_ms": {k: [n, round(t, 1)] for k, (n, t) in sorted(cross.items(), key=lambda x: -x[1][1]) if t > wall / 200},
        "phases": {
            k: [v["count"], round(v["ms"], 1), round(v["own_ms"], 1), v["pd_kb"], v["solvers_kb"]]
            for k, v in p["phases"].items()
            if v["ms"] > wall / 100
        },
        "counters": p["counters"],
        "made": p["made"],
        "queries": {
            "count": len(q),
            "results": dict(results),
            "solve_ms": round(sum(at("solve_ms")), 1),
            "load_ms": round(sum(at("load_ms")), 1),
            "sent_bytes": sum(at("sent")),
            "largest_scope_bytes": max(at("scope"), default=0),
            "slowest_ms": sorted(at("solve_ms"), reverse=True)[:5],
            "distinct": {k: len(set(at(k))) for k in ("exact", "renamed", "shape")},
            "by_group": {k: [n, round(t, 1), b] for k, (n, t, b) in by_group.items()},
        },
        "solver_processes": p["solver_processes"],
        "largest_history": history,
        "slowest_items": [[path.split("/")[2] if path.count("/") > 1 else path, label[:80], ms] for path, label, ms in items[:5]],
    }


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("names", nargs="+")
    a.add_argument("--files", action="store_true", help="the names are models, not families")
    a.add_argument("--sizes", default="5,10,20,30,50,100,200")
    a.add_argument("--jobs", default="1,4")
    a.add_argument("--cap", type=float, default=300)
    a.add_argument("--memory", type=float, default=3072, help="megabytes of pudding and its solvers together, after which they are killed")
    a.add_argument("--repeat", type=int, default=1)
    a.add_argument("--profile-jobs", type=int, default=1, help="0 for no profile")
    a.add_argument("--without", default="", help="PD_PROFILE_WITHOUT, for all runs; each then records a profile")
    a.add_argument("--pd", default=os.path.join(ROOT, "target/release/pudding"))
    a.add_argument("--note", default="")
    a.add_argument("--flags", default="", help="more flags for pudding check, separated by spaces")
    a.add_argument("--keep", help="directory for complete profiles and models")
    a.add_argument("--slowest", type=int, default=0, help="queries to keep there per profile")
    a.add_argument("--out", required=True)
    o = a.parse_args()
    commit = subprocess.run(["git", "-C", ROOT, "rev-parse", "--short", "HEAD"], capture_output=True, text=True).stdout.strip()
    jobs = [int(j) for j in o.jobs.split(",") if j]
    keep = o.keep or tempfile.mkdtemp()
    os.makedirs(keep, exist_ok=True)

    def record(row):
        with open(o.out, "a") as f:
            f.write(json.dumps({"commit": commit, **row}) + "\n")
        shown = {k: row[k] for k in ("model", "size", "jobs", "mode", "wall_s", "together_kb", "ended_by", "others_cpu_s")}
        print(" ".join(f"{k}={v}" for k, v in shown.items()), flush=True)

    for name in o.names:
        going = set(jobs)
        profiled = o.profile_jobs > 0
        for size in [0] if o.files else [int(s) for s in o.sizes.split(",")]:
            if not going and not profiled:
                break
            if o.files:
                model, stem = name, os.path.basename(os.path.dirname(name) or name) + "-" + os.path.basename(name)
            else:
                stem = f"{name}-{size}"
                model = os.path.join(keep, stem + ".pudding")
                with open(model, "w") as f:
                    subprocess.run([sys.executable, os.path.join(HERE, "gen.py"), name, str(size)], stdout=f, check=True)
            base = {"model": name, "size": size, "note": o.note, "without": o.without, "flags": o.flags, "cap_s": o.cap}
            command = [o.pd, "check", model, "--format", "json", *o.flags.split()]
            for j in sorted(going):
                for _ in range(o.repeat):
                    env = {}
                    if o.without:
                        env = {"PD_PROFILE": os.path.join(keep, "plain.json"), "PD_PROFILE_WITHOUT": o.without}
                    m, text = run([*command, "--jobs", str(j)], o.cap, o.memory, env)
                    record({**base, "jobs": j, "mode": "plain", **m, "result": verdicts(text)})
                    if m["ended_by"]:
                        going.discard(j)
                        break
            if profiled:
                path = os.path.join(keep, stem + ".json")
                env = {"PD_PROFILE": path, "PD_PROFILE_LIMIT": str(o.cap * 1.5), "PD_PROFILE_SLOWEST": str(o.slowest)}
                if o.without:
                    env["PD_PROFILE_WITHOUT"] = o.without
                m, text = run([*command, "--jobs", str(o.profile_jobs)], o.cap * 1.5 + 20, o.memory, env)
                row = {**base, "jobs": o.profile_jobs, "mode": "profile", **m, "result": verdicts(text)}
                if not m["ended_by"]:
                    with open(path) as f:
                        row["profile"] = summary(json.load(f))
                    profiled = row["profile"]["finished"]
                else:
                    profiled = False
                record(row)


if __name__ == "__main__":
    main()
