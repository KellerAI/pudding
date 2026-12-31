#!/usr/bin/env python3
"""binaries.py OUT.jsonl JOBS SECONDS PD,PD... MODEL.pudding...: the same models with several builds of `pudding`.

Runs one at a time. Each row has the wall time, the largest memory of `pudding` and its solvers together,
the verdicts, and a digest of the report, so equal digests are byte-identical reports. A run over
3.5 GB or over the time is stopped.
"""
import collections, hashlib, json, os, signal, subprocess, sys, tempfile, time

MEMORY = 3.5e9


def memory(root):
    """Resident memory of a process and all below it."""
    children, size = collections.defaultdict(list), {}
    for p in filter(str.isdigit, os.listdir("/proc")):
        try:
            fields = open(f"/proc/{p}/stat").read().rsplit(")", 1)[1].split()
        except OSError:
            continue
        children[int(fields[1])].append(int(p))
        size[int(p)] = int(fields[21]) * os.sysconf("SC_PAGE_SIZE")
    total, todo = 0, [root]
    while todo:
        p = todo.pop()
        total += size.get(p, 0)
        todo += children[p]
    return total


def run(pd, model, jobs, seconds):
    with tempfile.TemporaryFile("w+") as out:
        began, peak, end = time.time(), 0, "finished"
        # The report names the file, so the path must be the same for all.
        p = subprocess.Popen([pd, "check", model, "--json", "--jobs", jobs], stdout=out, start_new_session=True)
        while p.poll() is None:
            peak = max(peak, memory(p.pid))
            end = "time" if time.time() - began > seconds else "memory" if peak > MEMORY else end
            if end != "finished":
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
                break
            time.sleep(0.1)
        wall = time.time() - began
        out.seek(0)
        text = out.read()
    row = dict(model=os.path.basename(model), pd=os.path.basename(pd), jobs=int(jobs), wall_s=round(wall, 2))
    row |= dict(memory_mb=peak // 1000000, end=end, load=round(os.getloadavg()[0], 2))
    if end == "finished":
        goals = [c for c in json.loads(text)["claims"] if c["verdict"]]
        row["verdicts"] = collections.Counter(c["verdict"] for c in goals)
        row["report"] = hashlib.md5(text.encode()).hexdigest()[:8]
    return row


if __name__ == "__main__":
    if len(sys.argv) < 6:
        sys.exit(__doc__)
    out, jobs, seconds, binaries, *models = sys.argv[1:]
    for model in models:
        for pd in binaries.split(","):
            row = run(pd, model, jobs, float(seconds))
            with open(out, "a") as f:
                f.write(json.dumps(row) + "\n")
            print(row, flush=True)
