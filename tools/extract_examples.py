#!/usr/bin/env python3
"""Extract the examples of a specification.

    python3 tools/extract_examples.py path/to/spec.txt [--out DIRECTORY]

What is written depends on which examples the specification has.

* Exactly the 29 of examples/spec/: examples/<name>.pudding, the source in the v0.1
  spelling. `assumes X` becomes `ensures X` plus an indented `:: assumption "..."`,
  and the rest of the old spelling is replaced as migrate_syntax.py does.
* Any other set, such as the 35 of the revised specification: the sources byte for
  byte in examples/spec-v01/ (or --out), with a MANIFEST.tsv. The directory is
  generated: sources that the specification no longer has are removed from it.

examples/spec/ holds the frozen pre-migration fixtures and is never written.

It reads the plain-text source of the specification, which is not in this repository. The
published document, spec/pudding-specification.html, holds the same sources of the examples.
"""
import argparse
import hashlib
from pathlib import Path
import re
import sys

import migrate_syntax

ROOT = Path(__file__).resolve().parent.parent
FROZEN = ROOT / "examples" / "spec"
STAGED = ROOT / "examples" / "spec-v01"

SECTION = re.compile(rb"^## ([^|\n]+) \| [^|\n]+ \| ([^\n]+)$", re.M)
BLOCK = re.compile(rb"^@example ([a-z-]+) \| ([^\n]+)\n([\s\S]*?)^@end$", re.M)
CLAUSE = re.compile(r"^( *)assumes( +(~?[\w-]+) *:=.*| .*)$")

# When importing an older specification, supply the current assumption text.
REASONS = {
    ("queue", "~start"): "Every queue starts empty with room available.",
    ("queue", "~seed"): "At least one queue exists when observation starts.",
    ("startup", "~seed"): "At least one server exists when observation starts.",
    ("rollout", "~legacy"): "Each route starts on its ready old endpoint while the new one is unavailable.",
    ("rollout", "~present"): "At least one route exists when the rollout starts.",
}


# What the revised specification says about the outcome of an example as printed: a goal
# that holds or fails, a diagnostic, or who is admitted, refused or can succeed. These are
# quotations. Extraction fails if one is no longer in the text.
STATED = {
    "intent": ["A job with two owners is representable and violates the goal. A world with no jobs passes vacuously."],
    "queue": ["The base and both updates exclude a conflict."],
    "services": ["Reports can reach summary. Preview lacks access through Operations. "
                 "Broad grants exclude the private erase gate and report W3001."],
    "production": ["Preview is visible by name but contributes no grant."],
    "deployment": ["The existential holds for Web."],
    "startup": ["Availability remains a separate goal that fails if every server is offline at the start.",
                "A helper may return a cold server and its caller may start it before committing. "
                "That satisfies the helper but violates the outer arrival goal."],
    "writing": ["The last goal also catches attempts that bypass the writer flag."],
    "quarantine": ["Clearing a flag retains isolation. It can enter AwaitingRelease by changing its inputs."],
    "extension": ["PremiumAccount can invoke the inherited private audit action. Its override retains the suspension contract."],
    "outage": ["An outside cause can take a running server offline. No action in the design can invoke powerLoss "
               "directly, including another action of Server."],
    "permissions": ["Vault may introduce keys. Worker may invoke use."],
    "lost-key": ["Desk may issue a replacement for an existing lost key.",
                 "In the example `never invokes *` prevents delegation to another creator and the frame "
                 "prevents later changes before return."],
    "queue-policy": ["Client cannot invoke reset directly. Other callers remain possible.",
                     "| A · Policy | Forbidden | Possible for another caller | Possible for another caller |"],
    "queue-inventory": ["Only push and pop can directly change the flag.",
                        "| B · Inventory | Possible | Excluded | Possible |"],
    "queue-both": ["| C · Combined | Forbidden | Excluded | Excluded even for another caller |"],
    "bank-actions": ["Even through a Box parameter, opening a Safe violates the direct-call restriction."],
    "withdrawal": ["The override must refuse a frozen account. On other accounts either outcome remains possible."],
    "latch": ["Closing an already closed latch can succeed."],
    "retry": ["An old match forces reuse. With none, no existing job can acquire the requested stable edge, "
              "so a fresh result is required."],
    "display": ["Denial is a returned value. The viewer turns it into refusal."],
    "lookup": ["Quick propagates refusal. Lookup handles it with the archive."],
    "storage": ["Deliberately unsafe. A personal blob can be persisted via Sink even though Assistant cannot emit "
                "storage directly."],
    "opening": ["In this example an early Listen followed by a ready Listen can satisfy start’s contract and "
                "violate safeOpening."],
    "audit": ["Of sixteen possible relations, four give each old use one successor, two are bijections and only one "
              "preserves purpose."],
    "rollout": ["With guards, prepare cannot harm service, switch chooses a ready endpoint and retire disables only "
                "the unused endpoint."],
    "support": ["The proof of compliant uses inspected. Withdraw inspected and a live unsealed package becomes a "
                "counterexample."],
}


def indent_of(line):
    return len(line) - len(line.lstrip(" "))


def migrate(name, source):
    lines = source.split("\n")
    out = []
    i = 0
    while i < len(lines):
        match = CLAUSE.match(lines[i])
        if not match:
            out.append(lines[i])
            i += 1
            continue
        indent = len(match[1])
        out.append(match[1] + "ensures" + match[2])
        i += 1
        # Copy the clause's own continuation lines.
        while (i < len(lines) and lines[i].strip() and indent_of(lines[i]) > indent
               and not lines[i].lstrip().startswith("::")):
            out.append(lines[i])
            i += 1
        annotated = (i < len(lines) and indent_of(lines[i]) > indent
                     and lines[i].lstrip().startswith(":: assumption"))
        if not annotated:
            reason = REASONS[name, match[3]]  # a new `assumes` needs a reason here
            out.append(" " * (indent + 4) + f':: assumption "{reason}"')
    return "\n".join(out)


def read_spec(text):
    """(name, section title, anchor, source) of every example, in the order of the text."""
    found = []
    for match in BLOCK.finditer(text):
        heads = [h for h in SECTION.finditer(text, 0, match.start())]
        if not heads:
            sys.exit(f"example {match[1].decode()} is in no section")
        if re.search(rb"^@", match[3], re.M):
            sys.exit(f"example {match[1].decode()} has no @end of its own")
        found.append((match[1].decode(), heads[-1][2].decode(), heads[-1][1].decode(), match[3]))
    marks = len(re.findall(rb"^@example\b", text, re.M))
    names = [name for name, *_ in found]
    if not found or marks != len(found) or len(set(names)) != len(names):
        sys.exit(f"{marks} examples marked, {len(found)} read, {len(set(names))} names: {names}")
    return found


def write_migrated(found):
    changed = []
    for name, _, _, source in found:
        migrated = migrate_syntax.migrate(migrate(name, source.decode("utf-8"))).encode("utf-8")
        (ROOT / "examples" / f"{name}.pudding").write_bytes(migrated)
        if migrated != source:
            changed.append(name)
    print(f"{len(found)} examples written; migrated: {', '.join(changed)}")


def stage(found, text, out):
    rows = ["example\tsection\tanchor\tsha256\tstated by the specification"]
    for name, title, anchor, source in found:
        quotes = STATED.get(name, [])
        for quote in quotes:
            if quote.encode("utf-8") not in text:
                sys.exit(f"{name}: the specification does not say: {quote}")
        said = " ".join(f"“{quote}”" for quote in quotes) or "-"
        rows.append("\t".join([name, title, "#" + anchor, hashlib.sha256(source).hexdigest(), said]))
    out.mkdir(parents=True, exist_ok=True)
    for old in out.glob("*.pudding"):
        if old.stem not in {name for name, *_ in found}:
            old.unlink()
    for name, _, _, source in found:
        (out / f"{name}.pudding").write_bytes(source)
    (out / "MANIFEST.tsv").write_bytes(("\n".join(rows) + "\n").encode("utf-8"))
    print(f"{len(found)} examples staged in {out}")


def main():
    parser = argparse.ArgumentParser(description="Extract the examples of a specification.")
    parser.add_argument("spec", type=Path, help="plain-text source of the specification")
    parser.add_argument("--out", type=Path, default=STAGED, help="where to stage a later specification")
    args = parser.parse_args()
    text = args.spec.read_bytes()
    found = read_spec(text)
    if {name for name, *_ in found} == {p.stem for p in FROZEN.glob("*.pudding")}:
        write_migrated(found)
    elif args.out.resolve() in (FROZEN, FROZEN.parent):
        sys.exit(f"{args.out} holds other sources")
    else:
        stage(found, text, args.out)


if __name__ == "__main__":
    main()
