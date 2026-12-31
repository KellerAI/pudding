#!/usr/bin/env python3
"""Write down the acceptance that an action had before D82.

    python3 tools/state_acceptance.py FILE.pudding ...    rewrite in place
    python3 tools/state_acceptance.py --check FILE ...    say which files would change

Until D82 an action had to succeed for every input that no `rejects if` refused. Now it only has to where an
`accepts if` says so. This adds the clause that means what was implied: `accepts if true`, or the negation of
the refusals. It is not part of a migration of the spelling, because a source need not have meant the old
rule: whoever is content with an action that may refuse leaves it alone.

An `override` gets nothing, because it inherits the acceptance of what it overrides. An action that has an
`accepts if` already is left alone. So is one with a `fallible` call, and it is listed: it was excused where
the call refuses, and no guard can say that. The input has to parse.
"""
import re
import sys

HEAD = re.compile(r"^(\s*)((?:abstract|override|private|guarded|static|final)\s+)*action\s+\w+\s*\(")


def indent(line):
    return len(line) - len(line.lstrip(" "))


def bare(line):
    """Without a comment. A `#` in a string stays."""
    out, quoted, i = "", False, 0
    while i < len(line):
        c = line[i]
        if c == "\\" and quoted:
            out += line[i : i + 2]
            i += 2
            continue
        if c == '"':
            quoted = not quoted
        if c == "#" and not quoted:
            break
        out += c
        i += 1
    return out.rstrip()


def depth(text):
    text = re.sub(r'"(\\.|[^"\\])*"', "", text)
    return sum(text.count(c) for c in "([{") - sum(text.count(c) for c in ")]}")


def state(source):
    lines = source.split("\n")
    out, i = [], 0
    while i < len(lines):
        found = HEAD.match(lines[i])
        if not found:
            out.append(lines[i])
            i += 1
            continue
        own = indent(lines[i])
        head = [lines[i]]
        i += 1
        while depth(" ".join(bare(h) for h in head)) > 0:
            head.append(lines[i])
            i += 1
        body = []
        while i < len(lines) and (not lines[i].strip() or indent(lines[i]) > own):
            body.append(lines[i])
            i += 1
        # Blank lines after the body are not part of it.
        rest = []
        while body and not body[-1].strip():
            rest.insert(0, body.pop())
        is_override = "override" in head[0].split("action")[0].split()
        out += head
        fallible = any(re.search(r"\binvokes\s+fallible\b", bare(b)) for b in body)
        if fallible and not is_override:
            print(f"  left alone, because a call may refuse: {bare(head[0]).strip()}", file=sys.stderr)
        out += body if is_override or fallible else stated(out, own, body)
        out += rest
    return "\n".join(out)


def negated(e):
    """Without parentheses around a single read."""
    if " " in e:
        return f"!({e})"
    return e[1:] if e.startswith("!") and not e.startswith("!(") else f"!{e}"


def stated(out, own, body):
    text = [b for b in body if bare(b).strip()]
    if any(bare(b).strip().startswith("accepts if") for b in text):
        return body
    level = min((indent(b) for b in text), default=own + 4)
    refusals, k = [], 0
    while k < len(body):
        line = bare(body[k])
        if indent(body[k]) == level and line.strip().startswith("rejects if"):
            whole = line.strip()[len("rejects if") :].strip()
            k += 1
            while k < len(body) and body[k].strip() and indent(body[k]) > level:
                more = bare(body[k]).strip()
                if more.startswith("::"):
                    break
                whole += " " + more
                k += 1
            refusals.append(whole)
        else:
            k += 1
    clause = "accepts if " + (" and ".join(map(negated, refusals)) or "true")
    line = " " * level + clause
    if [bare(b).strip() for b in text] == ["pass"]:
        return [line if bare(b).strip() == "pass" else b for b in body]
    if not text and not bare(out[-1]).endswith(":"):
        out[-1] = bare(out[-1]) + ":"
    return [line] + body


def main():
    args = sys.argv[1:]
    check = "--check" in args
    changed = 0
    for path in (a for a in args if a != "--check"):
        with open(path, encoding="utf-8") as f:
            old = f.read()
        new = state(old)
        if new == old:
            continue
        changed += 1
        print(path)
        if not check:
            with open(path, "w", encoding="utf-8") as f:
                f.write(new)
    return 1 if check and changed else 0


if __name__ == "__main__":
    sys.exit(main())
