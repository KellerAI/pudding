#!/usr/bin/env python3
"""Rewrite Pudding source from the spelling before D75, D77 and D78 to the present one.

    tools/migrate_syntax.py PATH...            rewrite files; directories are searched
    tools/migrate_syntax.py --check PATH...    change nothing, list what would change, exit 1 if anything would
    tools/migrate_syntax.py - < in > out       one source from standard input

  method m()                             action m()
  closes method *                        closes action *
  for all method m in X: P               for all action m in X: P
  attribute abstract static ~a()         abstract static attribute ~a()
  selects implementation R = C           uses C as R
  sometime P                             reachable P

A word is replaced for the role that its token has, never for its text: strings, comments, the arguments of
evidence, longer names and names that happen to be `method` stay as they are. Running it again changes nothing.
Layout is kept. Formulas can get longer than a formatter would print them, so `fmt` may still have something to do.

`.pudding` files are read whole. In `.md` files only fenced blocks marked `pudding` are read. In `.rs` and `.py`
files string literals are read, with format placeholders standing for any name (for test sources and generators).

`action` and `reachable` are reserved now. A source that uses one of them as a name cannot be migrated without
renaming, which is the author's decision: such a file is reported, left alone, and the exit code is 2.
"""

import argparse
import re
import sys
from pathlib import Path

NAME = r"[A-Za-z_][A-Za-z0-9_]*(?:(?<=[A-Za-z])-(?=[A-Za-z])[A-Za-z0-9_]+)*"
OPERATORS = r"::|:=|!=|\.\.\.|."
SOURCE = re.compile(rf"""(?P<nl>\r?\n) | (?P<ws>[ \t]+) | (?P<comment>\#[^\n]*) | (?P<str>"(?:\\.|[^"\\\n])*"?)
                      | (?P<id>{NAME}) | (?P<num>\d+) | (?P<sym>{OPERATORS})""", re.X)
# Inside a string literal of a host language: `\n` is a line break, `\"` delimits a string of the source, and
# `{…}` is a placeholder. A backslash at the end of a line joins it with the next.
LITERAL = re.compile(rf"""(?P<nl>\\n|\n) | (?P<ws>[ \t]+|\\\n[ \t]*|\\x20) | (?P<comment>\#\ (?:(?!\\n)[^\n])*)
                       | (?P<str>\\"(?:(?!\\"|\\n)[^\n])*(?:\\")?|"[^"\n]*"?)
                       | (?P<ph>\{{\{{|\}}\}}|\{{[^{{}}\n]*\}})
                       | (?P<id>{NAME}(?:\{{[^{{}}\n]*\}}[A-Za-z0-9_]*)*) | (?P<num>\d+)
                       | (?P<sym>\\.|{OPERATORS})""", re.X)

MODIFIERS = {"private", "guarded", "abstract", "override", "static"}
# Words before a name that is being declared.
DECLARES = MODIFIERS | {"attribute", "state", "effect", "given", "entity", "model", "action", "method", "enum", "step",
                        "event", "imports", "includes", "as", "without", "before", "after", "binds", "requires", "ensures"}
OPENS_FORMULA = {"self", "result", "true", "false", "first", "new", "old", "enters", "leaves", "always", "never",
                 "sometime", "reachable", "generated", "for", "some"}
INFIX = {"and", "or", "if", "contains", "before", "after", "invokes", "where", "while", "otherwise", "in", "of", "as",
         "reads", "writes", "creates", "generates", "at", "except", "among"}


class Collision(Exception):
    pass


class Source:
    def __init__(self, text, loose=False):
        self.text, self.loose = text, loose
        self.all = [(m.lastgroup, m[0], m.start(), m.end()) for m in (LITERAL if loose else SOURCE).finditer(text)]
        self.t = [t for t in self.all if t[0] not in ("ws", "comment")]
        self.edits = []

    def kind(self, i):
        return self.t[i][0] if 0 <= i < len(self.t) else "nl"

    def word(self, i):
        """Text of a token, and nothing for a string, so that a quoted word is never taken for a keyword."""
        return self.t[i][1] if 0 <= i < len(self.t) and self.t[i][0] not in ("str", "nl") else ""

    def name(self, i):
        return self.kind(i) == "id" or self.loose and self.kind(i) == "ph"

    def replace(self, i, text):
        self.edits.append((self.t[i][2], self.t[i][3], text))

    def path(self, i):
        """Index after a path that starts at `i`, or None."""
        if not self.name(i):
            return None
        i += 1
        while self.word(i) == "." and self.name(i + 1):
            i += 2
        return i

    def declares(self, i):
        """`method` or `action` at `i` is the keyword of a declaration, a seal or a quantifier."""
        before = self.word(i - 1)
        starts = self.kind(i - 1) == "nl" or before in MODIFIERS or self.loose and self.kind(i - 1) in ("ph", "str")
        if before in ("closes", "closed"):
            return self.word(i + 1) == "*"
        if not self.name(i + 1):
            # `method ~m()` is an error too, but nothing else than a declaration.
            return starts and self.word(i + 1) == "~"
        if before in ("all", "some", "unique"):
            return self.word(i + 2) in ("in", ":")
        # `method m` without its list is an error in either spelling, but still a declaration.
        return starts and (self.word(i + 2) == "(" or self.kind(i + 2) == "nl" and not self.loose)

    def temporal(self, i):
        """`sometime` or `reachable` at `i` is an operator: a formula follows and no name can stand here."""
        before = self.word(i - 1)
        if before in (".", "~"):
            return False
        after = i + 1
        if self.kind(after) == "nl":
            # The old word left its line incomplete, so the formula may be on the next one, indented deeper.
            while self.kind(after) == "nl" and after < len(self.t):
                after += 1
            if after >= len(self.t) or self.word(after) == "::" or self.column(after) <= self.column(i, line=True):
                return False
        word = self.word(after)
        if word == "(":
            return before not in DECLARES - {"requires", "ensures"}
        if word in ("!", "~", "*"):
            return True
        return word in OPENS_FORMULA or self.name(after) and word not in INFIX

    def column(self, i, line=False):
        """Column of a token, or the indentation of its line."""
        start = self.text.rfind("\n", 0, self.t[i][2]) + 1
        if line:
            return len(self.text[start:]) - len(self.text[start:].lstrip(" "))
        return self.t[i][2] - start

    def migrated(self):
        for i, (kind, text, start, _) in enumerate(self.t):
            if kind != "id":
                continue
            line = self.text.count("\n", 0, start) + 1
            if text == "method" and self.declares(i):
                self.replace(i, "action")
            elif text == "sometime" and self.temporal(i):
                self.replace(i, "reachable")
            elif text == "attribute" and self.word(i + 1) in ("abstract", "static"):
                last = i + 1
                while self.word(last + 1) in ("abstract", "static"):
                    last += 1
                words = [self.word(j) for j in range(i + 1, last + 1)]
                self.edits.append((start, self.t[last][3], " ".join([*sorted(words), "attribute"])))
            elif text == "selects" and self.word(i + 1) == "implementation":
                self.selection(i)
            elif text == "action" and not self.declares(i) or text == "reachable" and not self.temporal(i):
                if not self.loose:
                    raise Collision(f"{line}: `{text}` is a reserved word now, and is a name here")
        out, at = [], 0
        for start, end, text in sorted(self.edits):
            out += [self.text[at:start], text]
            at = end
        return "".join(out) + self.text[at:]

    def selection(self, i):
        role = self.path(i + 2)
        if role is None or self.word(role) != "=":
            return
        by = role + 1
        while self.kind(by) == "nl" and by < len(self.t):  # `=` leaves its line incomplete
            by += 1
        end = self.path(by)
        if end is None:
            return
        spell = lambda a, b: "".join(t[1] for t in self.t[a:b])
        start, stop = self.t[i][2], self.t[end - 1][3]
        text = f"uses {spell(by, end)} as {spell(i + 2, role)}"
        inside = [t[1].rstrip() for t in self.all if t[0] == "comment" and start < t[2] < stop]
        self.edits.append((start, stop, "  ".join([text, *inside])))


def migrate(text):
    """A whole source."""
    return Source(text).migrated()


def migrate_literal(text):
    """What stands between the quotes of a string literal in Rust or Python."""
    return Source(text, loose=True).migrated()


FENCE = re.compile(r"^(?P<open>[ ]*```pudding[^\n]*\n)(?P<body>.*?)(?=^[ ]*```)", re.S | re.M)
RUST = re.compile(r"""//[^\n]* | /\*.*?\*/ | '(?:\\.[^']*|[^\\'])' | b?r(?P<h>\#*)"(?P<raw>.*?)"(?P=h) | "(?P<str>(?:\\.|[^"\\])*)" """,
                  re.X | re.S)
PYTHON = re.compile(r"""\#[^\n]* | \"\"\"(?P<long>.*?)\"\"\" | "(?P<str>(?:\\.|[^"\\\n])*)" | '(?P<one>(?:\\.|[^'\\\n])*)' """,
                    re.X | re.S)


def in_literals(text, pattern):
    def one(m):
        group = next((g for g in ("raw", "str", "long", "one") if m.groupdict().get(g)), None)
        if group is None:
            return m[0]
        a, b = m.start(group) - m.start(), m.end(group) - m.start()
        return m[0][:a] + migrate_literal(m[0][a:b]) + m[0][b:]
    return pattern.sub(one, text)


def migrate_file(name, text):
    if name.endswith(".md"):
        return FENCE.sub(lambda m: m["open"] + migrate(m["body"]), text)
    if name.endswith(".rs"):
        return in_literals(text, RUST)
    if name.endswith(".py"):
        return in_literals(text, PYTHON)
    return migrate(text)


def files(paths):
    for p in paths:
        if p.is_dir():
            yield from sorted(f for f in p.rglob("*.pudding") if not any(x.startswith(".") for x in f.relative_to(p).parts))
        else:
            yield p


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--check", action="store_true", help="change nothing and list what would change")
    a.add_argument("paths", nargs="+", type=Path)
    a = a.parse_args()
    if a.paths == [Path("-")]:
        try:
            sys.stdout.write(migrate(sys.stdin.read()))
        except Collision as e:
            sys.exit(f"-:{e}")
        return
    changed = collisions = 0
    for path in files(a.paths):
        # Bytes, so that line ends stay as they are.
        old = path.read_bytes().decode("utf-8")
        try:
            new = migrate_file(path.name, old)
        except Collision as e:
            collisions += 1
            print(f"{path}:{e}", file=sys.stderr)
            continue
        if new != old:
            changed += 1
            print(path)
            if not a.check:
                path.write_bytes(new.encode("utf-8"))
    sys.exit(2 if collisions else 1 if a.check and changed else 0)


if __name__ == "__main__":
    main()
