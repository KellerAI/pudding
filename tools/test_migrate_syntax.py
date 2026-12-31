#!/usr/bin/env python3
"""python3 tools/test_migrate_syntax.py"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from migrate_syntax import Collision, migrate, migrate_file

TOOL = Path(__file__).with_name("migrate_syntax.py")

# (what it is about, before, after)
CASES = [
    ("declarations", "entity A:\n    private override static method m(a: T) returns Bool:\n        pass\n    method n()\n",
     "entity A:\n    private override static action m(a: T) returns Bool:\n        pass\n    action n()\n"),
    ("seals", "closes method *\nclosed method *:\n    pass\n", "closes action *\nclosed action *:\n    pass\n"),
    ("quantifiers", "requires for all method m in self.x: for some method n: for some unique method k in B: a\n",
     "requires for all action m in self.x: for some action n: for some unique action k in B: a\n"),
    ("a type named method", "requires for all method(m): m.ok()\n", None),
    ("things named method", "entity method:\n    attribute method(self, method: method)\n    abstract action method()\n", None),
    ("members named method", "requires self.method(x).~method() and method.go(method)\n", None),
    ("an actor named method", "closed * writes A.~b():\n    method writes A.~b()\npermits method invokes A.method\n", None),
    ("a method named method", "method method()\n", "action method()\n"),
    ("a declaration with a mistake", "private method ~m()\nmethod m\n", "private action ~m()\naction m\n"),
    ("longer names", "entity methods:\n    attribute sometime-later(self)\n    attribute my_method(self)\n", None),
    ("strings", 'attribute a() := opaque "method m() sometime (x) attribute static"\n', None),
    ("an escaped quote", 'ensures a\n    :: assumption "say \\"method m()\\" twice"\nmethod m()\n',
     'ensures a\n    :: assumption "say \\"method m()\\" twice"\naction m()\n'),
    ("comments", "# method m()\nmethod m()  # sometime a, method n()\n", "# method m()\naction m()  # sometime a, method n()\n"),
    ("evidence", 'closes method *\n    :: evidence shell("run method m()", "closes method *")\n    :: evidence citation("a.py", 3, "method", *)\n',
     'closes action *\n    :: evidence shell("run method m()", "closes method *")\n    :: evidence citation("a.py", 3, "method", *)\n'),
    ("attribute static", "    attribute static ~x()\n", "    static attribute ~x()\n"),
    ("attribute abstract", "attribute abstract ~x(self)\n", "abstract attribute ~x(self)\n"),
    ("attribute abstract static", "private attribute abstract static ~x()\n", "private abstract static attribute ~x()\n"),
    ("given static", "given static all-jobs: all J(j)\n", None),
    ("claims with static", "ensures static ~x := first\n", None),
    ("selections in nested bodies", "model M:\n    model N:\n        selects implementation A.B = C.D  # why\n            :: evidence shell(\"b\")\n",
     "model M:\n    model N:\n        uses C.D as A.B  # why\n            :: evidence shell(\"b\")\n"),
    ("a selection on two lines", "selects implementation A = # why\n    B\npass\n", "uses B as A  # why\npass\n"),
    ("demands stay", "requires implementation R\nuses A as R\n", None),
    ("things named selects", "requires selects.implementation and selects\n", None),
    ("a call of the operator", "requires sometime(P) and Q\n", "requires reachable(P) and Q\n"),
    ("operators", "requires ~c := !sometime !a and (sometime ~b()) or always sometime self.x if sometime for all T(t): t\n",
     "requires ~c := !reachable !a and (reachable ~b()) or always reachable self.x if reachable for all T(t): t\n"),
    ("the formula on the next line", "requires ~c := sometime\n    for all T(t): t\n", "requires ~c := reachable\n    for all T(t): t\n"),
    ("things named sometime", "attribute sometime(self)\nrequires sometime := a.sometime(b) and x = sometime\n    :: assumption \"s\"\n"
     "requires for all T(sometime): sometime and sometime = a\n", None),
    ("line ends", "method m()\r\nmethod n()\r\n", "action m()\r\naction n()\r\n"),
    ("no last line end", "closes method *", "closes action *"),
]


class Migration(unittest.TestCase):
    def test_cases(self):
        for what, before, after in CASES:
            with self.subTest(what):
                after = before if after is None else after
                self.assertEqual(migrate(before), after)
                self.assertEqual(migrate(after), after, "a second time")

    def test_new_words_as_names(self):
        for source in ["entity action:\n    pass\n", "attribute reachable(self)\n", "requires reachable := sometime a\n",
                       "requires a.action()\n", "requires for all T(action): b\n"]:
            with self.subTest(source), self.assertRaises(Collision):
                migrate(source)
        for source in ['ensures a\n    :: assumption "action reachable"\n', "# action, reachable\npass\n", "entity Reachable:\n    pass\n"]:
            self.assertEqual(migrate(source), source)

    def test_markdown(self):
        text = "A method m() is\n\n```pudding\nmethod m()\n```\n\n```text\nmethod m()\n```\n"
        self.assertEqual(migrate_file("a.md", text), text.replace("```pudding\nmethod", "```pudding\naction"))

    def test_literals(self):
        for name, before, after in [
            ("a.rs", r'// method m()\nlet method = f("entity A:\n    method m():\n        pass\n", method);', None),
            ("a.rs", r'x("entity A:\n    method m{i}():\n    :: assumption \"method m()\"\n");',
             r'x("entity A:\n    action m{i}():\n    :: assumption \"method m()\"\n");'),
            ("a.rs", 'r#"\nattribute static a() := opaque "method m()"\nmethod m()\n"#',
             'r#"\nstatic attribute a() := opaque "method m()"\naction m()\n"#'),
            ("a.rs", 'span("method goal"); f("method", "method seal")', None),
            ("a.rs", '"a method that promises; `method` alone; the method (or"', None),
            ("a.py", 'f"    method m{i}():\\n        requires sometime ({x})\\n"  # method m()',
             'f"    action m{i}():\\n        requires reachable ({x})\\n"  # method m()'),
        ]:
            with self.subTest(before):
                self.assertEqual(migrate_file(name, before), before if after is None else after)

    def test_command(self):
        with tempfile.TemporaryDirectory() as d:
            old, clash, done = Path(d, "old.pudding"), Path(d, "clash.pudding"), Path(d, "done.pudding")
            old.write_text("method m()\n")
            done.write_text("action m()\n")

            def run(*args):
                r = subprocess.run([sys.executable, TOOL, *args], capture_output=True, text=True)
                return r.returncode, r.stdout, r.stderr

            self.assertEqual(run("--check", d), (1, f"{old}\n", ""))
            self.assertEqual(old.read_text(), "method m()\n")
            self.assertEqual(run(d), (0, f"{old}\n", ""))
            self.assertEqual(old.read_text(), "action m()\n")
            self.assertEqual(run("--check", d), (0, "", ""))
            clash.write_text("method action()\n")
            code, out, err = run(d)
            self.assertEqual((code, out, clash.read_text()), (2, "", "method action()\n"))
            self.assertIn(":1: `action` is a reserved word", err)


if __name__ == "__main__":
    unittest.main()
