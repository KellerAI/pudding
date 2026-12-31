#!/usr/bin/env python3
"""python3 tools/test_extract_examples.py"""

import contextlib
import hashlib
import io
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import extract_examples

SPEC = """## one | One | The first section

@example lamp | A lamp. It can be lit.
entity Lamp:
    attribute ~lit(self) := opaque "Lit — or not"

    action light():
        accepts if true
@end

@art lamp | No example.

## two | Two | The second section

@example two-lamps | Two.
entity Lamp:
    pass
@end
"""


class Extraction(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name)
        self.out = self.dir / "staged"

    def run_tool(self, text, *flags):
        spec = self.dir / "spec.txt"
        spec.write_bytes(text.encode("utf-8"))
        argv = ["extract_examples.py", str(spec), "--out", str(self.out), *flags]
        with mock.patch("sys.argv", argv), contextlib.redirect_stdout(io.StringIO()):
            extract_examples.main()

    def staged(self):
        return {p.name: p.read_bytes() for p in self.out.iterdir()}

    def test_a_later_specification_is_staged_unchanged(self):
        self.run_tool(SPEC)
        first = self.staged()
        self.assertEqual(sorted(first), ["MANIFEST.tsv", "lamp.pudding", "two-lamps.pudding"])
        lamp = SPEC.split("It can be lit.\n")[1].split("@end")[0].encode("utf-8")
        self.assertEqual(first["lamp.pudding"], lamp)
        rows = [r.split("\t") for r in first["MANIFEST.tsv"].decode("utf-8").splitlines()[1:]]
        self.assertEqual(rows[0], ["lamp", "The first section", "#one", hashlib.sha256(lamp).hexdigest(), "-"])
        self.assertEqual(rows[1][:3], ["two-lamps", "The second section", "#two"])
        self.run_tool(SPEC)
        self.assertEqual(self.staged(), first)

    def test_a_removed_example_is_removed(self):
        self.run_tool(SPEC)
        self.run_tool(SPEC.split("## two")[0])
        self.assertEqual(sorted(self.staged()), ["MANIFEST.tsv", "lamp.pudding"])

    def test_nothing_is_skipped_silently(self):
        for what, text in {
            "a name that cannot be read": SPEC.replace("@example lamp", "@example Lamp_1"),
            "a missing end": SPEC.replace("true\n@end", "true"),
            "the same name twice": SPEC.replace("two-lamps", "lamp"),
            "no example": "## one | One | The first section\n",
        }.items():
            with self.subTest(what), self.assertRaises(SystemExit):
                self.run_tool(text)
        self.assertFalse(self.out.exists())

    def test_quotations_have_to_be_in_the_text(self):
        with mock.patch.dict(extract_examples.STATED, lamp=["It can be lit."]):
            self.run_tool(SPEC)
            self.assertIn("“It can be lit.”", self.staged()["MANIFEST.tsv"].decode("utf-8"))
            with self.assertRaises(SystemExit):
                self.run_tool(SPEC.replace("can be", "is never"))

    def test_the_original_29_are_still_migrated(self):
        frozen = sorted(extract_examples.FROZEN.glob("*.pudding"))
        text = "## all | All | All\n\n" + "\n".join(
            f"@example {p.stem} | Frozen.\n{p.read_text(encoding='utf-8')}@end\n" for p in frozen)
        (self.dir / "examples").mkdir()
        with mock.patch.object(extract_examples, "ROOT", self.dir):
            self.run_tool(text)
        written = {p.name: p.read_bytes() for p in (self.dir / "examples").iterdir()}
        self.assertEqual(sorted(written), [p.name for p in frozen])
        self.assertIn(b":: assumption", written["queue.pudding"])
        self.assertNotIn(b"assumes", b"".join(written.values()))
        self.assertFalse(self.out.exists())


if __name__ == "__main__":
    unittest.main()
