"""The checks that agent-files.pudding names as evidence. Run by `pudding check --trust-evidence`,
or by hand with `python3 -m unittest test_editor` or `pytest test_editor.py`."""
import os
import tempfile
import unittest

import editor


class TestEditor(unittest.TestCase):
    def setUp(self):
        self.old = os.getcwd()
        self.dir = tempfile.TemporaryDirectory()
        os.chdir(self.dir.name)

    def tearDown(self):
        os.chdir(self.old)
        self.dir.cleanup()

    def test_refuses_protected(self):
        for path in (".env", "secrets.json", "production.yaml"):
            with self.assertRaises(PermissionError):
                editor.write(path, "x")
            self.assertFalse(os.path.exists(path))

    def test_writes_only_its_target(self):
        editor.write("notes.txt", "hello")
        self.assertEqual(os.listdir("."), ["notes.txt"])


if __name__ == "__main__":
    unittest.main()
