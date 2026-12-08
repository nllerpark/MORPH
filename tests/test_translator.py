"""Regression tests for the Round 1 minimal Python-to-Lean prototype translator.

These checks were bare module-level functions and therefore never collected
by `unittest discover`. They are now a proper `TestCase` that uses temporary
files instead of polluting the repository working directory, and the three
original assertions are unchanged. The prototype translator
(`src/morph_translator.py`) is superseded by the full compiler pipeline but
is retained — and still used by `src/semantic_integrity.py` — for the Round 1
identity-translation record.
"""

import subprocess
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]


class TestMorphTranslatorPrototype(unittest.TestCase):
    def run_translator(self, src_code: str) -> str:
        with tempfile.TemporaryDirectory() as tmp:
            src_path = Path(tmp) / "tmp_src.py"
            dst_path = Path(tmp) / "tmp_out.lean"
            src_path.write_text(src_code)
            subprocess.run(
                [
                    "python3",
                    str(REPO_ROOT / "src" / "morph_translator.py"),
                    str(src_path),
                    str(dst_path),
                ],
                check=True,
            )
            return dst_path.read_text()

    def test_simple_add(self) -> None:
        out = self.run_translator("1 + 2")
        self.assertIn("Expr.add Expr.int 1 Expr.int 2", out)

    def test_variable(self) -> None:
        out = self.run_translator("x")
        self.assertIn('Expr.var "x"', out)

    def test_let(self) -> None:
        out = self.run_translator("a = 3")
        # the prototype's documented placeholder body yields int 0
        self.assertIn('Expr.letE "a" Expr.int 3 Expr.int 0', out)


if __name__ == "__main__":
    unittest.main()
