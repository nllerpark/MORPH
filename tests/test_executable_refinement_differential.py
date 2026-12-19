"""Differential correspondence tests between the verified Lean 4 executable
reference (`src/lean/MorphExecutableRefinement.lean`) and the production Python
frontends (`src/morph/frontends/{tex,python,discourse}_frontend.py`).

Honest scope note:
Differential tests check agreement between the verified Lean executable
reference and the unverified Python implementation on concrete positive,
boundary, and adversarial cases. Passing differential tests provides empirical
correspondence evidence — it does NOT constitute a mechanized refinement proof
of the Python codebase.
"""

from __future__ import annotations

import shutil
import subprocess
import unittest
from pathlib import Path

from src.morph.ast_nodes import BinOp, CallExpr, Compare, HaveStepAST, Var
from src.morph.frontends.discourse_frontend import parse_discourse
from src.morph.frontends.python_frontend import parse_python_proof
from src.morph.frontends.tex_frontend import _tex_convert_fragment, parse_tex_statement

REPO_ROOT = Path(__file__).resolve().parents[1]


def _run_lean_eval(commands: str) -> list[str]:
    """Evaluate Lean commands importing `MorphExecutableRefinement` in one batch."""
    src = "import MorphExecutableRefinement\nopen MorphExecutableRefinement\n" + commands
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=REPO_ROOT,
        input=src,
        text=True,
        capture_output=True,
        timeout=60,
        check=True,
    )
    return [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]


@unittest.skipUnless(shutil.which("lake"), "Lean 4 / lake toolchain not available")
class TestExecutableRefinementDifferential(unittest.TestCase):
    """Compare Lean `MorphExecutableRefinement` against production Python frontends."""

    @classmethod
    def setUpClass(cls) -> None:
        # Run a single batched Lean evaluation for fast deterministic differential checks.
        cls.lean_out = _run_lean_eval(
            "\n".join(
                [
                    # 0: |a - b|
                    '#eval (parseTexExpr [.tBar, .tVar "a", .tMinus, .tVar "b", .tBar]).isSome',
                    # 1: \lvert a + \lvert b \rvert \rvert
                    '#eval (parseTexExpr [.tLVert, .tVar "a", .tPlus, .tLVert, .tVar "b", .tRVert, .tRVert]).isSome',
                    # 2: empty ||
                    "#eval (parseTexExpr [.tBar, .tBar]).isSome",
                    # 3: unclosed |a
                    '#eval (parseTexExpr [.tBar, .tVar "a"]).isSome',
                    # 4: nested raw |a + |b||
                    '#eval (parseTexExpr [.tBar, .tVar "a", .tPlus, .tBar, .tVar "b", .tBar, .tBar]).isSome',
                    # 5: adjacent |a||b|
                    '#eval (parseTexExpr [.tBar, .tVar "a", .tBar, .tBar, .tVar "b", .tBar]).isSome',
                    # 6: post-operand x |y|
                    '#eval (parseTexExpr [.tVar "x", .tBar, .tVar "y", .tBar]).isSome',
                    # 7: freshSinceName skipping reserved h_since_1
                    '#eval (freshSinceName ["h_since_1", "h1"] 1).1',
                    # 8: T43 anon Since checker
                    "#eval checkCoreTheorem (lowerTex sampleTexT43AnonSince)",
                    # 9: Python scoped imp checker
                    "#eval (lowerPython samplePyScopedImp).map checkCoreTheorem",
                    # 10: Experimental Discourse scoped MP checker
                    "#eval checkCoreTheorem (lowerDiscourse sampleDiscourseScoped)",
                    # 11: False negative control NEG_02 rejected
                    "#eval checkCoreTheorem (lowerTex sampleNeg02False)",
                ]
            )
        )
        assert len(cls.lean_out) == 12, f"Unexpected Lean eval output: {cls.lean_out}"

    def test_tex_abs_positive_and_adversarial_agreement(self) -> None:
        # 0: |a - b| accepted by both Lean and Python
        self.assertEqual(self.lean_out[0], "true")
        conv, diags = _tex_convert_fragment("|a - b|", "<diff>", 1)
        self.assertIsNotNone(conv)
        self.assertEqual(diags, [])
        self.assertIn("abs(", conv)

        # Also check statement-level parser agrees on |a - b|
        stmt_res = parse_tex_statement(r"\forall a, b \in \mathbb{Z}, 0 \le |a - b|")
        self.assertIsNotNone(stmt_res.theorem)
        self.assertEqual(stmt_res.diagnostics, [])
        concl = stmt_res.theorem.conclusion
        self.assertIsInstance(concl, Compare)
        self.assertIsInstance(concl.right, CallExpr)
        self.assertEqual(concl.right.func, "abs")
        self.assertIsInstance(concl.right.args[0], BinOp)

        # 1: explicit nested \lvert a + \lvert b \rvert \rvert accepted by both
        self.assertEqual(self.lean_out[1], "true")
        conv_nested, diags_nested = _tex_convert_fragment(r"\lvert a + \lvert b \rvert \rvert", "<diff>", 1)
        self.assertIsNotNone(conv_nested)
        self.assertEqual(diags_nested, [])
        self.assertIn("abs(a + abs(b))", conv_nested)

        # 2..6: adversarial ambiguous raw bars rejected fail-closed by BOTH Lean and Python
        adversarial_cases = [
            (2, "||"),
            (3, "|a"),
            (4, "|a + |b||"),
            (5, "|a||b|"),
            (6, "x |y|"),
        ]
        for idx, snippet in adversarial_cases:
            with self.subTest(snippet=snippet):
                self.assertEqual(self.lean_out[idx], "false")
                c_out, c_diags = _tex_convert_fragment(snippet, "<diff>", 1)
                self.assertIsNone(c_out, f"Python failed to reject ambiguous bar `{snippet}`")
                self.assertTrue(len(c_diags) > 0)

    def test_anonymous_since_hygiene_and_collision_avoidance_agreement(self) -> None:
        # Lean skips reserved `h_since_1` and produces `h_since_2`
        self.assertEqual(self.lean_out[7], '"h_since_2"')

        # Production discourse_frontend.py skips reserved `h_since_1` identically
        src = "\n".join(
            [
                "Theorem collision_test:",
                "Let a, b in Int.",
                "Assume h_since_1: a <= b.",
                "Goal: a <= b.",
                "Since h_since_1, a <= b.",
                "QED.",
            ]
        )
        res = parse_discourse(src)
        self.assertIsNotNone(res.theorem)
        self.assertEqual(res.diagnostics, [])
        self.assertEqual(len(res.theorem.steps), 1)
        step = res.theorem.steps[0]
        self.assertIsInstance(step, HaveStepAST)
        self.assertEqual(step.name, "h_since_2")
        self.assertEqual(step.deps, ("h_since_1",))

    def test_python_tex_discourse_core_acceptance_and_false_rejection(self) -> None:
        # 8: TeX T43 anon Since accepted in Lean reference
        self.assertEqual(self.lean_out[8], "true")
        # 9: Python scoped imp accepted in Lean reference & parsed cleanly in Python frontend
        self.assertEqual(self.lean_out[9], "some true")
        py_src = (
            "def scoped_imp(p: Prop, q: Prop) -> Prop:\n"
            "    with assume(p) as hp:\n"
            "        with assume(q) as hq:\n"
            "            return hp\n"
        )
        py_res = parse_python_proof(py_src)
        self.assertIsNotNone(py_res.theorem)
        self.assertEqual(py_res.diagnostics, [])
        self.assertEqual([a.name for a in py_res.theorem.assumptions], ["hp", "hq"])

        # 10: Experimental Discourse scoped MP accepted in Lean reference & parsed cleanly in Python
        self.assertEqual(self.lean_out[10], "true")
        disc_src = "\n".join(
            [
                "Theorem discourse_mp:",
                "Let p, q in Prop.",
                "Assume hp: p.",
                "Assume hpq: implies(p, q).",
                "Goal: q.",
                "Since hp, hpq, q.",
                "QED.",
            ]
        )
        disc_res = parse_discourse(disc_src)
        self.assertIsNotNone(disc_res.theorem)
        self.assertEqual(disc_res.diagnostics, [])

        # 11: False negative control NEG_02 rejected by Lean reference
        self.assertEqual(self.lean_out[11], "false")


if __name__ == "__main__":
    unittest.main()
