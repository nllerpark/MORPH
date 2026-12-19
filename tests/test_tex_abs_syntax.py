"""Unit, adversarial, and kernel tests for token-safe TeX absolute value syntax."""

from __future__ import annotations

import os
import re
import unittest
from pathlib import Path

from morph.pipeline import MorphCompiler, ProofStatus, verify_lean_code


def _extract_emitted_prop(lean_code: str, thm_name: str) -> str:
    m = re.search(rf"theorem\s+{re.escape(thm_name)}\s*(.*?)\s*:=\s*by", lean_code, re.S)
    if not m:
        return ""
    sig = m.group(1).strip()
    if sig.startswith(":"):
        return sig[1:].strip()
    depth = 0
    for i, ch in enumerate(sig):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == ":" and depth == 0:
            binders = sig[:i].strip()
            ret = sig[i + 1 :].strip()
            return f"∀ {binders}, {ret}" if binders else ret
    return ""


class TestTexAbsSyntax(unittest.TestCase):
    def setUp(self) -> None:
        self.compiler = MorphCompiler(profile="lean-mathlib")

    def test_positive_unambiguous_abs_syntax_compiles_to_typed(self) -> None:
        cases = [
            (
                "bars_ge",
                "\\begin{theorem}[bars_ge]\n$\\forall x : \\mathbb{R}, |x - 7| \\ge 0$\n\\end{theorem}\n"
                "\\begin{proof}\nGoal: $|x - 7| \\ge 0$\n\\end{proof}",
                "(0 ≤ (|(x - 7)|))",
            ),
            (
                "lvert_rvert",
                "\\begin{theorem}[lvert_rvert]\n$\\forall x : \\mathbb{R}, \\lvert x - 7 \\rvert \\ge 0$\n\\end{theorem}\n"
                "\\begin{proof}\nGoal: $\\lvert x - 7 \\rvert \\ge 0$\n\\end{proof}",
                "(0 ≤ (|(x - 7)|))",
            ),
            (
                "triangle_ineq",
                "\\begin{theorem}[triangle_ineq]\n$\\forall a : \\mathbb{R}, \\forall b : \\mathbb{R}, |a + b| \\le |a| + |b|$\n\\end{theorem}\n"
                "\\begin{proof}\nGoal: $|a + b| \\le |a| + |b|$\n\\end{proof}",
                "((|(a + b)|) ≤ ((|a|) + (|b|)))",
            ),
            (
                "nested_lvert_rvert",
                "\\begin{theorem}[nested_lvert_rvert]\n$\\forall a : \\mathbb{R}, \\forall b : \\mathbb{R}, \\lvert \\lvert a \\rvert - \\lvert b \\rvert \\rvert \\ge 0$\n\\end{theorem}\n"
                "\\begin{proof}\nGoal: $\\lvert \\lvert a \\rvert - \\lvert b \\rvert \\rvert \\ge 0$\n\\end{proof}",
                "(0 ≤ (|((|a|) - (|b|))|))",
            ),
            (
                "have_abs_ge_zero",
                "\\begin{theorem}[exp_analysis_07]\n\\forall x \\in \\mathbb{R}, |x - 7| \\ge 0\n\\end{theorem}\n"
                "\\begin{proof}\nHave h: |x - 7| \\ge 0.\nQED.\n\\end{proof}",
                "(0 ≤ (|(x - 7)|))",
            ),
        ]
        for name, src, expected_substr in cases:
            with self.subTest(case=name):
                res = self.compiler.compile_and_verify(src, proof_frontend="tex", verify=False)
                self.assertEqual(res.status, ProofStatus.TYPED, f"{name}: diags={res.diagnostics}")
                self.assertIn(expected_substr, res.lean_code)

    def test_ambiguous_or_malformed_vertical_bars_rejected(self) -> None:
        negatives = [
            ("nested_bars_stmt", "\\begin{theorem}[t]\n$\\forall a : \\mathbb{R}, \\forall b : \\mathbb{R}, |a - |b|| \\ge 0$\n\\end{theorem}\n\\begin{proof}\nQED.\n\\end{proof}"),
            ("empty_bars_stmt", "\\begin{theorem}[t]\n$\\forall x : \\mathbb{R}, || \\ge 0$\n\\end{theorem}\n\\begin{proof}\nQED.\n\\end{proof}"),
            ("unclosed_bar_stmt", "\\begin{theorem}[t]\n$\\forall x : \\mathbb{R}, |x - 7 \\ge 0$\n\\end{theorem}\n\\begin{proof}\nQED.\n\\end{proof}"),
            ("adjacent_bars_stmt", "\\begin{theorem}[t]\n$\\forall a : \\mathbb{R}, \\forall b : \\mathbb{R}, |a||b| \\ge 0$\n\\end{theorem}\n\\begin{proof}\nQED.\n\\end{proof}"),
            ("divisibility_bar_proof", "\\begin{theorem}[t]\n$\\forall a : \\mathbb{Z}, \\forall b : \\mathbb{Z}, a = a$\n\\end{theorem}\n\\begin{proof}\nHave h: $a | b$.\nQED.\n\\end{proof}"),
            ("nested_bars_proof", "\\begin{theorem}[t]\n$\\forall a : \\mathbb{R}, \\forall b : \\mathbb{R}, 0 \\le 1$\n\\end{theorem}\n\\begin{proof}\nHave h: $|a - |b|| \\ge 0$.\nQED.\n\\end{proof}"),
            ("unmatched_rvert_proof", "\\begin{theorem}[t]\n$\\forall x : \\mathbb{R}, 0 \\le 1$\n\\end{theorem}\n\\begin{proof}\nHave h: $x \\rvert \\ge 0$.\nQED.\n\\end{proof}"),
        ]
        for name, src in negatives:
            with self.subTest(case=name):
                res = self.compiler.compile_and_verify(src, proof_frontend="tex", verify=False)
                self.assertEqual(res.status, ProofStatus.OPEN, f"{name} unexpectedly accepted: {res.lean_code}")
                self.assertTrue(res.diagnostics, f"{name} had no diagnostics")


@unittest.skipUnless(
    os.environ.get("MORPH_LEAN_WORKSPACE") and Path(os.environ["MORPH_LEAN_WORKSPACE"]).exists(),
    "Requires MORPH_LEAN_WORKSPACE with Mathlib for Lean kernel verification",
)
class TestTexAbsKernelVerification(unittest.TestCase):
    def setUp(self) -> None:
        self.workspace = Path(os.environ["MORPH_LEAN_WORKSPACE"])
        self.compiler = MorphCompiler(profile="lean-mathlib", repo_root=self.workspace)

    def _assert_exact_iff(self, res, expected_lean_prop: str, want_exact: bool) -> None:
        emitted_prop = _extract_emitted_prop(res.lean_code, res.theorem_name)
        self.assertTrue(emitted_prop)
        check_code = (
            res.lean_code
            + f"\n\ntheorem _independent_exact_iff : ({expected_lean_prop}) ↔ ({emitted_prop}) := by\n"
            + "  exact Iff.rfl\n"
            + f"\nexample : ({expected_lean_prop}) := by\n"
            + f"  exact (_independent_exact_iff).mpr @MorphGenerated.{res.theorem_name}\n"
            + "\n#print axioms _independent_exact_iff\n"
        )
        ver = verify_lean_code(check_code, "_independent_exact_iff", res.source_map, self.workspace)
        self.assertEqual(bool(ver.succeeded), want_exact)

    def test_valid_abs_propositions_kernel_verified_exact_and_clean(self) -> None:
        cases = [
            (
                "bars_ge",
                "\\begin{theorem}[bars_ge]\n$\\forall x : \\mathbb{R}, |x - 7| \\ge 0$\n\\end{theorem}\n"
                "\\begin{proof}\nGoal: $|x - 7| \\ge 0$\n\\end{proof}",
                "∀ x : ℝ, |x - 7| ≥ 0",
            ),
            (
                "nested_lvert",
                "\\begin{theorem}[nested_lvert]\n$\\forall a : \\mathbb{R}, \\forall b : \\mathbb{R}, \\lvert \\lvert a \\rvert - \\lvert b \\rvert \\rvert \\ge 0$\n\\end{theorem}\n"
                "\\begin{proof}\nGoal: $\\lvert \\lvert a \\rvert - \\lvert b \\rvert \\rvert \\ge 0$\n\\end{proof}",
                "∀ a b : ℝ, |(|a| - |b|)| ≥ 0",
            ),
        ]
        for name, src, exp_prop in cases:
            with self.subTest(case=name):
                res = self.compiler.compile_and_verify(src, proof_frontend="tex", verify=True)
                self.assertIn(res.status, (ProofStatus.PROVED, ProofStatus.CERTIFIED))
                self.assertIsNotNone(res.axiom_audit)
                self.assertTrue(res.axiom_audit.clean)
                self._assert_exact_iff(res, exp_prop, want_exact=True)

    def test_false_abs_statement_rejected_by_kernel(self) -> None:
        src = (
            "\\begin{theorem}[false_abs_lt]\n$\\forall x : \\mathbb{R}, |x - 7| < 0$\n\\end{theorem}\n"
            "\\begin{proof}\nGoal: $|x - 7| < 0$\n\\end{proof}"
        )
        res = self.compiler.compile_and_verify(src, proof_frontend="tex", verify=True)
        self.assertNotIn(res.status, (ProofStatus.PROVED, ProofStatus.CERTIFIED))

    def test_mismatched_abs_statement_rejected_by_exact_gate(self) -> None:
        src = (
            "\\begin{theorem}[mismatch_stmt]\n$\\forall x : \\mathbb{R}, |x - 7| \\ge 0$\n\\end{theorem}\n"
            "\\begin{proof}\nGoal: $|x - 7| \\ge 0$\n\\end{proof}"
        )
        res = self.compiler.compile_and_verify(src, proof_frontend="tex", verify=True)
        self.assertIn(res.status, (ProofStatus.PROVED, ProofStatus.CERTIFIED))
        self._assert_exact_iff(res, "∀ x : ℝ, |x + 7| ≥ 0", want_exact=False)


if __name__ == "__main__":
    unittest.main()
