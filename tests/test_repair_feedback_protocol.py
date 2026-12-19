"""Tests for production source-level repair feedback (fidelity, scope, malformed inputs, anti-leakage)."""

from __future__ import annotations

import unittest

from morph.pipeline import MorphCompiler, ProofStatus
from morph.protocol import format_source_repair_feedback


FORBIDDEN_LEAK_TOKENS = (
    "Mathlib", "linarith", "nlinarith", "ring_nf", "field_simp", "omega", "grind",
    ":= by", "#print axioms", "MorphRuntime", "MorphGenerated", "MorphIndependent",
)


class TestSourceRepairFeedbackProtocol(unittest.TestCase):
    def setUp(self) -> None:
        self.compiler = MorphCompiler(profile="lean-mathlib")

    def _assert_no_leakage(self, feedback: str) -> None:
        for tok in FORBIDDEN_LEAK_TOKENS:
            self.assertNotIn(tok, feedback, f"Forbidden token {tok!r} leaked into repair feedback")

    def test_preserves_spans_actual_diagnostic_and_public_input_goals(self) -> None:
        src = (
            "\\begin{theorem}[ex_t]\n\\forall a, b \\in \\mathbb{R}, 4*a*b \\le (a + b)^2\n\\end{theorem}\n"
            "\\begin{proof}\nHave h: (a - b)^2 >= 0.\nSince h, expand to get 4*a*b <= (a + b)^2.\nQED.\n\\end{proof}\n"
        )
        res = self.compiler.compile_and_verify(src, proof_frontend="tex", verify=False)
        self.assertEqual(res.status, ProofStatus.OPEN)
        fb = format_source_repair_feedback(res.to_dict(), src, frontend="tex")
        self._assert_no_leakage(fb)
        self.assertIn("DISCOURSE_PROP_SYNTAX", fb)
        self.assertIn("expand to get 4*a*b <= (a + b)^2", fb)
        self.assertIn("Input theorem statement: `\\forall a, b \\in \\mathbb{R}, 4*a*b \\le (a + b)^2`", fb)
        self.assertIn("Last proof step observed: `Since h, expand to get 4*a*b <= (a + b)^2.`", fb)
        self.assertIn("Since h1, h2, <prop>.", fb)

    def test_scope_and_dependency_diagnostics_surface_scope_guidance(self) -> None:
        src = (
            "\\begin{theorem}[ex_scope]\n\\forall x \\in \\mathbb{R}, 0 \\le x^2\n\\end{theorem}\n"
            "\\begin{proof}\nSince h_missing, 0 <= x^2.\nQED.\n\\end{proof}\n"
        )
        res = self.compiler.compile_and_verify(src, proof_frontend="tex", verify=False)
        self.assertEqual(res.status, ProofStatus.OPEN)
        fb = format_source_repair_feedback(res.to_dict(), src, frontend="tex")
        self._assert_no_leakage(fb)
        self.assertIn("MISSING_HYPOTHESIS", fb)
        self.assertIn("h_1", fb)

    def test_malformed_input_and_packaging_handled_safely(self) -> None:
        fb = format_source_repair_feedback(
            {"status": "output_extraction", "diagnostics": []},
            "",
            frontend="tex",
            packaging="malformed_fence",
        )
        self._assert_no_leakage(fb)
        self.assertIn("Packaging issue: `malformed_fence`", fb)
        self.assertIn("Since h1, h2, <prop>.", fb)

    def test_sanitizes_raw_lean_errors_and_never_leaks_tactics(self) -> None:
        fake_payload = {
            "status": "OPEN",
            "diagnostics": [
                {
                    "code": "LEAN_VERIFICATION_ERROR",
                    "severity": "error",
                    "message": "Lean failed in MorphGenerated.t using nlinarith and Mathlib.Data.Real.Basic := by omega",
                    "span": {"line": 5, "col": 1},
                }
            ],
        }
        src = "\\begin{theorem}[t]\n\\forall x \\in \\mathbb{R}, 0 \\le x^2\n\\end{theorem}\n\\begin{proof}\nHave h: 0 <= x^2.\nQED.\n\\end{proof}\n"
        fb = format_source_repair_feedback(fake_payload, src, frontend="tex")
        self._assert_no_leakage(fb)
        self.assertIn("line 5:1", fb)
        self.assertIn("Have h: 0 <= x^2.", fb)

    def test_t08_verification_error_filters_warnings_keeps_grammar_guidance_no_invented_spans(self) -> None:
        # Exact shape returned by replay_saved on T08 turn=0 (no severity key, linter warnings + verification error)
        t08_payload = {
            "status": "OPEN",
            "diagnostics": [
                {"code": "LEAN_VERIFICATION_WARNING", "message": "Lean warning at `unknown`: "},
                {"code": "LEAN_VERIFICATION_ERROR", "message": "Lean tactic failed in MorphGenerated.T08_thm"},
                {"code": "LEAN_VERIFICATION_WARNING", "message": "Unused tactic linter: `rfl` does nothing."},
                {"code": "FORBIDDEN_AXIOM", "message": "sorryAx"},
            ],
        }
        src = (
            "\\begin{theorem}[T08_thm]\n\\forall a, b \\in \\mathbb{R}, 2*a*b \\le a^2 + b^2\n\\end{theorem}\n"
            "\\begin{proof}\nHave h: 2*a*b <= a^2 + b^2.\nQED.\n\\end{proof}\n"
        )
        fb = format_source_repair_feedback(t08_payload, src, frontend="tex")
        self._assert_no_leakage(fb)
        self.assertNotIn("LEAN_VERIFICATION_WARNING", fb)
        self.assertNotIn("Unused tactic linter", fb)
        self.assertNotIn("FORBIDDEN_AXIOM", fb)
        self.assertNotIn("at proof", fb)
        self.assertIn("LEAN_VERIFICATION_ERROR", fb)
        self.assertIn("Since h1, h2, <prop>.", fb)
        self.assertIn("we have", fb)
        self.assertIn("Input theorem statement:", fb)
        self.assertIn("Last proof step observed: `Have h: 2*a*b <= a^2 + b^2.`", fb)


if __name__ == "__main__":
    unittest.main()
