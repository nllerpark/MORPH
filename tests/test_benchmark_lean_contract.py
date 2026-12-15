"""Adversarial exact-statement and axiom checks for the local benchmark verifier."""

from __future__ import annotations

import os
import unittest

from benchmarks.run_local import _generated_declaration, lean_check


@unittest.skipUnless(os.environ.get("MORPH_LEAN_WORKSPACE"), "requires the isolated pinned Lean workspace")
class TestBenchmarkLeanContract(unittest.TestCase):
    def test_direct_answer_may_use_its_own_theorem_name(self) -> None:
        case = {"name": "pilot", "expected_type": "2 + 2 = 4", "checker_imports": []}
        result = lean_check("theorem answer : 2 + 2 = 4 := by rfl", case)
        self.assertTrue(result["accepted"])
        self.assertEqual(result["verified_declaration_name"], "answer")

    def test_morph_name_is_strict_and_multiple_direct_targets_are_ambiguous(self) -> None:
        source = "theorem answer : True := by trivial\ntheorem other : True := by trivial"
        self.assertEqual(_generated_declaration(source, None)[1], "ambiguous_target_declaration")
        self.assertEqual(_generated_declaration(source, "pilot")[1], "expected_theorem_name_missing")

    def test_wrong_statement_is_rejected_even_when_output_theorem_compiles(self) -> None:
        case = {"name": "pilot", "expected_type": "2 + 2 = 4", "checker_imports": []}
        result = lean_check("theorem pilot : True := by trivial", case)
        self.assertEqual(result["failure_stage"], "exact_statement_mismatch")
        self.assertFalse(result["accepted"])

    def test_custom_axiom_is_rejected_after_kernel_elaboration(self) -> None:
        case = {"name": "pilot", "expected_type": "2 + 2 = 4", "checker_imports": []}
        source = "axiom leaked : 2 + 2 = 4\ntheorem pilot : 2 + 2 = 4 := leaked"
        result = lean_check(source, case)
        self.assertTrue(result["kernel_verified"])
        self.assertFalse(result["axiom_audit_clean"])
        self.assertFalse(result["accepted"])

    def test_sorry_ax_is_rejected(self) -> None:
        case = {"name": "pilot", "expected_type": "2 + 2 = 4", "checker_imports": []}
        result = lean_check("theorem pilot : 2 + 2 = 4 := by sorry", case)
        self.assertTrue(result["kernel_verified"])
        self.assertIn("sorryAx", result["axiom_names"])
        self.assertFalse(result["accepted"])

    def test_importing_frontend_emission_keeps_imports_before_guard(self) -> None:
        # The real MORPH emitter puts imports at the top of its source. The
        # verifier moves only that leading import block before its guard alias.
        from benchmarks.run_local import _move_leading_imports

        imports, body = _move_leading_imports(
            "-- fingerprint\nimport Mathlib.Tactic.Ring\n\ntheorem pilot : True := by trivial\n"
        )
        self.assertEqual(imports, ["import Mathlib.Tactic.Ring"])
        self.assertIn("theorem pilot", body)


if __name__ == "__main__":
    unittest.main()
