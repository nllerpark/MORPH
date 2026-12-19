"""Production end-to-end and adversarial tests for MORPH's checked forward
translation boundary (`src/lean/MorphForwardWire.lean` +
`src/morph/passes/lean_translation_bridge.py` + `src/morph/pipeline.py`).
"""

from __future__ import annotations

import json
import shutil
import unittest
from pathlib import Path

from morph.diagnostics import ProofStatus
from morph.passes.lean_translation_bridge import (
    BOUNDARY_UNVERIFIED_PYTHON,
    BOUNDARY_VERIFIED_LEAN,
    NAT_RAW_THEOREM_BASIS,
    certify_raw_forward_wire_in_lean,
    certify_raw_nat_source_in_lean,
    certify_raw_source_in_lean,
    try_verified_forward_translation,
)
from morph.pipeline import MorphCompiler

REPO_ROOT = Path(__file__).resolve().parents[1]


@unittest.skipUnless(shutil.which("lake"), "Lean 4 / lake toolchain not available")
class TestVerifiedForwardTranslationBridge(unittest.TestCase):
    """End-to-end production replacement + adversarial fail-closed boundary tests."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.compiler = MorphCompiler(repo_root=REPO_ROOT, profile="lean-core")

    def test_python_scoped_imp_uses_verified_lean_executable(self) -> None:
        src = (
            "def scoped_imp(p: Prop, q: Prop) -> Prop:\n"
            "    with assume(p) as hp:\n"
            "        with assume(q) as hq:\n"
            "            return hp\n"
        )
        res = self.compiler.compile_and_verify(src, proof_frontend="python", verify=True)
        self.assertEqual(res.status, ProofStatus.PROVED)
        self.assertEqual(res.translation_boundary, BOUNDARY_VERIFIED_LEAN)
        self.assertIsNotNone(res.verified_translation_boundary)
        self.assertTrue(res.verified_translation_boundary.certified)
        self.assertIsNotNone(res.axiom_audit)
        self.assertTrue(res.axiom_audit.clean)
        self.assertIn("theorem scoped_imp", res.lean_code)

    def test_tex_t43_anon_since_uses_verified_lean_executable(self) -> None:
        src = (
            "\\begin{theorem}[T43_verified_bridge]\n"
            "\\forall a, b, c \\in \\mathbb{Z}, 2*a \\le b + 1 \\to b \\le 2*c - 3 \\to a \\le c - 1\n"
            "\\end{theorem}\n"
            "\\begin{proof}\n"
            "Since h1, 2*a <= b + 1.\n"
            "Since h1, h2, a <= c - 1.\n"
            "QED.\n"
            "\\end{proof}\n"
        )
        res = self.compiler.compile_and_verify(src, proof_frontend="tex", verify=True)
        self.assertEqual(res.status, ProofStatus.PROVED)
        self.assertEqual(res.translation_boundary, BOUNDARY_VERIFIED_LEAN)
        self.assertIsNotNone(res.verified_translation_boundary)
        self.assertTrue(res.verified_translation_boundary.certified)
        self.assertIsNotNone(res.axiom_audit)
        self.assertTrue(res.axiom_audit.clean)

    def test_tex_abs_nonneg_uses_verified_lean_executable(self) -> None:
        src = (
            "\\begin{theorem}[abs_diff_verified_bridge]\n"
            "\\forall a, b \\in \\mathbb{Z}, |a - b| \\ge 0\n"
            "\\end{theorem}\n"
            "\\begin{proof}\n"
            "Have habs: |a - b| >= 0.\n"
            "QED.\n"
            "\\end{proof}\n"
        )
        res = self.compiler.compile_and_verify(src, proof_frontend="tex", verify=True)
        self.assertEqual(res.status, ProofStatus.PROVED)
        self.assertEqual(res.translation_boundary, BOUNDARY_VERIFIED_LEAN)
        self.assertIsNotNone(res.verified_translation_boundary)
        self.assertTrue(res.verified_translation_boundary.certified)
        self.assertIsNotNone(res.axiom_audit)
        self.assertTrue(res.axiom_audit.clean)

    def test_discourse_mp_uses_verified_lean_executable(self) -> None:
        src = "\n".join(
            [
                "Theorem discourse_mp_verified:",
                "Let p, q in Prop.",
                "Assume hp: p.",
                "Assume hpq: implies(p, q).",
                "Goal: q.",
                "Since hp, hpq, q.",
                "QED.",
            ]
        )
        res = self.compiler.compile_and_verify(src, proof_frontend="discourse", verify=True)
        self.assertEqual(res.status, ProofStatus.PROVED)
        self.assertEqual(res.translation_boundary, BOUNDARY_VERIFIED_LEAN)
        self.assertIsNotNone(res.verified_translation_boundary)
        self.assertTrue(res.verified_translation_boundary.certified)
        self.assertIsNotNone(res.axiom_audit)
        self.assertTrue(res.axiom_audit.clean)

    def test_adversarial_ambiguous_tex_bar_rejected_fail_closed(self) -> None:
        src = (
            "\\begin{theorem}[ambig_bar_bad]\n"
            "\\forall a, b \\in \\mathbb{Z}, |a + |b|| \\ge 0\n"
            "\\end{theorem}\n"
            "\\begin{proof}\n"
            "Have habs: |a + |b|| >= 0.\n"
            "QED.\n"
            "\\end{proof}\n"
        )
        receipt = try_verified_forward_translation(src, "tex", REPO_ROOT)
        self.assertTrue(receipt.applicable)
        self.assertFalse(receipt.certified)
        self.assertIn("rejected_by_verified_lean_executable", receipt.reason)

        res = self.compiler.compile_and_verify(src, proof_frontend="tex", verify=True)
        self.assertEqual(res.status, ProofStatus.OPEN)
        self.assertNotEqual(res.translation_boundary, BOUNDARY_VERIFIED_LEAN)

    def test_adversarial_false_neg02_rejected_fail_closed(self) -> None:
        src = (
            "\\begin{theorem}[neg02_false_bridge]\n"
            "\\forall a, b, c \\in \\mathbb{Z}, 2*a \\le b + 1 \\to b \\le 2*c - 1 \\to a \\le c - 1\n"
            "\\end{theorem}\n"
            "\\begin{proof}\n"
            "Since h1, h2, a <= c - 1.\n"
            "QED.\n"
            "\\end{proof}\n"
        )
        receipt = try_verified_forward_translation(src, "tex", REPO_ROOT)
        self.assertTrue(receipt.applicable)
        self.assertFalse(receipt.certified)
        self.assertIn("rejected_by_verified_lean_executable", receipt.reason)

        res = self.compiler.compile_and_verify(src, proof_frontend="tex", verify=True)
        self.assertEqual(res.status, ProofStatus.OPEN)
        self.assertNotEqual(res.translation_boundary, BOUNDARY_VERIFIED_LEAN)

    def test_adversarial_wire_tampering_rejected_fail_closed(self) -> None:
        # 1. Non-canonical whitespace rejected
        non_canon = '{ "assumptions": [], "binders": [], "frontend": "tex", "goal": {"k": "true"}, "name": "t", "steps": [] }'
        r1 = certify_raw_forward_wire_in_lean(non_canon, REPO_ROOT)
        self.assertFalse(r1.certified)
        self.assertIn("non-canonical", r1.reason)

        # 2. Unsupported Real binder rejected
        bad_ty = json.dumps(
            {
                "assumptions": [],
                "binders": [{"name": "x", "ty": "Real"}],
                "frontend": "tex",
                "goal": {"k": "true"},
                "name": "t",
                "steps": [],
            },
            sort_keys=True,
            separators=(",", ":"),
        )
        r2 = certify_raw_forward_wire_in_lean(bad_ty, REPO_ROOT)
        self.assertFalse(r2.certified)
        self.assertIn("unsupported binder type", r2.reason)

        # 3. Unknown extra top-level key rejected
        extra_key = json.dumps(
            {
                "assumptions": [],
                "binders": [],
                "extra": 1,
                "frontend": "tex",
                "goal": {"k": "true"},
                "name": "t",
                "steps": [],
            },
            sort_keys=True,
            separators=(",", ":"),
        )
        r3 = certify_raw_forward_wire_in_lean(extra_key, REPO_ROOT)
        self.assertFalse(r3.certified)
        self.assertIn("keys mismatch", r3.reason)

    def test_out_of_fragment_preserves_functionality_with_honest_label(self) -> None:
        # Nonlinear polynomial (`**`) is outside the certified forward wire fragment;
        # bridge must fail closed (`applicable=False`) and MorphCompiler must preserve
        # existing kernel-checked functionality under the honest unverified-Python label.
        src = (
            "def sq_sum_fallback(a: Int, b: Int) -> Prop:\n"
            "    h = have((a + b) ** 2 == a ** 2 + 2 * a * b + b ** 2, by='omega')\n"
            "    return h\n"
        )
        receipt = try_verified_forward_translation(src, "python", REPO_ROOT)
        self.assertFalse(receipt.applicable)
        self.assertFalse(receipt.certified)
        self.assertTrue(receipt.reason.startswith("outside_certified_fragment:"))

        # Simple Int arithmetic outside wire fragment (uses `have(..., by='omega')` without `with assume`)
        src_linear = (
            "def add_comm_fallback(a: Int, b: Int) -> Prop:\n"
            "    h = have(a + b == b + a, by='omega')\n"
            "    return h\n"
        )
        res = self.compiler.compile_and_verify(src_linear, proof_frontend="python", verify=True)
        self.assertEqual(res.status, ProofStatus.PROVED)
        self.assertEqual(res.translation_boundary, BOUNDARY_UNVERIFIED_PYTHON)
        self.assertIsNotNone(res.verified_translation_boundary)
        self.assertFalse(res.verified_translation_boundary.applicable)

    def test_direct_raw_source_roundtrip_and_adversarial_rejection(self) -> None:
        import subprocess

        # 1. Verify encodeRawSource >>= parseRawSource roundtrip in Lean across all 4 certified templates
        lean_check = "\n".join(
            [
                "import MorphRawSourceParser",
                "open Morph.RawSource Morph.ForwardWire",
                '#eval (encodeRawSource sampleDecodedPythonScopedImp >>= parseRawSource "python") == some sampleDecodedPythonScopedImp',
                '#eval (encodeRawSource sampleDecodedTexT43AnonSince >>= parseRawSource "tex") == some sampleDecodedTexT43AnonSince',
                '#eval (encodeRawSource sampleDecodedTexAbsNonneg >>= parseRawSource "tex") == some sampleDecodedTexAbsNonneg',
                '#eval (encodeRawSource sampleDecodedDiscourseMP >>= parseRawSource "discourse") == some sampleDecodedDiscourseMP',
            ]
        )
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=str(REPO_ROOT),
            input=lean_check,
            text=True,
            capture_output=True,
            timeout=60,
            check=True,
        )
        lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
        self.assertEqual(lines, ["true", "true", "true", "true"])

        # 2. Direct raw-source adversarial rejections (bypassing any Python prefilter)
        bad_py = "def bad(p: Prop) -> Prop:\n    with assume(p) as hp:\n        return h_missing\n"
        r_py = certify_raw_source_in_lean(bad_py, "python", REPO_ROOT)
        self.assertFalse(r_py.certified)
        self.assertIn("rejected_by_verified_lean_executable", r_py.reason)

        bad_real = (
            "\\begin{theorem}[bad_real]\n"
            "\\forall a, b \\in \\mathbb{R}, |a - b| >= 0\n"
            "\\end{theorem}\n"
            "\\begin{proof}\nHave h: |a - b| >= 0.\nQED.\n\\end{proof}\n"
        )
        r_real = certify_raw_source_in_lean(bad_real, "tex", REPO_ROOT)
        self.assertFalse(r_real.certified)
        self.assertIn("rejected_by_verified_lean_executable", r_real.reason)

        bad_fe = certify_raw_source_in_lean(bad_py, "untrusted_lang", REPO_ROOT)
        self.assertFalse(bad_fe.certified)
        self.assertIn("rejected_by_verified_lean_executable", bad_fe.reason)

    def test_tex_nat_truncated_sub_zero_and_guarded_cancel_verified(self) -> None:
        src_trunc = (
            "\\begin{theorem}[nat_trunc_zero_bridge]\n"
            "\\forall a, b \\in \\mathbb{N}, a \\le b \\to a - b = 0\n"
            "\\end{theorem}\n"
            "\\begin{proof}\n"
            "Since h1, a - b = 0.\n"
            "QED.\n"
            "\\end{proof}\n"
        )
        r1 = self.compiler.compile_and_verify(src_trunc, proof_frontend="tex", verify=True)
        self.assertEqual(r1.status, ProofStatus.PROVED)
        self.assertEqual(r1.translation_boundary, BOUNDARY_VERIFIED_LEAN)
        self.assertIsNotNone(r1.verified_translation_boundary)
        self.assertTrue(r1.verified_translation_boundary.certified)
        self.assertEqual(r1.verified_translation_boundary.theorem_basis, NAT_RAW_THEOREM_BASIS)
        self.assertIsNotNone(r1.axiom_audit)
        self.assertTrue(r1.axiom_audit.clean)

        src_cancel = (
            "\\begin{theorem}[nat_guarded_cancel_bridge]\n"
            "\\forall a, b \\in \\mathbb{N}, b \\le a \\to (a - b) + b = a\n"
            "\\end{theorem}\n"
            "\\begin{proof}\n"
            "Since h1, (a - b) + b = a.\n"
            "QED.\n"
            "\\end{proof}\n"
        )
        r2 = self.compiler.compile_and_verify(src_cancel, proof_frontend="tex", verify=True)
        self.assertEqual(r2.status, ProofStatus.PROVED)
        self.assertEqual(r2.translation_boundary, BOUNDARY_VERIFIED_LEAN)
        self.assertIsNotNone(r2.verified_translation_boundary)
        self.assertTrue(r2.verified_translation_boundary.certified)
        self.assertIsNotNone(r2.axiom_audit)
        self.assertTrue(r2.axiom_audit.clean)

    def test_adversarial_nat_unguarded_sub_cancel_rejected_fail_closed(self) -> None:
        # False in Nat truncated subtraction at a=3, b=5: (3 - 5) + 5 = 5 != 3
        src_false = (
            "\\begin{theorem}[nat_false_cancel_bridge]\n"
            "\\forall a, b \\in \\mathbb{N}, (a - b) + b = a\n"
            "\\end{theorem}\n"
            "\\begin{proof}\n"
            "Have h1: (a - b) + b = a.\n"
            "QED.\n"
            "\\end{proof}\n"
        )
        receipt = certify_raw_nat_source_in_lean(src_false, REPO_ROOT)
        self.assertFalse(receipt.certified)
        self.assertIn("rejected_by_verified_lean_nat_executable", receipt.reason)

        res = self.compiler.compile_and_verify(src_false, proof_frontend="tex", verify=True)
        self.assertEqual(res.status, ProofStatus.OPEN)
        self.assertNotEqual(res.translation_boundary, BOUNDARY_VERIFIED_LEAN)


if __name__ == "__main__":
    unittest.main()
