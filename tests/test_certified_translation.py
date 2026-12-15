""" Certified Translation Validation, Ergonomics, and Research Math Test Suite."""

from __future__ import annotations

import unittest
from pathlib import Path

from tests.regression_suites.research_math_suite import RESEARCH_REGRESSION_CASES
from src.morph.diagnostics import ProofStatus
from src.morph.env_config import discover_mathlib_workspace
from src.morph.pipeline import MorphCompiler

REPO_ROOT = Path(__file__).resolve().parents[1]

_MATHLIB_READY = discover_mathlib_workspace(REPO_ROOT) is not None


class TestCertifiedAndResearch(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.core = MorphCompiler(REPO_ROOT, profile="lean-core")
        cls.ml = MorphCompiler(REPO_ROOT, profile="lean-mathlib")

    def test_certified_translation_validation_with_ge_flip_and_sq(self) -> None:
        tex = r"\forall a, b \in \mathbb{R}, a^2 + b^2 \ge 2ab"
        py = """
def cert_amgm(a: Real, b: Real) -> Prop:
    h1 = have(0 <= (a - b) ** 2)
    h2 = have((a - b) ** 2 == a ** 2 - 2 * a * b + b ** 2)
    h3 = have(2 * a * b <= a ** 2 + b ** 2, using=[h1, h2])
    return h3
"""
        res = self.core.compile_and_verify(py, statement_source=tex, verify=True)
        self.assertEqual(res.status, ProofStatus.PROVED)
        self.assertEqual(res.trust_stages.highest_stage(), "SEMANTICALLY_CERTIFIED")
        self.assertIsNotNone(res.translation_certificate)
        assert res.translation_certificate is not None
        self.assertTrue(res.translation_certificate.supported)
        self.assertIn("relFlipGe", res.translation_certificate.cert_lean)
        self.assertIn("cert_amgm_cert_valid", res.lean_code)
        self.assertIn("cert_amgm_sem_equiv", res.lean_code)
        self.assertIn("cert_amgm_stmt_iff", res.lean_code)
        assert res.statement_check is not None
        self.assertTrue(res.statement_check.equivalence_certified)

    def test_ergonomic_python_quantifiers_and_implication_idioms(self) -> None:
        # 1. `any(x + y == 0 for y in Int)` generator syntax + `return h`
        tex_ex = r"\forall x \in \mathbb{Z}, \exists y \in \mathbb{Z}, x + y = 0"
        py_ex = """
def ergo_exists(x: Int) -> Prop:
    h1 = have(any(x + y == 0 for y in Int), witness=-x)
    return h1
"""
        res1 = self.core.compile_and_verify(py_ex, statement_source=tex_ex, verify=True)
        self.assertEqual(res1.status, ProofStatus.PROVED)
        assert res1.translation_certificate is not None
        self.assertTrue(res1.translation_certificate.supported)

        # 2. `if b != 0:` ergonomic top-level implication + `return h`
        tex_rat = r"\forall a, b \in \mathbb{Q}, b \neq 0 \implies \frac{a}{b} \cdot b = a"
        py_rat = """
def ergo_rat(a: Rat, b: Rat) -> Prop:
    if b != 0:
        h1 = have((a / b) * b == a)
        return h1
"""
        res2 = self.core.compile_and_verify(py_rat, statement_source=tex_rat, verify=True)
        self.assertEqual(res2.status, ProofStatus.PROVED)
        assert res2.translation_certificate is not None
        self.assertTrue(res2.translation_certificate.supported)

    @unittest.skipUnless(_MATHLIB_READY, "prebuilt local Mathlib workspace unavailable")
    def test_research_math_regression_cases_compile(self) -> None:
        for case in RESEARCH_REGRESSION_CASES:
            with self.subTest(case=f"{case.id}: {case.area}"):
                res = self.ml.compile_and_verify(
                    proof_source=case.python_proof,
                    proof_frontend="python",
                    proof_filename=f"research_{case.id}.py",
                    verify=True,
                )
                self.assertEqual(
                    res.status,
                    ProofStatus.PROVED,
                    msg=f"Research regression case {case.id} failed: {[d.to_dict() for d in res.diagnostics]}",
                )
                self.assertEqual(res.trust_stages.highest_stage(), "SEMANTICALLY_CERTIFIED")
                assert res.axiom_audit is not None
                self.assertTrue(res.axiom_audit.clean)


if __name__ == "__main__":
    unittest.main()
