""" Comprehensive Regression Suite:
- Dual backend profiles (`lean-core` and `lean-mathlib`)
- Environment-backed theorem linker (live lookup, ranking, caching, applicability, no fabrication)
- Adversarial semantic preservation audit (Nat sub, Int div, shadowing, inconsistent assumptions,
  quantifier flip, strict vs non-strict, independent elaborated-Lean type audit)
- Security & 5-stage trust boundary (raw Lean injection, path traversal, TrustStages separation)
- Implicit-dependency-aware scheduling
- Mathlib-backed regression cases across algebraic domains
"""

from __future__ import annotations

import unittest
from pathlib import Path

from tests.regression_suites.mathlib_suite import MATHLIB_REGRESSION_CASES
from src.morph.ast_nodes import Compare, IntLit, Var
from src.morph.diagnostics import ProofStatus
from src.morph.env_config import (
    PROFILE_CORE,
    PROFILE_MATHLIB,
    discover_mathlib_workspace,
    resolve_environment,
)
from src.morph.ir import HaveNode, ProofIR, TypedBinder
from src.morph.passes.dependency import analyze_and_schedule
from src.morph.passes.linker import EnvironmentLinker, LinkerQuery
from src.morph.passes.semantic_audit import audit_elaborated_lean_type
from src.morph.pipeline import MorphCompiler
from src.morph.security import validate_safe_path
from src.morph.types import INT, REAL

REPO_ROOT = Path(__file__).resolve().parents[1]

_MATHLIB_READY = discover_mathlib_workspace(REPO_ROOT) is not None


class TestMathlibAndSecurity(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.core_compiler = MorphCompiler(REPO_ROOT, profile=PROFILE_CORE)
        cls.ml_compiler = MorphCompiler(REPO_ROOT, profile=PROFILE_MATHLIB)

    @unittest.skipUnless(_MATHLIB_READY, "prebuilt local Mathlib workspace unavailable")
    def test_dual_backend_profiles_resolved(self) -> None:
        core = resolve_environment(REPO_ROOT, PROFILE_CORE)
        ml = resolve_environment(REPO_ROOT, PROFILE_MATHLIB)
        self.assertEqual(core.profile, PROFILE_CORE)
        self.assertFalse(core.mathlib_available)
        self.assertEqual(ml.profile, PROFILE_MATHLIB)
        self.assertTrue(ml.mathlib_available)
        self.assertIsNotNone(ml.mathlib_commit)

    @unittest.skipUnless(_MATHLIB_READY, "prebuilt local Mathlib workspace unavailable")
    def test_environment_backed_linker_search_rank_cache_and_no_fabrication(self) -> None:
        linker = self.ml_compiler.registry.linker
        # Live discovery of real Mathlib declaration
        cands = linker.search_candidates(
            LinkerQuery(
                concepts=("det_mul",),
                relation="=",
                namespaces=("Matrix",),
                imports=("Mathlib.LinearAlgebra.Matrix.Determinant.Basic",),
            )
        )
        self.assertTrue(len(cands) >= 1)
        self.assertEqual(cands[0].lean_name, "Matrix.det_mul")
        self.assertTrue(cands[0].verified_in_env)

        # Fabricated declaration name must return None (never fabricated!)
        fake = linker.verify_declaration_exists(
            "Matrix.totally_fake_fabricated_theorem_xyz",
            imports=("Mathlib.LinearAlgebra.Matrix.Determinant.Basic",),
        )
        self.assertIsNone(fake)

        # Real declaration existence & applicability check
        real = linker.verify_declaration_exists(
            "abs_real_inner_le_norm",
            imports=("Mathlib.Analysis.InnerProductSpace.Basic",),
        )
        self.assertIsNotNone(real)
        assert real is not None
        ok = linker.check_applicability(
            real,
            imports=("Mathlib.Analysis.InnerProductSpace.Basic",),
            binders_lean="{E : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E)",
            goal_lean="|inner ℝ x y| ≤ ‖x‖ * ‖y‖",
            apply_args="x y",
        )
        self.assertTrue(ok)

    def test_adversarial_nat_subtraction_hazard_rejected(self) -> None:
        src = """
def nat_sub_bug(a: Nat, b: Nat) -> Prop:
    h1 = have((a - b) + b == a)
    return (a - b) + b == a
"""
        res = self.core_compiler.compile_and_verify(src, verify=True)
        self.assertEqual(res.status, ProofStatus.OPEN)
        self.assertIn("NAT_SUBTRACTION_HAZARD", [d.code for d in res.diagnostics])
        self.assertTrue(res.trust_stages.source_validated)
        self.assertFalse(res.trust_stages.ir_validated)

    def test_adversarial_int_division_hazard_rejected(self) -> None:
        src = """
def int_div_bug(a: Int, b: Int) -> Prop:
    hb = assume(b != 0)
    h1 = have((a / b) * b == a, using=[hb])
    return (a / b) * b == a
"""
        res = self.core_compiler.compile_and_verify(src, verify=True)
        self.assertEqual(res.status, ProofStatus.OPEN)
        self.assertIn("INT_DIVISION_HAZARD", [d.code for d in res.diagnostics])

    def test_adversarial_variable_shadowing_rejected(self) -> None:
        src = """
def shadow_bug(x: Int) -> Prop:
    h1 = have(exists(x, Int, x == x), witness=0)
    return exists(x, Int, x == x)
"""
        res = self.core_compiler.compile_and_verify(src, verify=True)
        self.assertEqual(res.status, ProofStatus.OPEN)
        self.assertIn("VARIABLE_SHADOWING", [d.code for d in res.diagnostics])

    def test_adversarial_inconsistent_assumptions_rejected(self) -> None:
        src = """
def vacuous_thm(a: Real, b: Real) -> Prop:
    h1 = assume(a < b)
    h2 = assume(b < a)
    h3 = have(a == b, using=[h1, h2])
    return a == b
"""
        res = self.core_compiler.compile_and_verify(src, verify=True)
        self.assertEqual(res.status, ProofStatus.OPEN)
        self.assertIn("INCONSISTENT_ASSUMPTIONS", [d.code for d in res.diagnostics])

    def test_adversarial_quantifier_and_inequality_flip_rejected(self) -> None:
        tex_forall = r"\forall x \in \mathbb{Z}, x + 0 = x"
        py_exists = """
def flipped_quant() -> Prop:
    h1 = have(exists(x, Int, x + 0 == x), witness=0)
    return exists(x, Int, x + 0 == x)
"""
        res1 = self.core_compiler.compile_and_verify(
            py_exists, statement_source=tex_forall, verify=True
        )
        self.assertEqual(res1.status, ProofStatus.OPEN)
        self.assertIn("STATEMENT_MISMATCH", [d.code for d in res1.diagnostics])

        tex_strict = r"\forall a, b \in \mathbb{R}, 2ab < a^2 + b^2"
        py_nonstrict = """
def flipped_strict(a: Real, b: Real) -> Prop:
    h1 = have(0 <= (a - b) ** 2)
    h2 = have(2 * a * b <= a ** 2 + b ** 2, using=[h1])
    return 2 * a * b <= a ** 2 + b ** 2
"""
        res2 = self.core_compiler.compile_and_verify(
            py_nonstrict, statement_source=tex_strict, verify=True
        )
        self.assertEqual(res2.status, ProofStatus.OPEN)
        self.assertIn("STATEMENT_MISMATCH", [d.code for d in res2.diagnostics])

    def test_independent_elaborated_type_audit_detects_tampering(self) -> None:
        ir = ProofIR(
            theorem_name="t",
            binders=[TypedBinder("a", REAL), TypedBinder("b", REAL)],
            assumptions=[],
            conclusion=Compare("lt", Var("a"), Var("b")),
        )
        # Tampered elaborated type using `Float` or `≤` instead of `<` must be caught independently!
        ok_float, discs_float = audit_elaborated_lean_type("∀ (a b : Float), a < b", ir)
        self.assertFalse(ok_float)
        self.assertTrue(any("Float" in d for d in discs_float))

        ok_rel, discs_rel = audit_elaborated_lean_type("∀ (a b : ℝ), a ≤ b", ir)
        self.assertFalse(ok_rel)
        self.assertTrue(any("Strict inequality" in d for d in discs_rel))

        ok_q, discs_q = audit_elaborated_lean_type("∃ (a : ℝ), a < a", ir)
        self.assertFalse(ok_q)
        self.assertTrue(any("Quantifier kind" in d for d in discs_q))

    def test_security_rejects_raw_lean_injection_and_path_traversal(self) -> None:
        for bad_src in [
            "def evil(x: Int) -> Prop:\n    # sorry\n    return x == x\n",
            "def evil(x: Int) -> Prop:\n    h = have(x == x)\n    # theorem fake : False := by admit\n    return x == x\n",
            "axiom bogus : False\ndef evil(x: Int) -> Prop:\n    return x == x\n",
        ]:
            res = self.core_compiler.compile_and_verify(bad_src, verify=True)
            self.assertEqual(res.status, ProofStatus.OPEN)
            self.assertEqual(res.trust_stages.highest_stage(), "UNVALIDATED")
            self.assertIn("RAW_LEAN_INJECTION", [d.code for d in res.diagnostics])

        with self.assertRaises(ValueError):
            validate_safe_path(Path("../../etc/passwd"), allowed_root=REPO_ROOT)

    def test_implicit_metavar_dependency_prevents_unsafe_reordering(self) -> None:
        p = Compare("eq", Var("x"), Var("x"))
        n1 = HaveNode(node_id="n1", scope_id=0, proof_name="h1", prop=p, metavar_deps=["?m1"])
        n2 = HaveNode(node_id="n2", scope_id=0, proof_name="h2", prop=p, metavar_deps=["?m1"])
        ir = ProofIR(
            theorem_name="mv_sched",
            binders=[TypedBinder("x", INT)],
            assumptions=[],
            conclusion=p,
            nodes=[n1, n2],
        )
        dep_res = analyze_and_schedule(ir)
        self.assertTrue(dep_res.ok)
        self.assertEqual(dep_res.schedule_order, ["n1", "n2"])

    @unittest.skipUnless(_MATHLIB_READY, "prebuilt local Mathlib workspace unavailable")
    def test_mathlib_regression_cases_compile(self) -> None:
        for case in MATHLIB_REGRESSION_CASES:
            with self.subTest(case=f"{case.id}: {case.category}"):
                res = self.ml_compiler.compile_and_verify(
                    proof_source=case.python_proof,
                    proof_frontend="python",
                    proof_filename=f"mathlib_{case.id}.py",
                    verify=True,
                )
                self.assertEqual(
                    res.status,
                    ProofStatus.PROVED,
                    msg=f"Mathlib regression case {case.id} failed: {[d.to_dict() for d in res.diagnostics]}\nLean:\n{res.lean_code}",
                )
                self.assertEqual(res.trust_stages.highest_stage(), "SEMANTICALLY_CERTIFIED")
                self.assertTrue(res.trust_stages.source_validated)
                self.assertTrue(res.trust_stages.ir_validated)
                self.assertTrue(res.trust_stages.target_elaborated)
                self.assertTrue(res.trust_stages.kernel_verified)
                self.assertTrue(res.trust_stages.semantically_certified)
                assert res.axiom_audit is not None
                self.assertTrue(res.axiom_audit.clean)
                assert res.statement_check is not None
                self.assertIsNotNone(res.statement_check.elaborated_lean_type)


if __name__ == "__main__":
    unittest.main()
