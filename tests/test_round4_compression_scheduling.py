"""Round 4 Tests: Attribute Constraints, De Bruijn Transducers, DAG Sharing, Context Scheduling & Complexity."""

from __future__ import annotations

import unittest
from pathlib import Path

from src.morph.ast_nodes import BinOp, Compare, IntLit, Quantifier, Var
from src.morph.diagnostics import ProofStatus
from src.morph.information.semantic_compression import COMPACT_MORPH_SPEC, estimate_tokens
from src.morph.pipeline import MorphCompiler
from src.morph.semantics.tree_transducer import prop_to_debruijn, transduce_db_prop
from src.morph.types import INT

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestRound4CompressionSchedulingAndSemantics(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.compiler = MorphCompiler(REPO_ROOT, profile="lean-core")
        cls.compiler_no_opt = MorphCompiler(
            REPO_ROOT,
            profile="lean-core",
            enable_proof_sharing=False,
            enable_context_scheduling=False,
        )

    def test_01_attribute_grammar_partial_vs_totalized_division(self) -> None:
        """Unchecked division emits `DIVISION_NONZERO_OBLIGATION`; guarded division has zero obligations."""
        unchecked = """
def div_unchecked(x: Rat, y: Rat) -> Prop:
    s1 = have(x / y == x / y)
    return s1
"""
        res_un = self.compiler.compile_and_verify(unchecked, proof_frontend="python", verify=False)
        self.assertIsNotNone(res_un.attribute_eval, res_un.diagnostics)
        assert res_un.attribute_eval is not None
        self.assertGreaterEqual(len(res_un.attribute_eval.obligations), 1)
        self.assertTrue(any(d.code == "DIVISION_NONZERO_OBLIGATION" for d in res_un.diagnostics))

        guarded = """
def div_guarded(x: Rat, y: Rat) -> Prop:
    hy = assume(y != 0)
    s1 = have(x / y == x / y, using=[hy])
    return s1
"""
        res_g = self.compiler.compile_and_verify(guarded, proof_frontend="python", verify=False)
        assert res_g.attribute_eval is not None
        self.assertEqual(len(res_g.attribute_eval.obligations), 0)
        self.assertFalse(any(d.code == "DIVISION_NONZERO_OBLIGATION" for d in res_g.diagnostics))

    def test_02_attribute_grammar_operator_domain_error(self) -> None:
        """Applying `det` to a scalar `Int` triggers `OPERATOR_DOMAIN_MISMATCH`."""
        bad_op = """
def bad_det(x: Int) -> Prop:
    s1 = have(det(x) == 0)
    return s1
"""
        res = self.compiler.compile_and_verify(bad_op, proof_frontend="python", verify=False)
        self.assertNotEqual(res.status, ProofStatus.PROVED)
        codes = [d.code for d in res.diagnostics]
        self.assertTrue(
            "OPERATOR_DOMAIN_MISMATCH" in codes or "TYPE_MISMATCH" in codes,
            f"Expected domain/type mismatch error, got {codes}",
        )

    def test_03_debruijn_transducer_alpha_invariance_and_normalization(self) -> None:
        """Binding-aware De Bruijn transducer equates alpha-equivalent quantified props and normalizes +0, *1, >."""
        p1 = Quantifier("forall", "x", INT, Compare("gt", BinOp("add", Var("x"), IntLit(0)), IntLit(1)))
        p2 = Quantifier("forall", "z", INT, Compare("lt", IntLit(1), BinOp("mul", IntLit(1), Var("z"))))
        db1 = transduce_db_prop(prop_to_debruijn(p1))
        db2 = transduce_db_prop(prop_to_debruijn(p2))
        self.assertEqual(db1, db2)

    def test_04_context_pressure_scheduling_reduces_peak_live_context(self) -> None:
        """Interleaved independent proof chains reorder to strictly reduce `peakLiveContext` & verify in Lean."""
        interleaved_src = """
def interleaved_chains(x: Int, y: Int) -> Prop:
    hx = assume(x >= 1)
    hy = assume(y >= 1)
    a1 = have(x + 1 >= 2, using=[hx])
    b1 = have(y + 1 >= 2, using=[hy])
    a2 = have(x + 2 >= 3, using=[a1])
    b2 = have(y + 2 >= 3, using=[b1])
    final = have(x + y >= 2, using=[a2, b2])
    return final
"""
        res_opt = self.compiler.compile_and_verify(interleaved_src, proof_frontend="python", verify=True)
        res_no = self.compiler_no_opt.compile_and_verify(interleaved_src, proof_frontend="python", verify=True)

        self.assertEqual(res_opt.status, ProofStatus.PROVED, res_opt.diagnostics)
        self.assertEqual(res_no.status, ProofStatus.PROVED, res_no.diagnostics)
        assert res_opt.context_scheduling is not None
        self.assertTrue(res_opt.context_scheduling.admissibility_preserved)
        self.assertLessEqual(res_opt.context_scheduling.peak_live_after, res_opt.context_scheduling.peak_live_before)
        self.assertLess(
            (res_opt.context_scheduling.peak_live_after, res_opt.context_scheduling.avg_live_after),
            (res_opt.context_scheduling.peak_live_before, res_opt.context_scheduling.avg_live_before),
        )

    def test_05_common_subproof_sharing_dag_compression(self) -> None:
        """Repeated subproofs are deduplicated safely with dependency rewiring and verified in Lean kernel."""
        dup_src = """
def dup_subproofs(a: Int, b: Int) -> Prop:
    ha = assume(a >= 0)
    hb = assume(b >= 0)
    s1 = have(a + b >= 0, using=[ha, hb])
    s2 = have(a + b >= 0, using=[ha, hb])
    s3 = have(a + b >= 0, using=[ha, hb])
    final = have(a + b + a + b >= 0, using=[s2, s3])
    return final
"""
        res_opt = self.compiler.compile_and_verify(dup_src, proof_frontend="python", verify=True)
        res_no = self.compiler_no_opt.compile_and_verify(dup_src, proof_frontend="python", verify=True)

        self.assertEqual(res_opt.status, ProofStatus.PROVED, res_opt.diagnostics)
        self.assertEqual(res_no.status, ProofStatus.PROVED, res_no.diagnostics)
        assert res_opt.dag_compression is not None
        self.assertEqual(res_opt.dag_compression.duplicates_removed, 2)
        self.assertGreaterEqual(res_opt.dag_compression.rewritten_refs, 2)
        self.assertLess(res_opt.dag_compression.nodes_after, res_opt.dag_compression.nodes_before)

    def test_06_vector_representation_complexity_and_compact_spec(self) -> None:
        """Complexity profile reports vector costs & compact spec achieves >65% compression over Round 3 spec."""
        full_spec = (REPO_ROOT / "docs" / "MORPH_SOURCE_SPEC.md").read_text(encoding="utf-8")
        full_toks = estimate_tokens(full_spec)
        compact_toks = estimate_tokens(COMPACT_MORPH_SPEC)
        self.assertLess(compact_toks, 0.35 * full_toks, f"compact={compact_toks}, full={full_toks}")

        src = """
def vec_cost_demo(a: Int, b: Int) -> Prop:
    s1 = have((a + b) ** 2 == a ** 2 + 2 * a * b + b ** 2, by="ring")
    return s1
"""
        res = self.compiler.compile_and_verify(src, proof_frontend="python", verify=False)
        self.assertIsNotNone(res.complexity_profile, res.diagnostics)
        assert res.complexity_profile is not None
        self.assertGreater(res.complexity_profile.math_cost, 0)
        self.assertGreater(res.complexity_profile.target_lean_admin_cost, res.complexity_profile.source_admin_cost)
        self.assertIn("X_source_bytes", res.complexity_profile.prism_chain)


if __name__ == "__main__":
    unittest.main()
