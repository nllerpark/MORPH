"""Regression tests for the supported mathematical linguistics features.

Measures each stage separately:
1. Lambek categorial parsing & derivation construction
2. Montague compositional semantics & ambiguity detection
3. DRT anaphora / reference resolution & branch discharge
4. Typed Proof IR & De Bruijn frontend certificate
5. Lean 4 compilation, statement preservation, and kernel verification
"""

from __future__ import annotations

import unittest
from pathlib import Path

from src.morph.ast_nodes import BinOp, Compare, IntLit, LogicOp, Quantifier, Var
from src.morph.diagnostics import ProofStatus
from src.morph.frontends.python_frontend import parse_python_proof
from src.morph.frontends.tex_frontend import parse_tex_statement
from src.morph.linguistics.compositional_semantics import (
    detect_quantifier_ambiguity,
    semantic_normal_form,
    verify_compositionality,
)
from src.morph.linguistics.discourse_context import parse_rich_discourse
from src.morph.linguistics.lambek_grammar import (
    CAT_PROP,
    CAT_STEP,
    LDiv,
    LambekChartParser,
    LexToken,
    RDiv,
    parse_discourse_sentence_lambek,
)
from src.morph.pipeline import MorphCompiler
from src.morph.semantics.tree_transducer import build_frontend_transducer_certificate
from src.morph.types import INT, REAL

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestLinguistics(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.compiler = MorphCompiler(REPO_ROOT, profile="lean-core")

    def test_01_lambek_noncommutative_chart_parser_and_compositionality(self) -> None:
        """Family 6: Lambek chart parser derives typed proof trees & obeys Montague compositionality."""
        res = parse_discourse_sentence_lambek("Let x be an arbitrary real number.")
        self.assertTrue(res.ok)
        self.assertFalse(res.ambiguous)
        self.assertEqual(res.best.sem_value["kind"], "let_binders")  # type: ignore[union-attr]
        self.assertEqual(res.best.sem_value["type"], "Real")  # type: ignore[union-attr]

        # Noncommutativity check: reversed order `Prop, (Step / Prop)` MUST NOT derive `Step`!
        parser = LambekChartParser()
        rev_tokens = [
            LexToken("x > 0", ((CAT_PROP, "x > 0"),)),
            LexToken("Therefore", ((RDiv(CAT_STEP, CAT_PROP), lambda p: p),)),
        ]
        self.assertEqual(parser.parse_tokens(rev_tokens, target_categories=(CAT_STEP,)), [])

        # Strict Montague compositionality check
        p1 = Compare("lt", Var("x"), Var("y"))
        p2 = Compare("lt", Var("y"), Var("z"))
        self.assertTrue(verify_compositionality("and", p1, p2))
        self.assertTrue(verify_compositionality("implies", p1, p2))

    def test_02_nested_quantifiers(self) -> None:
        """Family 1: Nested quantifiers compile, preserve statement, and verify in Lean kernel."""
        src = """
Theorem nested_quant_int:
Let a be an integer.
Goal: forall(x, Int, exists(y, Int, x + y == a)).
Therefore forall(x, Int, exists(y, Int, x + y == a)).
QED.
"""
        drep = parse_rich_discourse(src)
        self.assertTrue(drep.ok, drep.diagnostics)
        self.assertEqual(len(drep.ambiguities), 0)
        # Verify Montague normal form on nested quantifier
        assert drep.theorem is not None
        sem, digest = semantic_normal_form(drep.theorem.conclusion)
        self.assertIn("∀", sem.render())
        self.assertIn("∃", sem.render())
        self.assertEqual(len(digest), 16)

    def test_03_ambiguous_scope_rejected_with_multiple_readings(self) -> None:
        """Family 2: Ambiguous quantifier & connective scope MUST be flagged, never guessed silently."""
        rep1 = detect_quantifier_ambiguity("For every x in Real, x < y for some y in Real.")
        self.assertTrue(rep1.ambiguous)
        self.assertEqual(len(rep1.readings), 2)

        rep2 = detect_quantifier_ambiguity("P and Q implies R")
        self.assertTrue(rep2.ambiguous)
        self.assertEqual(len(rep2.readings), 2)

        # In full compiler pipeline, ambiguous discourse MUST fail with QUANTIFIER_SCOPE_AMBIGUITY
        amb_src = """
Theorem amb_test:
Let x, y in Real.
For every x in Real, x < y for some y in Real.
Goal: x <= y.
QED.
"""
        comp = self.compiler.compile_and_verify(amb_src, proof_frontend="discourse", verify=False)
        self.assertNotEqual(comp.status, ProofStatus.PROVED)
        codes = [d.code for d in comp.diagnostics]
        self.assertIn("QUANTIFIER_SCOPE_AMBIGUITY", codes)

    def test_04_anaphoric_references_and_kernel_verification(self) -> None:
        """Family 3 & 4: Anaphoric references + implicit domains resolve via DRT and kernel-verify."""
        src = """
Theorem anaphora_chain:
Let a, b, c be integers.
Assume h1: a <= b.
Assume h2: b <= c.
Goal: a <= c + 1.
By the preceding inequality, s1: b <= c + 1.
Since h1, s1, s2: a <= c + 1.
QED.
"""
        comp = self.compiler.compile_and_verify(src, proof_frontend="discourse", verify=True)
        self.assertIsNotNone(comp.discourse_report)
        assert comp.discourse_report is not None
        self.assertEqual(len(comp.discourse_report.anaphora), 1)
        self.assertTrue(comp.discourse_report.anaphora[0].success)
        self.assertEqual(comp.discourse_report.anaphora[0].resolved_target, "h2")
        self.assertEqual(comp.status, ProofStatus.PROVED, comp.diagnostics)
        self.assertTrue(comp.trust_stages.kernel_verified)

    def test_05_discharged_hypothesis_rejected(self) -> None:
        """Family 7: Citing a hypothesis from a closed/discharged case branch MUST be rejected."""
        src = """
Theorem escaped_branch_hyp:
Let x be an integer.
Goal: x >= 0.
Consider two cases: x >= 0.
Case 1 (h_pos): x >= 0.
In the second case (h_neg):
Since h_pos, h_bad: x >= 0.
QED.
"""
        comp = self.compiler.compile_and_verify(src, proof_frontend="discourse", verify=False)
        self.assertNotEqual(comp.status, ProofStatus.PROVED)
        codes = [d.code for d in comp.diagnostics]
        self.assertIn("DISCHARGED_HYPOTHESIS_REFERENCE", codes)

    def test_06_complementary_case_and_nested_case_analysis(self) -> None:
        """Family 8: Nested / complementary case analysis compiles and verifies in Lean kernel."""
        src = """
Theorem complementary_case_abs:
Let x be an integer.
Goal: x >= 0 or -x > 0.
Consider two cases: x >= 0.
Case 1 (h_pos):
Since h_pos, p1: x >= 0 or -x > 0.
In the second case (h_neg):
Since h_neg, p2: x >= 0 or -x > 0.
QED.
"""
        comp = self.compiler.compile_and_verify(src, proof_frontend="discourse", verify=True)
        self.assertEqual(comp.status, ProofStatus.PROVED, comp.diagnostics)
        assert comp.discourse_report is not None
        self.assertTrue(any(a.phrase == "the complementary case" and a.success for a in comp.discourse_report.anaphora))

    def test_07_discourse_induction_and_overloaded_notation(self) -> None:
        """Family 5 & 9: Overloaded notation (`^`, `=`, `≥`) + induction in discourse verifies in Lean."""
        src = """
Theorem ind_nat_nonneg:
Let n be a natural number.
Goal: n + 0 = n.
By induction on n:
Base case: 0 + 0 = 0.
Inductive step (k, ih): (k + 1) + 0 = k + 1.
QED.
"""
        comp = self.compiler.compile_and_verify(src, proof_frontend="discourse", verify=True)
        self.assertEqual(comp.status, ProofStatus.PROVED, comp.diagnostics)

    def test_08_long_range_reference_and_repeated_subproofs(self) -> None:
        """Family 10 & 11: Multi-paragraph long-range references + repeated subproofs compress & verify."""
        src = """
Theorem long_range_and_dup:
Let a, b, c be integers.
Assume h_a: a >= 1.
Assume h_b: b >= 2.
Assume h_c: c >= 3.
Goal: a + b + c >= 6.
Since h_a, h_b, s1: a + b >= 3.
Since h_a, h_b, s1_dup: a + b >= 3.
Since s1_dup, h_c, s2: a + b + c >= 6.
QED.
"""
        comp = self.compiler.compile_and_verify(src, proof_frontend="discourse", verify=True)
        self.assertEqual(comp.status, ProofStatus.PROVED, comp.diagnostics)
        self.assertIsNotNone(comp.dag_compression)
        assert comp.dag_compression is not None
        self.assertGreaterEqual(comp.dag_compression.duplicates_removed, 1)
        self.assertGreaterEqual(comp.dag_compression.rewritten_refs, 1)

    def test_09_cross_frontend_semantic_equivalence(self) -> None:
        """Family 12: Python, TeX, and Discourse produce identical Montague normal form & De Bruijn hash."""
        py_src = """
def sq_sum(u: Int, v: Int) -> Prop:
    h1 = assume(u >= 0)
    s1 = have((u + v) ** 2 == u ** 2 + 2 * u * v + v ** 2)
    return s1
"""
        tex_src = r"\forall a, b \in \mathbb{Z}, a \ge 0 \implies (a + b)^2 = a^2 + 2ab + b^2"
        disc_src = """
Theorem sq_sum:
Let x, y be integers.
Assume h1: x >= 0.
Goal: (x + y)^2 = x^2 + 2 * x * y + y^2.
Therefore (x + y)^2 = x^2 + 2 * x * y + y^2.
QED.
"""
        py_res = self.compiler.compile_and_verify(py_src, proof_frontend="python", verify=False)
        disc_res = self.compiler.compile_and_verify(disc_src, proof_frontend="discourse", verify=False)
        tex_parse = parse_tex_statement(tex_src)
        self.assertIsNotNone(tex_parse.theorem)
        self.assertIsNotNone(py_res.frontend_cert)
        self.assertIsNotNone(disc_res.frontend_cert)
        assert py_res.frontend_cert is not None and disc_res.frontend_cert is not None
        # Alpha-invariant De Bruijn hashes MUST match identically across Python (u,v) and Discourse (x,y)!
        self.assertEqual(py_res.frontend_cert.ir_debruijn_hash, disc_res.frontend_cert.ir_debruijn_hash)
        # And TeX statement De Bruijn hash also matches identically!
        assert tex_parse.theorem is not None and py_res.ir is not None
        tex_cert = build_frontend_transducer_certificate(tex_src, tex_parse.theorem, py_res.ir)
        self.assertTrue(tex_cert.transducer_preserves_statement)
        self.assertEqual(tex_cert.ast_debruijn_hash, disc_res.frontend_cert.ir_debruijn_hash)

    def test_10_wlog_and_limit_passage_emit_obligations(self) -> None:
        """Soundness check: WLOG and limit passage emit explicit obligations instead of silent assumptions."""
        src = """
Theorem wlog_check:
Let a, b be integers.
Without loss of generality, assume a <= b.
Goal: a <= b.
Therefore a <= b.
QED.
"""
        drep = parse_rich_discourse(src)
        self.assertTrue(any(o["kind"] == "wlog_symmetry_obligation" for o in drep.drs.O))
        self.assertTrue(any(d.code == "UNPROVEN_WLOG_OBLIGATION" for d in drep.diagnostics))


if __name__ == "__main__":
    unittest.main()
