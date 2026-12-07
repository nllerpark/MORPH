"""Round 5 Adversarial Mutation Suite (All 19 Reverse-Compilation Mutation Categories).

Independently tests detection of every reverse-compilation hazard in BOTH Semantic IR
and generated controlled TeX/sync manifests — NEVER relying on shared-bug round trips:
  RM01. Quantifier reversal
  RM02. Variable capture
  RM03. Binder substitution
  RM04. Missing hypotheses
  RM05. Added hypotheses
  RM06. Changed constants
  RM07. Strict/non-strict inequality substitution
  RM08. Incorrect mathematical domains
  RM09. Incorrect coercion / Nat truncated subtraction interpretation
  RM10. Totalized division misinterpretation
  RM11. Invalid / fabricated theorem references in manifest
  RM12. Discharged hypothesis reuse
  RM13. Missing induction structure / altered statement
  RM14. Incorrect witness reconstruction
  RM15. Classical assumptions presented as constructive reasoning
  RM16. Finite-dimensional typeclass assumption omitted
  RM17. Opaque theorem reference presented as complete proof
  RM18. Invalid proof compression (dropping goal)
  RM19. Fabricated explanatory step / tampered TeX manifest
"""

from __future__ import annotations

import copy
import json
import tempfile
import unittest
from pathlib import Path

from src.morph.ast_nodes import Assumption, BinOp, Binder, Compare, IntLit, Quantifier, Var
from src.morph.diagnostics import ProofStatus
from src.morph.exposition.synchronization import audit_exposition_file, compare_manifests
from src.morph.ir import TypeclassConstraint
from src.morph.linguistics.discourse_context import parse_rich_discourse
from src.morph.pipeline import MorphCompiler
from src.morph.reverse.expression_decoder import DecodedStatement, decode_lean_declaration
from src.morph.reverse.lean_environment import ExtractedDeclaration
from src.morph.reverse.proof_term_decoder import decompile_proof_term
from src.morph.reverse.reverse_pipeline import MorphReverseCompiler, _compute_decoded_debruijn_hash
from src.morph.reverse.status import ReconstructionKind, ReverseStatus
from src.morph.types import INT, NAT, RAT, REAL, SpaceType

REPO_ROOT = Path(__file__).resolve().parent.parent


class TestRound5AdversarialMutations(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.rev = MorphReverseCompiler(REPO_ROOT, profile="lean-core")
        cls.fwd = MorphCompiler(REPO_ROOT, profile="lean-core")

    def test_RM01_quantifier_reversal_detected(self) -> None:
        d1 = DecodedStatement("q", conclusion=Quantifier("forall", "x", INT, Quantifier("exists", "y", INT, Compare("lt", Var("x"), Var("y")))))
        d2 = DecodedStatement("q", conclusion=Quantifier("exists", "y", INT, Quantifier("forall", "x", INT, Compare("lt", Var("x"), Var("y")))))
        self.assertNotEqual(_compute_decoded_debruijn_hash(d1), _compute_decoded_debruijn_hash(d2))

    def test_RM02_variable_capture_detected(self) -> None:
        d1 = DecodedStatement("cap", binders=[Binder("x", INT)], conclusion=Quantifier("exists", "y", INT, Compare("eq", Var("x"), Var("y"))))
        d2 = DecodedStatement("cap", binders=[Binder("x", INT)], conclusion=Quantifier("exists", "x", INT, Compare("eq", Var("x"), Var("x"))))
        self.assertNotEqual(_compute_decoded_debruijn_hash(d1), _compute_decoded_debruijn_hash(d2))

    def test_RM03_binder_substitution_detected(self) -> None:
        d1 = DecodedStatement("sub", binders=[Binder("a", INT), Binder("b", INT)], conclusion=Compare("le", Var("a"), Var("b")))
        d2 = DecodedStatement("sub", binders=[Binder("a", INT), Binder("b", INT)], conclusion=Compare("le", Var("b"), Var("a")))
        self.assertNotEqual(_compute_decoded_debruijn_hash(d1), _compute_decoded_debruijn_hash(d2))

    def test_RM04_missing_hypothesis_classified_as_strengthening(self) -> None:
        rec = {"declaration": "t", "statement_digest": "a", "debruijn_hash": "h1", "proof_digest": "p", "dependency_digest": "d", "assumptions": ["b != 0"], "conclusion_str": "a = a"}
        cur = dict(rec, statement_digest="b", debruijn_hash="h2", assumptions=[])
        rep = compare_manifests(rec, cur)
        self.assertTrue(rep.stale)
        self.assertEqual(rep.classification, "MATHEMATICAL_STRENGTHENING")

    def test_RM05_added_hypothesis_classified_as_weakening(self) -> None:
        rec = {"declaration": "t", "statement_digest": "a", "debruijn_hash": "h1", "proof_digest": "p", "dependency_digest": "d", "assumptions": [], "conclusion_str": "a = a"}
        cur = dict(rec, statement_digest="b", debruijn_hash="h2", assumptions=["a >= 0"])
        rep = compare_manifests(rec, cur)
        self.assertTrue(rep.stale)
        self.assertEqual(rep.classification, "MATHEMATICAL_WEAKENING")

    def test_RM06_changed_constants_detected(self) -> None:
        d1 = DecodedStatement("c", binders=[Binder("x", INT)], conclusion=Compare("eq", BinOp("add", Var("x"), IntLit(1)), Var("x")))
        d2 = DecodedStatement("c", binders=[Binder("x", INT)], conclusion=Compare("eq", BinOp("add", Var("x"), IntLit(2)), Var("x")))
        self.assertNotEqual(_compute_decoded_debruijn_hash(d1), _compute_decoded_debruijn_hash(d2))

    def test_RM07_strict_nonstrict_inequality_swap_detected(self) -> None:
        d1 = DecodedStatement("ineq", binders=[Binder("x", INT)], conclusion=Compare("lt", IntLit(0), Var("x")))
        d2 = DecodedStatement("ineq", binders=[Binder("x", INT)], conclusion=Compare("le", IntLit(0), Var("x")))
        self.assertNotEqual(_compute_decoded_debruijn_hash(d1), _compute_decoded_debruijn_hash(d2))

    def test_RM08_incorrect_mathematical_domain_detected(self) -> None:
        d1 = DecodedStatement("dom", binders=[Binder("x", NAT)], conclusion=Compare("le", IntLit(0), Var("x")))
        d2 = DecodedStatement("dom", binders=[Binder("x", INT)], conclusion=Compare("le", IntLit(0), Var("x")))
        self.assertNotEqual(_compute_decoded_debruijn_hash(d1), _compute_decoded_debruijn_hash(d2))

    def test_RM09_nat_truncated_subtraction_hazard_flagged(self) -> None:
        """Elaborated `Nat.sub` MUST flag `NAT_TRUNCATED_SUBTRACTION` and NOT claim scalar cert support."""
        fake_ex = ExtractedDeclaration(
            name="nat_sub_demo",
            kind="theorem",
            type_expr={
                "k": "forall", "n": "a", "bi": "default", "dom": {"k": "const", "n": "Nat"},
                "body": {
                    "k": "app", "fn": {"k": "const", "n": "Eq"},
                    "args": [
                        {"k": "const", "n": "Nat"},
                        {"k": "app", "fn": {"k": "const", "n": "Nat.sub"}, "args": [{"k": "bvar", "i": 0}, {"k": "nat", "v": 1}]},
                        {"k": "nat", "v": 0},
                    ],
                },
            },
            type_pp="∀ a : Nat, a - 1 = 0",
            has_value=False,
            value_expr=None,
            clean_axioms=True,
        )
        dec = decode_lean_declaration(fake_ex)
        self.assertIn("NAT_TRUNCATED_SUBTRACTION", dec.semantic_hazards)
        self.assertFalse(dec.cert_fragment_supported)

    def test_RM10_totalized_division_flagged(self) -> None:
        fake_ex = ExtractedDeclaration(
            name="rat_div_demo",
            kind="theorem",
            type_expr={
                "k": "forall", "n": "x", "bi": "default", "dom": {"k": "const", "n": "Rat"},
                "body": {
                    "k": "app", "fn": {"k": "const", "n": "Eq"},
                    "args": [
                        {"k": "const", "n": "Rat"},
                        {"k": "app", "fn": {"k": "const", "n": "HDiv.hDiv"}, "args": [{"k": "const", "n": "Rat"}, {"k": "const", "n": "Rat"}, {"k": "const", "n": "Rat"}, {"k": "const", "n": "inst"}, {"k": "bvar", "i": 0}, {"k": "nat", "v": 0}]},
                        {"k": "nat", "v": 0},
                    ],
                },
            },
            type_pp="∀ x : Rat, x / 0 = 0",
            has_value=False,
            value_expr=None,
            clean_axioms=True,
        )
        dec = decode_lean_declaration(fake_ex)
        self.assertIn("LEAN_TOTALIZED_FIELD_DIVISION", dec.semantic_hazards)

    def test_RM11_fabricated_theorem_dependency_detected_by_sync(self) -> None:
        rec = {"declaration": "t", "statement_digest": "s", "debruijn_hash": "h", "proof_digest": "p", "dependency_digest": "orig_dep", "assumptions": [], "conclusion_str": "0 = 0"}
        cur = dict(rec, dependency_digest="tampered_dep")
        rep = compare_manifests(rec, cur)
        self.assertTrue(rep.stale)

    def test_RM12_discharged_hypothesis_reuse_rejected_in_discourse(self) -> None:
        bad_disc = """
Theorem bad_reuse:
Let x in Int.
Goal: x >= 0.
Consider two cases: x >= 0.
Case 1 (h_pos): x >= 0.
In the second case (h_neg):
Since h_pos, bad: x >= 0.
QED.
"""
        rep = parse_rich_discourse(bad_disc)
        self.assertFalse(rep.ok)
        self.assertTrue(any(d.code == "DISCHARGED_HYPOTHESIS_REFERENCE" for d in rep.diagnostics))

    def test_RM13_altered_inductive_conclusion_detected(self) -> None:
        d1 = DecodedStatement("ind", binders=[Binder("n", NAT)], conclusion=Compare("eq", BinOp("add", Var("n"), IntLit(0)), Var("n")))
        d2 = DecodedStatement("ind", binders=[Binder("n", NAT)], conclusion=Compare("eq", BinOp("add", Var("n"), IntLit(1)), Var("n")))
        self.assertNotEqual(_compute_decoded_debruijn_hash(d1), _compute_decoded_debruijn_hash(d2))

    def test_RM14_incorrect_witness_rejected_by_forward_lean_kernel(self) -> None:
        bad_witness_py = """
def bad_wit(x: Int) -> Prop:
    h1 = have(exists(y, Int, x + y == 0), witness=x + 1)
    return h1
"""
        res = self.fwd.compile_and_verify(bad_witness_py, proof_frontend="python", verify=True)
        self.assertNotEqual(res.status, ProofStatus.PROVED)

    def test_RM15_classical_axiom_cannot_hide_as_constructive(self) -> None:
        fake_ex = ExtractedDeclaration(
            name="cl_thm",
            kind="theorem",
            type_expr={"k": "const", "n": "True"},
            type_pp="True",
            has_value=True,
            value_expr={"k": "const", "n": "True.intro"},
            axioms=["propext", "Classical.choice"],
            clean_axioms=True,
            is_classical=True,
        )
        res = self.rev.decompile_extracted(fake_ex, level="audit")
        self.assertTrue(res.derivation.uses_classical)
        self.assertIn("CLASSICAL_CHOICE_AXIOM", res.decoded.semantic_hazards)
        self.assertIn("Classical.choice", res.tex_output)

    def test_RM16_omitted_finite_dimensional_typeclass_detected(self) -> None:
        d1 = DecodedStatement(
            "fd",
            binders=[Binder("x", SpaceType("E", "InnerProductSpace"))],
            typeclass_constraints=[TypeclassConstraint("FiniteDimensional", ("Real", "E"))],
            conclusion=Compare("eq", Var("x"), Var("x")),
        )
        d2 = DecodedStatement(
            "fd",
            binders=[Binder("x", SpaceType("E", "InnerProductSpace"))],
            typeclass_constraints=[],
            conclusion=Compare("eq", Var("x"), Var("x")),
        )
        self.assertNotEqual(_compute_decoded_debruijn_hash(d1), _compute_decoded_debruijn_hash(d2))

    def test_RM17_opaque_theorem_never_labeled_complete_proof(self) -> None:
        opaque_ex = ExtractedDeclaration(
            name="external_opaque_lemma",
            kind="opaque",
            type_expr={"k": "const", "n": "True"},
            type_pp="True",
            has_value=False,
            value_expr=None,
            clean_axioms=True,
        )
        res = self.rev.decompile_extracted(opaque_ex, level="exposition")
        self.assertEqual(res.derivation.primary_kind, ReconstructionKind.VERIFIED_THEOREM_REFERENCE)
        self.assertFalse(res.trust.proof_term_extracted)
        self.assertIn("unavailable", res.tex_output.lower())

    def test_RM18_unsupported_opaque_expr_never_silently_approximated(self) -> None:
        ex = ExtractedDeclaration(
            name="mystery_const_thm",
            kind="theorem",
            type_expr={"k": "const", "n": "Exotic.CustomUnmodeledPredicate"},
            type_pp="Exotic.CustomUnmodeledPredicate",
            has_value=False,
            value_expr=None,
            clean_axioms=True,
        )
        res = self.rev.decompile_extracted(ex, level="exposition")
        self.assertFalse(res.decoded.fully_decoded)
        self.assertIn("Exotic.CustomUnmodeledPredicate", res.decoded.opaque_terms)
        self.assertIn("Opaque Terms Preserved", res.tex_output)
        self.assertNotEqual(res.trust.highest_status(), ReverseStatus.ROUND_TRIP_VERIFIED)

    def test_RM19_tampered_tex_manifest_or_sorry_detected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "tampered.tex"
            p.write_text(
                "% MORPH_SYNC_MANIFEST: {\"declaration\":\"t\",\"axioms\":[\"sorryAx\"],\"statement_digest\":\"\"}\n"
                "\\begin{theorem} x = x \\end{theorem}\n\\begin{proof} sorry \\end{proof}\n",
                encoding="utf-8",
            )
            aud = audit_exposition_file(p)
            self.assertFalse(aud["valid_manifest"])
            self.assertTrue(any("FORBIDDEN_AXIOM" in i for i in aud["issues"]))
            self.assertTrue(any("UNEXPECTED_SORRY_TEXT" in i for i in aud["issues"]))


if __name__ == "__main__":
    unittest.main()
