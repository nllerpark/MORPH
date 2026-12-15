"""Typed cardinalities require explicit, matching telescope evidence.

Only recognized generic shapes decode; unsupported terms stay opaque and
cardinality expressions remain outside the proof-certificate fragment.
"""

from __future__ import annotations

import json
import unittest
from copy import deepcopy
from pathlib import Path

from src.morph.ast_nodes import BinOp, CallExpr, Compare, FintypeCardExpr, IntLit, NatCardExpr, PropLit, Var
from src.morph.backend.lean_emitter import emit_lean
from src.morph.env_config import PROFILE_MATHLIB
from src.morph.ir import HaveNode, ProofIR, TypeclassConstraint, TypedAssumption, TypedBinder
from src.morph.passes.theorem_registry import TheoremRegistry
from src.morph.reverse.expression_decoder import decode_lean_declaration
from src.morph.reverse.lean_environment import ExtractedDeclaration
from src.morph.reverse.reverse_pipeline import MorphReverseCompiler
from src.morph.types import FinIndexType, FinsuppType, ModuleFinrank, NAT, ScalarType, SpaceType, ZModType

REPO_ROOT = Path(__file__).resolve().parents[1]

def _const(name: str) -> dict:
    return {"k": "const", "n": name}


def _app(head: dict, *args: dict) -> dict:
    return {"k": "app", "fn": head, "args": list(args)}


def _nat(v: int) -> dict:
    return {"k": "nat", "v": v}


def _nat_card_app(arg: dict) -> dict:
    return _app(_const("Nat.card"), arg)


def _extract(name: str, type_expr: dict, type_pp: str) -> "object":
    return ExtractedDeclaration(
        name=name,
        kind="theorem",
        type_expr=type_expr,
        type_pp=type_pp,
        has_value=True,
        value_expr=None,
    )


def _collect_nat_card_nodes(prop) -> list:
    found = []

    def walk_expr(e):
        if isinstance(e, NatCardExpr):
            found.append(e)

    def walk_prop(p):
        if isinstance(p, Compare):
            walk_expr(p.left)
            walk_expr(p.right)

    if prop is not None:
        walk_prop(prop)
    return found


class TestTypedNatCardDecoding(unittest.TestCase):
    def test_fin_card_decodes_typed_and_blocks_certification(self) -> None:
        type_expr = _app(
            _const("Eq"),
            _const("Nat"),
            _nat_card_app(_app(_const("Fin"), _nat(5))),
            _nat(5),
        )
        decoded = decode_lean_declaration(_extract("Test.FinCard", type_expr, "Nat.card (Fin 5) = 5"))

        self.assertEqual(
            decoded.conclusion,
            Compare("eq", NatCardExpr(arg_type=SpaceType("Fin 5", "Fin")), IntLit(5)),
        )
        self.assertNotIn("Nat.card", decoded.opaque_terms)
        self.assertIn("NAT_CARD_OUTSIDE_CERT_FRAGMENT", decoded.semantic_hazards)
        self.assertFalse(decoded.cert_fragment_supported)

    def test_zmod_card_decodes_typed(self) -> None:
        type_expr = _app(
            _const("Eq"),
            _const("Nat"),
            _nat_card_app(_app(_const("ZMod"), _nat(7))),
            _nat(7),
        )
        decoded = decode_lean_declaration(_extract("Test.ZModCard", type_expr, "Nat.card (ZMod 7) = 7"))

        self.assertEqual(
            decoded.conclusion,
            Compare("eq", NatCardExpr(arg_type=ZModType("7")), IntLit(7)),
        )
        self.assertIn("NAT_CARD_OUTSIDE_CERT_FRAGMENT", decoded.semantic_hazards)
        self.assertFalse(decoded.cert_fragment_supported)

    def test_finsupp_nat_card_decodes_type_variable_parameters(self) -> None:
        type_expr = {
            "k": "forall", "n": "ι", "bi": "implicit", "dom": {"k": "sort"},
            "body": {
                "k": "forall", "n": "R", "bi": "implicit", "dom": {"k": "sort"},
                "body": _app(
                    _const("Eq"), _const("Nat"),
                    _nat_card_app(_app(_const("Finsupp"), {"k": "bvar", "i": 1}, {"k": "bvar", "i": 0}, _const("zero"))),
                    _nat(0),
                ),
            },
        }
        decoded = decode_lean_declaration(_extract("Test.FinsuppCard", type_expr, "Nat.card (ι →₀ R) = 0"))
        self.assertEqual(
            decoded.conclusion,
            Compare(
                "eq",
                NatCardExpr(
                    FinsuppType(
                        SpaceType("ι", "Type"),
                        SpaceType("R", "Type"),
                        zero_instance_term="zero",
                    )
                ),
                IntLit(0),
            ),
        )
        self.assertNotIn("Nat.card", decoded.opaque_terms)
        self.assertIn("NAT_CARD_OUTSIDE_CERT_FRAGMENT", decoded.semantic_hazards)
        self.assertFalse(decoded.cert_fragment_supported)
        pipeline_result = MorphReverseCompiler(REPO_ROOT, profile="lean-mathlib").decompile_extracted(
            _extract("Test.FinsuppCard", type_expr, "Nat.card (ι →₀ R) = 0")
        )
        self.assertFalse(pipeline_result.trust.statement_semantically_certified)

    def test_finsupp_computed_fin_index_stays_opaque(self) -> None:
        type_expr = {
            "k": "forall", "n": "ι", "bi": "implicit", "dom": {"k": "sort"},
            "body": {
                "k": "forall", "n": "n", "bi": "default", "dom": _const("Nat"),
                "body": {
                    "k": "forall", "n": "R", "bi": "implicit", "dom": {"k": "sort"},
                    "body": _app(
                        _const("Eq"), _const("Nat"),
                        _nat_card_app(_app(
                            _const("Finsupp"), _app(_const("Fin"), {"k": "bvar", "i": 1}),
                            {"k": "bvar", "i": 0}, _const("zero"),
                        )),
                        _nat(0),
                    ),
                },
            },
        }
        decoded = decode_lean_declaration(_extract("Test.FinsuppComputedIndex", type_expr, "Nat.card (Fin n →₀ R) = 0"))
        self.assertIn("Nat.card", decoded.opaque_terms)
        self.assertFalse(decoded.cert_fragment_supported)

    def test_type_parameter_nat_card_decodes_with_cardinality_hazard(self) -> None:
        # A direct type binder has enough evidence to preserve Nat.card's argument.
        type_expr = {
            "k": "forall", "n": "k", "bi": "implicit", "dom": {"k": "sort"},
            "body": _app(
                _const("Eq"),
                _const("Nat"),
                _nat_card_app({"k": "bvar", "i": 0}),
                _nat(3),
            ),
        }
        decoded = decode_lean_declaration(_extract("Test.OpaqueArgCard", type_expr, "Nat.card k = 3"))

        self.assertNotIn("Nat.card", decoded.opaque_terms)
        self.assertEqual(
            _collect_nat_card_nodes(decoded.conclusion),
            [NatCardExpr(SpaceType("k", "Type"))],
        )
        self.assertTrue(decoded.fully_decoded)
        self.assertIn("NAT_CARD_OUTSIDE_CERT_FRAGMENT", decoded.semantic_hazards)
        self.assertFalse(decoded.cert_fragment_supported)

    def test_nat_card_of_term_binder_remains_opaque(self) -> None:
        # A Nat-valued term binder is not evidence that its value is a type.
        type_expr = {
            "k": "forall", "n": "k", "bi": "default", "dom": _const("Nat"),
            "body": _app(_const("Eq"), _const("Nat"), _nat_card_app({"k": "bvar", "i": 0}), _nat(3)),
        }
        decoded = decode_lean_declaration(_extract("Test.NatCardTermBinder", type_expr, "Nat.card k = 3"))
        self.assertIn("Nat.card", decoded.opaque_terms)
        self.assertEqual(_collect_nat_card_nodes(decoded.conclusion), [])
        self.assertFalse(decoded.cert_fragment_supported)

    def test_unknown_parameterized_cardinality_stays_opaque(self) -> None:
        type_expr = {
            "k": "forall", "n": "k", "bi": "implicit", "dom": {"k": "sort"},
            "body": {
                "k": "forall", "n": "n", "bi": "default", "dom": _const("Nat"),
                "body": _app(_const("Eq"), _const("Nat"),
                    _nat_card_app(_app(_const("CustomFiniteType"), {"k": "bvar", "i": 1}, {"k": "bvar", "i": 0})),
                    _nat(0)),
            },
        }
        decoded = decode_lean_declaration(_extract("Test.UnknownParameterizedCard", type_expr, "Nat.card (CustomFiniteType k n) = 0"))
        self.assertIn("Nat.card", decoded.opaque_terms)
        self.assertFalse(decoded.fully_decoded)
        self.assertFalse(decoded.cert_fragment_supported)
        self.assertIsNotNone(decoded.conclusion)
        pipeline = MorphReverseCompiler(REPO_ROOT, profile="lean-mathlib").decompile_extracted(
            _extract("Test.UnknownParameterizedCard", type_expr, "Nat.card (CustomFiniteType k n) = 0")
        )
        self.assertFalse(pipeline.trust.statement_semantically_certified)
        self.assertFalse(pipeline.trust.derivation_certified)

    def test_fin_cardinality_with_variable_bound_stays_opaque(self) -> None:
        type_expr = {
            "k": "forall", "n": "n", "bi": "default", "dom": _const("Nat"),
            "body": _app(_const("Eq"), _const("Nat"),
                _nat_card_app(_app(_const("Fin"), {"k": "bvar", "i": 0})), _nat(3)),
        }
        decoded = decode_lean_declaration(_extract("Test.FinVariableBound", type_expr, "Nat.card (Fin n) = 3"))
        self.assertIn("Nat.card", decoded.opaque_terms)
        self.assertEqual(_collect_nat_card_nodes(decoded.conclusion), [])
        self.assertFalse(decoded.fully_decoded)
        self.assertFalse(decoded.cert_fragment_supported)

    def test_fintype_card_rejects_non_telescope_dictionary(self) -> None:
        type_expr = {
            "k": "forall", "n": "k", "bi": "implicit", "dom": {"k": "sort"},
            "body": {
                "k": "forall", "n": "x", "bi": "default", "dom": _const("Nat"),
                "body": _app(_const("Eq"), _const("Nat"),
                    _app(_const("Fintype.card"), {"k": "bvar", "i": 1}, {"k": "bvar", "i": 0}), _nat(1)),
            },
        }
        decoded = decode_lean_declaration(_extract("Test.NonTelescopeFintype", type_expr, "Fintype.card k = 1"))
        self.assertIn("Fintype.card", decoded.opaque_terms)
        self.assertFalse(decoded.fully_decoded)
        self.assertFalse(decoded.cert_fragment_supported)

    def test_fintype_card_rejects_dictionary_for_different_carrier(self) -> None:
        type_expr = {
            "k": "forall", "n": "k", "bi": "implicit", "dom": {"k": "sort"},
            "body": {
                "k": "forall", "n": "k2", "bi": "implicit", "dom": {"k": "sort"},
                "body": {
                    "k": "forall", "n": "instK2", "bi": "instImplicit",
                    "dom": _app(_const("Fintype"), {"k": "bvar", "i": 0}),
                    "body": _app(_const("Eq"), _const("Nat"),
                        _app(_const("Fintype.card"), {"k": "bvar", "i": 2}, {"k": "bvar", "i": 0}), _nat(1)),
                },
            },
        }
        decoded = decode_lean_declaration(_extract("Test.MismatchedFintype", type_expr, "Fintype.card k = 1"))
        self.assertIn("Fintype.card", decoded.opaque_terms)
        self.assertFalse(decoded.fully_decoded)
        self.assertFalse(decoded.cert_fragment_supported)

    def test_typed_cardinality_hazard_never_certifies_pipeline(self) -> None:
        type_expr = _app(_const("Eq"), _const("Nat"), _nat_card_app(_app(_const("Fin"), _nat(4))), _nat(4))
        extracted = _extract("Test.CardinalityHazard", type_expr, "Nat.card (Fin 4) = 4")
        result = MorphReverseCompiler(REPO_ROOT, profile="lean-mathlib").decompile_extracted(extracted)
        self.assertIn("NAT_CARD_OUTSIDE_CERT_FRAGMENT", result.decoded.semantic_hazards)
        self.assertFalse(result.trust.statement_semantically_certified)
        self.assertFalse(result.trust.derivation_certified)

    def test_nat_card_expr_is_json_serializable(self) -> None:
        d = NatCardExpr(arg_type=SpaceType("Fin 5", "Fin")).to_dict()
        self.assertEqual(d, {"kind": "NatCardExpr", "arg": "Fin(Fin 5)"})


class TestNatCardLeanEmission(unittest.TestCase):
    def test_emitter_renders_typed_nat_card_with_minimal_import(self) -> None:
        concl = Compare("eq", NatCardExpr(arg_type=SpaceType("Fin 5", "Fin")), IntLit(5))
        ir = ProofIR(
            theorem_name="nat_card_fin_five",
            binders=[],
            assumptions=[],
            conclusion=concl,
            nodes=[HaveNode(node_id="h1", scope_id=0, proof_name="h1", prop=concl, rule="simp")],
        )
        registry = TheoremRegistry(REPO_ROOT, profile=PROFILE_MATHLIB)
        emitted = emit_lean(ir, registry)

        self.assertIn("(Nat.card (Fin 5))", emitted.code)
        self.assertIn("import Mathlib.SetTheory.Cardinal.Finite", emitted.code)

    def test_emitter_renders_typed_fintype_card(self) -> None:
        concl = Compare(
            "eq",
            FintypeCardExpr(arg_type=SpaceType("k", "Type"), instance_binder="_inst_1"),
            IntLit(0),
        )
        ir = ProofIR(
            theorem_name="fintype_card_k",
            binders=[TypedBinder("k", SpaceType("Type", "Type"))],
            assumptions=[],
            conclusion=concl,
            nodes=[HaveNode(node_id="h1", scope_id=0, proof_name="h1", prop=concl, rule="simp")],
            typeclass_constraints=[TypeclassConstraint("Fintype", ("k",), binder_name="_inst_1")],
        )
        registry = TheoremRegistry(REPO_ROOT, profile=PROFILE_MATHLIB)
        emitted = emit_lean(ir, registry)
        self.assertIn("(@Fintype.card k _inst_1)", emitted.code)
        self.assertIn("[_inst_1 : Fintype k]", emitted.code)

    def test_exact_instance_domain_preserves_dictionary_identity(self) -> None:
        ir = ProofIR(
            theorem_name="exact_instance_domain",
            binders=[TypedBinder("R", SpaceType("Type", "Type"))],
            assumptions=[],
            conclusion=Compare("eq", IntLit(0), IntLit(0)),
            typeclass_constraints=[
                TypeclassConstraint(
                    "CommRing",
                    ("shadowed_R",),
                    binder_name="instR",
                    exact_type="(@_root_.CommRing R)",
                    local_dependencies=("R",),
                )
            ],
            telescope_order=["R", "instR"],
        )
        registry = TheoremRegistry(REPO_ROOT, profile=PROFILE_MATHLIB)
        emitted = emit_lean(ir, registry)

        self.assertIn("[instR : (@_root_.CommRing R)]", emitted.code)
        self.assertNotIn("CommRing shadowed_R", emitted.code)

    def test_instance_identity_must_follow_its_local_dependencies(self) -> None:
        registry = TheoremRegistry(REPO_ROOT, profile=PROFILE_MATHLIB)
        constraint = TypeclassConstraint(
            "CommRing",
            ("R",),
            binder_name="instR",
            exact_type="(@_root_.CommRing R)",
            local_dependencies=("R",),
        )
        ir = ProofIR(
            theorem_name="misordered_instance_identity",
            binders=[TypedBinder("R", SpaceType("Type", "Type"))],
            assumptions=[],
            conclusion=Compare("eq", IntLit(0), IntLit(0)),
            typeclass_constraints=[constraint],
            telescope_order=["instR", "R"],
        )
        with self.assertRaisesRegex(ValueError, "outside its prior scope"):
            emit_lean(ir, registry)

    def test_ordered_telescope_must_cover_all_local_declarations(self) -> None:
        registry = TheoremRegistry(REPO_ROOT, profile=PROFILE_MATHLIB)
        ir = ProofIR(
            theorem_name="incomplete_telescope_order",
            binders=[
                TypedBinder("R", SpaceType("Type", "Type")),
                TypedBinder("S", SpaceType("Type", "Type")),
            ],
            assumptions=[],
            conclusion=PropLit(True),
            telescope_order=["R"],
        )
        with self.assertRaisesRegex(ValueError, "omits local declarations: S"):
            emit_lean(ir, registry)

    def test_duplicate_dictionary_identity_is_rejected(self) -> None:
        registry = TheoremRegistry(REPO_ROOT, profile=PROFILE_MATHLIB)
        constraint = TypeclassConstraint(
            "CommRing",
            ("R",),
            binder_name="instR",
            exact_type="(@_root_.CommRing R)",
            local_dependencies=("R",),
        )
        ir = ProofIR(
            theorem_name="duplicate_dictionary_identity",
            binders=[TypedBinder("R", SpaceType("Type", "Type"))],
            assumptions=[],
            conclusion=Compare("eq", IntLit(0), IntLit(0)),
            typeclass_constraints=[constraint, constraint],
            telescope_order=["R", "instR"],
        )
        with self.assertRaisesRegex(ValueError, "duplicate dictionary identity"):
            emit_lean(ir, registry)

    def test_cardinality_in_ordered_assumption_does_not_duplicate_telescope(self) -> None:
        registry = TheoremRegistry(REPO_ROOT, profile=PROFILE_MATHLIB)
        card = NatCardExpr(FinsuppType(SpaceType("ι", "Type"), SpaceType("R", "Type")))
        hcard = TypedAssumption("hcard", Compare("eq", card, NatCardExpr(SpaceType("S", "Type"))))
        ir = ProofIR(
            theorem_name="ordered_hcard_telescope",
            binders=[
                TypedBinder("R", SpaceType("Type", "Type"), binder_info="implicit"),
                TypedBinder("S", SpaceType("Type", "Type"), binder_info="implicit"),
                TypedBinder("ι", SpaceType("Type", "Type"), binder_info="implicit"),
                TypedBinder("b", SpaceType("R", "Type")),
            ],
            assumptions=[hcard],
            conclusion=PropLit(True),
            typeclass_constraints=[
                TypeclassConstraint(
                    "Finite", ("R",), binder_name="instR",
                    exact_type="(@_root_.Finite R)", local_dependencies=("R",),
                )
            ],
            telescope_order=["R", "S", "ι", "instR", "b", "hcard"],
        )

        emitted = emit_lean(ir, registry)
        signature = next(line for line in emitted.code.splitlines() if line.startswith("theorem ordered_hcard_telescope"))
        self.assertEqual(signature.count("{R : Type}"), 1)
        self.assertEqual(signature.count("{S : Type}"), 1)
        self.assertEqual(signature.count("{ι : Type}"), 1)
        self.assertEqual(signature.count("(b : R)"), 1)
        self.assertIn("(hcard :", signature)

    def test_emitter_renders_finsupp_cardinality(self) -> None:
        finsupp_ty = FinsuppType(SpaceType("ι", "Type"), NAT)
        concl = Compare("eq", NatCardExpr(finsupp_ty), NatCardExpr(finsupp_ty))
        ir = ProofIR(
            theorem_name="finsupp_card_refl",
            binders=[TypedBinder("ι", SpaceType("Type", "Type"))],
            assumptions=[],
            conclusion=concl,
            nodes=[HaveNode(node_id="h1", scope_id=0, proof_name="h1", prop=concl, rule="simp")],
        )
        registry = TheoremRegistry(REPO_ROOT, profile=PROFILE_MATHLIB)
        emitted = emit_lean(ir, registry)
        self.assertIn("(Nat.card ((ι →₀ Nat)))", emitted.code)
        self.assertIn("import Mathlib.Data.Finsupp.Basic", emitted.code)

    def test_emitter_renders_computed_finrank_finsupp_cardinality(self) -> None:
        bound = ModuleFinrank(
            SpaceType("k", "Type"),
            SpaceType("k'", "Type"),
            ("_inst_field_k", "_inst_field_kprime", "_inst_algebra"),
        )
        ty = FinsuppType(FinIndexType(bound), SpaceType("VectorSpace V", "VectorSpace"))
        concl = Compare("eq", NatCardExpr(ty), NatCardExpr(ty))
        ir = ProofIR(
            theorem_name="finrank_finsupp_card_refl",
            binders=[TypedBinder("k", SpaceType("Type", "Type")), TypedBinder("k'", SpaceType("Type", "Type"))],
            assumptions=[],
            conclusion=concl,
            nodes=[HaveNode(node_id="h1", scope_id=0, proof_name="h1", prop=concl, rule="simp")],
        )
        emitted = emit_lean(ir, TheoremRegistry(REPO_ROOT, profile=PROFILE_MATHLIB))
        self.assertIn("Fin (Module.finrank k k')) →₀ VectorSpace V", emitted.code)
        self.assertIn("import Mathlib.LinearAlgebra.Dimension.Finrank", emitted.code)


if __name__ == "__main__":
    unittest.main()
