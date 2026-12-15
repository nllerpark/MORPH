from __future__ import annotations

import unittest

from src.morph.ast_nodes import Compare, TensorProductTmulExpr
from src.morph.backend.lean_emitter import emit_lean
from src.morph.ir import ProofIR
from src.morph.passes.theorem_registry import TheoremRegistry
from src.morph.reverse.expression_decoder import DecodedStatement, LeanExprDecoder
from src.morph.reverse.reverse_pipeline import _has_certification_fragment_hazard


def _const(name: str) -> dict:
    return {"k": "const", "n": name}


def _bvar(index: int) -> dict:
    return {"k": "bvar", "i": index}


def _tmul(*args: dict) -> dict:
    return {"k": "app", "fn": _const("TensorProduct.tmul"), "args": list(args)}


class TestTypedTensorProductTmul(unittest.TestCase):
    def setUp(self) -> None:
        self.ctx = ["i", "v", "S", "R"]
        self.args = (
            _bvar(3),
            _const("Fixture.commSemiringR"),
            _const("Fixture.A"),
            _bvar(2),
            _const("Fixture.addMonoidA"),
            _const("Fixture.addMonoidS"),
            _const("Fixture.moduleRA"),
            _const("Fixture.moduleRS"),
            _const("Fixture.oneA"),
            {"k": "app", "fn": _bvar(1), "args": [_bvar(0)]},
        )

    def test_retains_all_evidence_and_dependent_index(self) -> None:
        decoder = LeanExprDecoder()
        value = decoder.decode_expr(_tmul(*self.args), self.ctx)
        self.assertIsInstance(value, TensorProductTmulExpr)
        assert isinstance(value, TensorProductTmulExpr)
        self.assertEqual(value.scalar_type, "R")
        self.assertEqual(value.scalar_ring_evidence, "_root_.Fixture.commSemiringR")
        self.assertEqual(value.left_type, "_root_.Fixture.A")
        self.assertEqual(value.right_type, "S")
        self.assertEqual(value.left_add_monoid_evidence, "_root_.Fixture.addMonoidA")
        self.assertEqual(value.right_add_monoid_evidence, "_root_.Fixture.addMonoidS")
        self.assertEqual(value.left_module_evidence, "_root_.Fixture.moduleRA")
        self.assertEqual(value.right_module_evidence, "_root_.Fixture.moduleRS")
        self.assertEqual(value.left_value, "_root_.Fixture.oneA")
        self.assertEqual(value.right_value, "(v i)")
        self.assertEqual(set(value.local_dependencies), {"R", "S", "v", "i"})
        self.assertIn("TENSOR_PRODUCT_TMUL_OUTSIDE_CERT_FRAGMENT", decoder.semantic_hazards)

    def test_emitter_uses_every_explicit_argument(self) -> None:
        value = LeanExprDecoder().decode_expr(_tmul(*self.args), self.ctx)
        self.assertIsInstance(value, TensorProductTmulExpr)
        ir = ProofIR(
            theorem_name="tmul_roundtrip_probe",
            binders=[],
            assumptions=[],
            conclusion=Compare("eq", value, value),
            frontend="lean-kernel-reconstruction",
        )
        emitted = emit_lean(ir, TheoremRegistry())
        self.assertIn("@_root_.TensorProduct.tmul R", emitted.code)
        for evidence in (
            "Fixture.commSemiringR",
            "Fixture.addMonoidA",
            "Fixture.addMonoidS",
            "Fixture.moduleRA",
            "Fixture.moduleRS",
        ):
            self.assertIn(evidence, emitted.code)
        self.assertIn("(v i)", emitted.code)

    def test_rejects_incomplete_application_instead_of_approximating(self) -> None:
        decoder = LeanExprDecoder()
        value = decoder.decode_expr(_tmul(*self.args[:-1]), self.ctx)
        self.assertNotIsInstance(value, TensorProductTmulExpr)
        self.assertIn("TensorProduct.tmul:unexpected_arity", decoder.opaque_terms)

    def test_wrong_dictionary_is_not_silently_normalized(self) -> None:
        good = LeanExprDecoder().decode_expr(_tmul(*self.args), self.ctx)
        changed = list(self.args)
        changed[6] = _const("Fixture.wrongModuleEvidence")
        bad = LeanExprDecoder().decode_expr(_tmul(*changed), self.ctx)
        self.assertIsInstance(good, TensorProductTmulExpr)
        self.assertIsInstance(bad, TensorProductTmulExpr)
        assert isinstance(good, TensorProductTmulExpr) and isinstance(bad, TensorProductTmulExpr)
        self.assertNotEqual(good.left_module_evidence, bad.left_module_evidence)
        self.assertNotEqual(good.to_dict(), bad.to_dict())

    def test_typed_tmul_does_not_enable_semantic_certification(self) -> None:
        decoded = DecodedStatement(
            theorem_name="basis_fixture",
            semantic_hazards=["TENSOR_PRODUCT_TMUL_OUTSIDE_CERT_FRAGMENT"],
        )
        self.assertTrue(_has_certification_fragment_hazard(decoded))


if __name__ == "__main__":
    unittest.main()
