from __future__ import annotations

import unittest

from src.morph.ast_nodes import Compare, LinearMapRTensorExpr
from src.morph.backend.lean_emitter import emit_lean
from src.morph.ir import ProofIR, TypedBinder
from src.morph.passes.theorem_registry import TheoremRegistry
from src.morph.reverse.expression_decoder import DecodedStatement, LeanExprDecoder
from src.morph.reverse.kernel_certificate import _constants_in_expr, _remap_proof_constants
from src.morph.reverse.reverse_pipeline import _has_certification_fragment_hazard
from src.morph.types import SpaceType, UniverseType


def _const(name: str, levels: list[dict] | None = None) -> dict:
    return {"k": "const", "n": name, "ls": levels or []}


def _bvar(index: int) -> dict:
    return {"k": "bvar", "i": index}


def _rtensor(args: list[dict]) -> dict:
    return {
        "k": "app",
        "fn": _const("LinearMap.rTensor", [{"k": "param", "n": f"u{i}"} for i in range(4)]),
        "args": args,
    }


class TestTypedLinearMapRTensor(unittest.TestCase):
    def setUp(self) -> None:
        # Expr BVars are newest-first, matching these telescope declarations.
        self.ctx = ["P", "N", "M", "R"]
        self.args = [
            _bvar(3),
            _const("Fixture.commSemiringR"),
            _bvar(2),
            _bvar(1),
            _bvar(0),
            _const("Fixture.addCommMonoidM"),
            _const("Fixture.addCommMonoidN"),
            _const("Fixture.addCommMonoidP"),
            _const("Fixture.moduleRM"),
            _const("Fixture.moduleRN"),
            _const("Fixture.moduleRP"),
            {"k": "app", "fn": _const("Fixture.linearMapNP"), "args": [_bvar(1), _bvar(0)]},
        ]

    def test_certificate_dependency_walk_handles_deep_expr_trees(self) -> None:
        expr = _const("Fixture.original")
        for _ in range(2500):
            expr = {"k": "app", "fn": expr, "args": []}
        remapped = _remap_proof_constants(expr, {"Fixture.original": "Fixture.replay"})
        self.assertEqual(_constants_in_expr(remapped), {"Fixture.replay"})

    def test_retains_all_typeclass_evidence_and_dependent_locals(self) -> None:
        decoder = LeanExprDecoder()
        value = decoder.decode_expr(_rtensor(self.args), self.ctx)
        self.assertIsInstance(value, LinearMapRTensorExpr)
        assert isinstance(value, LinearMapRTensorExpr)
        self.assertEqual(value.scalar_type.local_id, "R")
        self.assertEqual(value.factor_type.local_id, "M")
        self.assertEqual(value.source_type.local_id, "N")
        self.assertEqual(value.target_type.local_id, "P")
        self.assertEqual(value.scalar_semiring_evidence.name, "Fixture.commSemiringR")
        self.assertEqual(value.factor_module_evidence.name, "Fixture.moduleRM")
        self.assertEqual(value.source_module_evidence.name, "Fixture.moduleRN")
        self.assertEqual(value.target_module_evidence.name, "Fixture.moduleRP")
        self.assertEqual(value.universe_levels, ("u0", "u1", "u2", "u3"))
        self.assertEqual(set(value.local_dependencies), {"R", "M", "N", "P"})
        self.assertIn("LINEAR_MAP_RTENSOR_OUTSIDE_CERT_FRAGMENT", decoder.semantic_hazards)

    def test_emitter_preserves_every_argument_and_universe(self) -> None:
        value = LeanExprDecoder().decode_expr(_rtensor(self.args), self.ctx)
        binders = [
            TypedBinder("R", UniverseType("Type")),
            TypedBinder("M", SpaceType("Type", "Type")),
            TypedBinder("N", SpaceType("Type", "Type")),
            TypedBinder("P", SpaceType("Type", "Type")),
        ]
        ir = ProofIR(
            theorem_name="rtensor_emit_probe",
            binders=binders,
            assumptions=[],
            conclusion=Compare("eq", value, value),
            telescope_order=["R", "M", "N", "P"],
        )
        emitted = emit_lean(ir, TheoremRegistry())
        self.assertIn("@_root_.LinearMap.rTensor.{u0, u1, u2, u3}", emitted.code)
        for term in (
            "Fixture.commSemiringR", "Fixture.addCommMonoidM",
            "Fixture.addCommMonoidN", "Fixture.addCommMonoidP",
            "Fixture.moduleRM", "Fixture.moduleRN", "Fixture.moduleRP",
            "Fixture.linearMapNP N P",
        ):
            self.assertIn(term, emitted.code)

    def test_coerced_map_application_keeps_tensor_argument(self) -> None:
        application = {
            "k": "app",
            "fn": _const("DFunLike.coe"),
            "args": [_const("Fixture.mapType"), _rtensor(self.args), _bvar(1)],
        }
        value = LeanExprDecoder().decode_expr(application, self.ctx)
        self.assertIsInstance(value, LinearMapRTensorExpr)
        assert isinstance(value, LinearMapRTensorExpr)
        self.assertEqual(value.application_argument.local_id, "N")

    def test_wrong_dictionary_is_retained_and_unknown_local_is_rejected(self) -> None:
        decoder = LeanExprDecoder()
        good = decoder.decode_expr(_rtensor(self.args), self.ctx)
        changed = list(self.args)
        changed[8] = _const("Fixture.wrongFactorModule")
        bad = LeanExprDecoder().decode_expr(_rtensor(changed), self.ctx)
        self.assertIsInstance(good, LinearMapRTensorExpr)
        self.assertIsInstance(bad, LinearMapRTensorExpr)
        assert isinstance(good, LinearMapRTensorExpr) and isinstance(bad, LinearMapRTensorExpr)
        self.assertNotEqual(good.factor_module_evidence, bad.factor_module_evidence)
        forged = list(self.args)
        forged[3] = _bvar(99)
        forged_decoder = LeanExprDecoder()
        forged_decoder.decode_expr(_rtensor(forged), self.ctx)
        self.assertIn("LinearMap.rTensor", forged_decoder.opaque_terms)

    def test_rtensor_hazard_still_blocks_semantic_certification(self) -> None:
        decoded = DecodedStatement(
            theorem_name="rtensor_fixture",
            semantic_hazards=["LINEAR_MAP_RTENSOR_OUTSIDE_CERT_FRAGMENT"],
        )
        self.assertTrue(_has_certification_fragment_hazard(decoded))

    def test_incomplete_or_truncated_application_remains_opaque(self) -> None:
        incomplete_decoder = LeanExprDecoder()
        incomplete = incomplete_decoder.decode_expr(_rtensor(self.args[:-1]), self.ctx)
        self.assertNotIsInstance(incomplete, LinearMapRTensorExpr)
        self.assertIn("LinearMap.rTensor", incomplete_decoder.opaque_terms)

        truncated = list(self.args)
        truncated[-1] = {"k": "depth_limit"}
        decoder = LeanExprDecoder()
        value = decoder.decode_expr(_rtensor(truncated), self.ctx)
        self.assertNotIsInstance(value, LinearMapRTensorExpr)
        self.assertIn("LinearMap.rTensor", decoder.opaque_terms)


if __name__ == "__main__":
    unittest.main()
