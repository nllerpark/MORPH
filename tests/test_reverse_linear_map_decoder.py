"""Regression test: LinearMapType decoder must read ring/domain/codomain from the
correct Lean.Expr argument positions.

The buggy extractor decoded args[3]/args[4] (instance/sigma slots) instead of
args[0] (ring), args[5] (domain M) and args[6] (codomain N), yielding a
LinearMapType whose codomain was an instance type instead of the true target.
"""

from __future__ import annotations

import unittest

from src.morph.reverse.expression_decoder import _decode_type
from src.morph.types import LinearMapType, REAL, SpaceType


def _const(name: str) -> dict:
    return {"k": "const", "n": name}


class TestLinearMapTypeDecoderCodomain(unittest.TestCase):
    def test_linear_map_decoder_extracts_correct_codomain(self) -> None:
        # LinearMap R S instR instS sigma M N instAddM instAddN instModuleRM instModuleSN
        node = {
            "k": "app",
            "fn": _const("LinearMap"),
            "args": [
                _const("Real"),          # 0: ring R
                _const("Real"),          # 1: semiring S
                {"k": "var", "n": "i"},  # 2: instR
                {"k": "var", "n": "s"},  # 3: instS
                _const("RingHom.id"),    # 4: sigma
                _const("V"),             # 5: domain M
                _const("W"),             # 6: codomain N
                {"k": "var", "n": "a1"}, # 7: instAddM
                {"k": "var", "n": "a2"}, # 8: instAddN
                {"k": "var", "n": "m1"}, # 9: instModuleRM
                {"k": "var", "n": "m2"}, # 10: instModuleSN
            ],
        }
        decoded = _decode_type(node, [], {})
        self.assertIsInstance(decoded, LinearMapType)
        self.assertEqual(decoded.ring.render_lean(), REAL.render_lean())
        self.assertEqual(decoded.domain, SpaceType("V", structure_kind="Type"))
        self.assertEqual(decoded.codomain, SpaceType("W", structure_kind="Type"))


if __name__ == "__main__":
    unittest.main()
