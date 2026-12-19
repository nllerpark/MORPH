from __future__ import annotations

import unittest
from pathlib import Path

from src.morph.env_config import PROFILE_CORE
from src.morph.reverse.lean_environment import extract_declarations


_SOURCE = """\
namespace MorphTypeComparisonFixture
universe uM vM
abbrev Alias (α : Type uM) := α
def source (α : Type uM) : α → α := id
def defeq_variant (β : Type vM) : Alias β → β := id
def mutated (β : Type vM) : Alias β → Bool := fun _ => true
def monomorphic (α : Type) : α → α := id
def shifted (α : Type (uM + 1)) : α → α := id
namespace CollisionA
def same : Nat → Nat := id
end CollisionA
namespace CollisionB
def same : Nat → Bool := fun _ => true
end CollisionB
end MorphTypeComparisonFixture
"""


class TestLeanDefinitionalTypeComparison(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.root = Path(__file__).resolve().parents[1]
        cls.pairs = [
            (
                "MorphTypeComparisonFixture.source",
                "MorphTypeComparisonFixture.defeq_variant",
            ),
            (
                "MorphTypeComparisonFixture.source",
                "MorphTypeComparisonFixture.mutated",
            ),
            (
                "MorphTypeComparisonFixture.CollisionA.same",
                "MorphTypeComparisonFixture.CollisionB.same",
            ),
            ("MorphTypeComparisonFixture.source", "MorphTypeComparisonFixture.monomorphic"),
            ("MorphTypeComparisonFixture.source", "MorphTypeComparisonFixture.shifted"),
        ]
        names = [name for pair in cls.pairs for name in pair]
        cls.declarations = extract_declarations(
            names,
            cls.root,
            profile=PROFILE_CORE,
            lean_source=_SOURCE,
            compare_type_pairs=cls.pairs,
            timeout=60,
        )
        cls.comparisons = cls.declarations[0].type_comparisons

    def test_alpha_universes_and_reducible_alias_are_defeq_not_syntax_equal(self) -> None:
        self.assertTrue(all(item.ok for item in self.declarations))
        result = self.comparisons[
            "MorphTypeComparisonFixture.source|MorphTypeComparisonFixture.defeq_variant"
        ]
        self.assertFalse(result["syntax_equal"])
        self.assertTrue(result["definitional_equal"])
        self.assertEqual(result["left_universes"], 1)
        self.assertEqual(result["right_universes"], 1)

    def test_mutated_type_is_rejected_by_definitional_equality(self) -> None:
        result = self.comparisons[
            "MorphTypeComparisonFixture.source|MorphTypeComparisonFixture.mutated"
        ]
        self.assertFalse(result["definitional_equal"])

    def test_qualified_name_collision_does_not_select_wrong_declaration(self) -> None:
        result = self.comparisons[
            "MorphTypeComparisonFixture.CollisionA.same|MorphTypeComparisonFixture.CollisionB.same"
        ]
        self.assertFalse(result["definitional_equal"])

    def test_universes_cannot_be_solved_to_match_specialized_statements(self) -> None:
        for name in ("monomorphic", "shifted"):
            pair = f"MorphTypeComparisonFixture.source|MorphTypeComparisonFixture.{name}"
            self.assertFalse(self.comparisons[pair]["definitional_equal"])

    def test_unqualified_comparison_names_are_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, "qualified Lean identifiers"):
            extract_declarations(
                ["MorphTypeComparisonFixture.source"],
                self.root,
                profile=PROFILE_CORE,
                lean_source=_SOURCE,
                compare_type_pairs=[("source", "MorphTypeComparisonFixture.defeq_variant")],
            )


if __name__ == "__main__":
    unittest.main()
