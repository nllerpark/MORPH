"""Adversarial tests of the source-side normalization boundary."""
import unittest
from pathlib import Path
from src.morph.reverse.lean_environment import extract_declarations
from src.morph.reverse.dependent_nat_bridge import extract_closed_syntax_node, certify_serialized_wire_in_lean

ROOT = Path(__file__).resolve().parents[1]
SOURCE = """
theorem normWitness (n : Nat) : 0 < Nat.succ (n + 3) := Nat.succ_pos _
def normGood (n : Nat) : Fin (Nat.succ (n + 3)) := ⟨0, normWitness n⟩
axiom normBadWitness (n : Nat) : 0 < Nat.succ (n + 3)
def normBad (n : Nat) : Fin (Nat.succ (n + 3)) := ⟨0, normBadWitness n⟩
def normNonzero (n : Nat) : Fin (Nat.succ (Nat.succ n)) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos n)⟩
"""

class TestProofNormalization(unittest.TestCase):
    def test_source_axioms_and_nonzero_fail_closed(self):
        good, bad, nonzero = extract_declarations(
            ["normGood", "normBad", "normNonzero"], ROOT,
            lean_source=SOURCE, value_depth=128)
        self.assertTrue(all(x.ok for x in (good, bad, nonzero)))
        self.assertTrue(good.clean_axioms)
        self.assertIsNotNone(good.normalized_value_expr)
        self.assertNotEqual(good.value_expr, good.normalized_value_expr)
        self.assertIn("normWitness", good.proof_deps)
        self.assertTrue(good.proof_digest)
        self.assertFalse(bad.clean_axioms)
        self.assertIsNone(bad.normalized_value_expr)
        self.assertIn("normBadWitness", bad.axioms)
        node = extract_closed_syntax_node(nonzero.normalized_value_expr or nonzero.value_expr)
        if node is not None:
            self.assertFalse(certify_serialized_wire_in_lean(node, ROOT).accepted)

if __name__ == "__main__":
    unittest.main()
