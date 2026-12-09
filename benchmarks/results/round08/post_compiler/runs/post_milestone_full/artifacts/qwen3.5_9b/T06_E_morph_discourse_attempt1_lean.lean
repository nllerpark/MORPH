-- source fingerprint: e24da7e9cc501ccc8a0fb5e0b4f4e2a85034868eafe955cf9dee593e06c0fa46
-- morph statement hash: ff406747f00504a3069dbaecfeed5fea29f0d9961e992d209b352e8d1eb15fd6
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem BinomialCubeExpansion (a : ℝ) (b : ℝ) : (((a + b) ^ 3) = ((((a ^ 3) + ((3 * (a ^ 2)) * b)) + ((3 * a) * (b ^ 2))) + (b ^ 3))) := by
  have h_therefore_1 : (((a + b) ^ 3) = ((((a ^ 3) + ((3 * (a ^ 2)) * b)) + ((3 * a) * (b ^ 2))) + (b ^ 3))) := by
    ring
  exact h_therefore_1

#check @BinomialCubeExpansion
#print axioms BinomialCubeExpansion

theorem BinomialCubeExpansion_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) ^ 3) = ((((a ^ 3) + ((3 * (a ^ 2)) * b)) + ((3 * a) * (b ^ 2))) + (b ^ 3)))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (((a + b) ^ 3) = ((((a ^ 3) + ((3 * (a ^ 2)) * b)) + ((3 * a) * (b ^ 2))) + (b ^ 3)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
