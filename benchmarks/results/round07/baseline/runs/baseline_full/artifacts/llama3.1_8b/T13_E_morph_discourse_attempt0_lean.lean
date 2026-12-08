-- source fingerprint: 73a3bfb82fb68150a1f8bcd452920eaadc47ba72ec50281cbd072bd765b9f039
-- morph statement hash: e892f35adf8afc946eebd2d763e4f8ff0dbdc26f69c5d9d8c20aef2f79d6d351
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace MorphGenerated

theorem RealLinearTransitivity (a : ℝ) (b : ℝ) (c : ℝ) (h1 : (a ≤ b)) (h2 : (b ≤ c)) : (a ≤ c) := by
  have h_therefore_1 : (a ≤ c) := by
    nlinarith
  exact h_therefore_1

#check @RealLinearTransitivity
#print axioms RealLinearTransitivity

theorem RealLinearTransitivity_stmt_iff : ((∀ (a : ℝ), (∀ (b : ℝ), (∀ (c : ℝ), ((a ≤ b) → ((b ≤ c) → (a ≤ c))))))) ↔ ((∀ (a : ℝ), (∀ (b : ℝ), (∀ (c : ℝ), ((a ≤ b) → ((b ≤ c) → (a ≤ c))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
