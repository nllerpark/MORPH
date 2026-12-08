-- source fingerprint: a1705c4b3f91c76910cf600fca618b72b243e3714a303a6a4b9ade73fc156b2f
-- morph statement hash: 8b0e5ce37ba547a9b1c5599c6da439fd17fb5cbbfeb0cccb2dfc5d3e4ca78077
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem integer_addition_monotonicity (a : Int) (b : Int) (c : Int) (h1 : (a ≤ b)) : ((a + c) ≤ (b + c)) := by
  have h_therefore_1 : ((a + c) ≤ (b + c)) := by
    omega
  exact h_therefore_1

#check @integer_addition_monotonicity
#print axioms integer_addition_monotonicity

theorem integer_addition_monotonicity_stmt_iff : ((∀ (a : Int), (∀ (b : Int), (∀ (c : Int), ((a ≤ b) → ((a + c) ≤ (b + c))))))) ↔ ((∀ (a : Int), (∀ (b : Int), (∀ (c : Int), ((a ≤ b) → ((a + c) ≤ (b + c))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
