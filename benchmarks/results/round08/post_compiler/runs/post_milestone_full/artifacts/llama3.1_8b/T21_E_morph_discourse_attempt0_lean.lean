-- source fingerprint: e367b4bc846e5a0ebac4698095550ec401e6fa7ccbd28e4ff573207e57324a3f
-- morph statement hash: 8b0e5ce37ba547a9b1c5599c6da439fd17fb5cbbfeb0cccb2dfc5d3e4ca78077
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem Integer_Monotonicity_Addition (a : Int) (b : Int) (c : Int) (h1 : (a ≤ b)) : ((a + c) ≤ (b + c)) := by
  have h_therefore_1 : ((a + c) ≤ (b + c)) := by
    omega
  exact h_therefore_1

#check @Integer_Monotonicity_Addition
#print axioms Integer_Monotonicity_Addition

theorem Integer_Monotonicity_Addition_stmt_iff : ((∀ (a : Int), (∀ (b : Int), (∀ (c : Int), ((a ≤ b) → ((a + c) ≤ (b + c))))))) ↔ ((∀ (a : Int), (∀ (b : Int), (∀ (c : Int), ((a ≤ b) → ((a + c) ≤ (b + c))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
