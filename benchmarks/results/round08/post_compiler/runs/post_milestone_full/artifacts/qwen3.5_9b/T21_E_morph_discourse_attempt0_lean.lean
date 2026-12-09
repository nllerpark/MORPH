-- source fingerprint: 8fc6558cbe0d90766530a03e3b313f75408c151d333c20a41c576f1afbc52a5a
-- morph statement hash: 8b0e5ce37ba547a9b1c5599c6da439fd17fb5cbbfeb0cccb2dfc5d3e4ca78077
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem int_add_le_mono (a : Int) (b : Int) (c : Int) (h1 : (a ≤ b)) : ((a + c) ≤ (b + c)) := by
  have h_therefore_1 : ((a + c) ≤ (b + c)) := by
    omega
  exact h_therefore_1

#check @int_add_le_mono
#print axioms int_add_le_mono

theorem int_add_le_mono_stmt_iff : ((∀ (a : Int), (∀ (b : Int), (∀ (c : Int), ((a ≤ b) → ((a + c) ≤ (b + c))))))) ↔ ((∀ (a : Int), (∀ (b : Int), (∀ (c : Int), ((a ≤ b) → ((a + c) ≤ (b + c))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
