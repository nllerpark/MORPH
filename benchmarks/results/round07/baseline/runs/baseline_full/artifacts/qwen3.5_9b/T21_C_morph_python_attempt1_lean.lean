-- source fingerprint: b8df999fa63c8d8bca95d2b80f2a6cb7d758f89a0fb159c4a225b71f9a9892c1
-- morph statement hash: 8b0e5ce37ba547a9b1c5599c6da439fd17fb5cbbfeb0cccb2dfc5d3e4ca78077
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T21_thm (a : Int) (b : Int) (c : Int) (h : (a ≤ b)) : ((a + c) ≤ (b + c)) := by
  nlinarith

#check @T21_thm
#print axioms T21_thm

theorem T21_thm_stmt_iff : ((∀ (a : Int), (∀ (b : Int), (∀ (c : Int), ((a ≤ b) → ((a + c) ≤ (b + c))))))) ↔ ((∀ (a : Int), (∀ (b : Int), (∀ (c : Int), ((a ≤ b) → ((a + c) ≤ (b + c))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
