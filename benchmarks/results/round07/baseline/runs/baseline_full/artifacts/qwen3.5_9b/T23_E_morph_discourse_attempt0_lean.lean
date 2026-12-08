-- source fingerprint: 1f6d44b32f11c87b2edd66ca39526987322b70a13356750ba42f1c0ced7ec4a4
-- morph statement hash: ed9500b4a70771a745e9cbd2910c278eab31ec9d33b5f8160c83060aaf6ef87a
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem nat_monotonicity_inequality (a : Nat) (b : Nat) (h1 : (a ≤ b)) : (((3 * a) + 2) ≤ ((3 * b) + 5)) := by
  have s1 : (((3 * a) + 2) ≤ ((3 * b) + 2)) := by
    omega
  have h_therefore_1 : (((3 * a) + 2) ≤ ((3 * b) + 5)) := by
    omega
  exact h_therefore_1

#check @nat_monotonicity_inequality
#print axioms nat_monotonicity_inequality

theorem nat_monotonicity_inequality_stmt_iff : ((∀ (a : Nat), (∀ (b : Nat), ((a ≤ b) → (((3 * a) + 2) ≤ ((3 * b) + 5)))))) ↔ ((∀ (a : Nat), (∀ (b : Nat), ((a ≤ b) → (((3 * a) + 2) ≤ ((3 * b) + 5)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
