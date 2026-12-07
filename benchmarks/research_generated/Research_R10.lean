-- source fingerprint: 48eabd8a596b0d14a4a74197b220258ca4cd6fc82414e11878137a8bb14dc1e3
-- morph statement hash: fa91ec45d03d9c47634b9123357d6c421907cc3d989e01326d09495e4d531538
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.ModEq

namespace MorphGenerated

theorem research_R10_congruence_pow (a : Int) (b : Int) (n : Int) (k : Nat) (h : (a ≡ b [ZMOD n])) : ((a ^ k) ≡ (b ^ k) [ZMOD n]) := by
  have h1 : ((a ^ k) ≡ (b ^ k) [ZMOD n]) := by
    exact Int.ModEq.pow _ h
  exact h1

#check @research_R10_congruence_pow
#print axioms research_R10_congruence_pow

theorem research_R10_congruence_pow_stmt_iff : ((∀ (a : Int), (∀ (b : Int), (∀ (n : Int), (∀ (k : Nat), ((a ≡ b [ZMOD n]) → ((a ^ k) ≡ (b ^ k) [ZMOD n]))))))) ↔ ((∀ (a : Int), (∀ (b : Int), (∀ (n : Int), (∀ (k : Nat), ((a ≡ b [ZMOD n]) → ((a ^ k) ≡ (b ^ k) [ZMOD n]))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
