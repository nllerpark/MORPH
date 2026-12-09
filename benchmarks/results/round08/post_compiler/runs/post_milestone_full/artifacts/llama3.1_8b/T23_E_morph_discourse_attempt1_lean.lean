-- source fingerprint: 21ac71cbfbb1f69352a4c0115bf03ea5ae57b2977c4846f1e10472e956ae2499
-- morph statement hash: ed9500b4a70771a745e9cbd2910c278eab31ec9d33b5f8160c83060aaf6ef87a
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem NaturalNumberMonotonicity (a : Nat) (b : Nat) (h1 : (a ≤ b)) : (((3 * a) + 2) ≤ ((3 * b) + 5)) := by
  nlinarith

#check @NaturalNumberMonotonicity
#print axioms NaturalNumberMonotonicity

theorem NaturalNumberMonotonicity_stmt_iff : ((∀ (a : Nat), (∀ (b : Nat), ((a ≤ b) → (((3 * a) + 2) ≤ ((3 * b) + 5)))))) ↔ ((∀ (a : Nat), (∀ (b : Nat), ((a ≤ b) → (((3 * a) + 2) ≤ ((3 * b) + 5)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
