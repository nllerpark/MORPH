-- source fingerprint: 3fab861f1b6ae45f083c051339bcca8bba97c1387ecbd025418c9ecae47c3fe9
-- morph statement hash: 693545c4ac5cd0f7b89ccb0828f550f320524ac194924a540daa3ba687a6a631
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem QLinIneq (a : Rat) (b : Rat) (h1 : (a ≤ b)) : (((2 * a) + 1) ≤ ((2 * b) + 1)) := by
  nlinarith

#check @QLinIneq
#print axioms QLinIneq

theorem QLinIneq_stmt_iff : ((∀ (a : Rat), (∀ (b : Rat), ((a ≤ b) → (((2 * a) + 1) ≤ ((2 * b) + 1)))))) ↔ ((∀ (a : Rat), (∀ (b : Rat), ((a ≤ b) → (((2 * a) + 1) ≤ ((2 * b) + 1)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
