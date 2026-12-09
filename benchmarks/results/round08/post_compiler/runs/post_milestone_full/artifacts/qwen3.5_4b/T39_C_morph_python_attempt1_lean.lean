-- source fingerprint: 72a013a1888b2273d0c92c725ca8c63a94749855bb94aa8740f8b50f9420b09f
-- morph statement hash: e042a4ccc731c9162810c4b5d0d8e8536b910f79e6ec0bdbc930b092f2caac47
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T39_thm : ((((3 ^ 3) + (4 ^ 3)) + (5 ^ 3)) = (6 ^ 3)) := by
  have h1 : ((((3 ^ 3) + (4 ^ 3)) + (5 ^ 3)) = (6 ^ 3)) := by
    decide
  exact h1

#check @T39_thm
#print axioms T39_thm

theorem T39_thm_stmt_iff : (((((3 ^ 3) + (4 ^ 3)) + (5 ^ 3)) = (6 ^ 3))) ↔ (((((3 ^ 3) + (4 ^ 3)) + (5 ^ 3)) = (6 ^ 3))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
