-- source fingerprint: d417b634279061feed86f5ff05ea63b6b9eeacd0f7d4524b1c57ede2a6717c44
-- morph statement hash: f10d2b22f6e4f1247b95cab23ed6520e77613d07c9aa1e263c6803cf2677f0fa
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T37_thm : (((8 ^ 2) + (15 ^ 2)) = (17 ^ 2)) := by
  nlinarith

#check @T37_thm
#print axioms T37_thm

theorem T37_thm_stmt_iff : ((((8 ^ 2) + (15 ^ 2)) = (17 ^ 2))) ↔ ((((8 ^ 2) + (15 ^ 2)) = (17 ^ 2))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
