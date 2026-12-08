-- source fingerprint: 9173e1f16bd64ba5cf341a7b93948770ee70fdf33aaf6c5c1224d7d5cac010bd
-- morph statement hash: 7d37e6b771c440924c85ca27763ab1b7e2f60b72757ade6883a4030a6dfde29f
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T40_thm : ((2 ^ 10) < 1025) := by
  nlinarith

#check @T40_thm
#print axioms T40_thm

theorem T40_thm_stmt_iff : (((2 ^ 10) < 1025)) ↔ (((2 ^ 10) < 1025)) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
