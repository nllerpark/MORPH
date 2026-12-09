-- source fingerprint: ca07b159f0e2092907073a6c8a1ba98c9f4f59b8b19bc9331ef021c4de20f02a
-- morph statement hash: 3baea6068ed119be7a8d3998e95291e86961e5664b04d26f376224e0228f7b17
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem T36_thm : (((5 ^ 2) + (12 ^ 2)) = (13 ^ 2)) := by
  have h1 : (((5 ^ 2) + (12 ^ 2)) = (13 ^ 2)) := by
    decide
  exact h1

#check @T36_thm
#print axioms T36_thm

theorem T36_thm_stmt_iff : ((((5 ^ 2) + (12 ^ 2)) = (13 ^ 2))) ↔ ((((5 ^ 2) + (12 ^ 2)) = (13 ^ 2))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
