-- source fingerprint: d81d991c8cbb99a1c77ed3116b0a6f7e251a4fdcfe1156086d698ca3d9b0aeb1
-- morph statement hash: 043189a1bb09434bfb0dd66ebffed19cc2c46bdfcf8c75a0dd116ded5270b471
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Operator.Basic

namespace MorphGenerated

theorem research_R7_reverse_triangle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (y : E) : ((|((‖x‖) - (‖y‖))|) ≤ (‖(x - y)‖)) := by
  have h1 : ((|((‖x‖) - (‖y‖))|) ≤ (‖(x - y)‖)) := by
    exact abs_norm_sub_norm_le _ _
  exact h1

#check @research_R7_reverse_triangle
#print axioms research_R7_reverse_triangle

theorem research_R7_reverse_triangle_stmt_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] : ((∀ (x : E), (∀ (y : E), ((|((‖x‖) - (‖y‖))|) ≤ (‖(x - y)‖))))) ↔ ((∀ (x : E), (∀ (y : E), ((|((‖x‖) - (‖y‖))|) ≤ (‖(x - y)‖))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
