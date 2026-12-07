-- source fingerprint: 5538f90679301dbf28f427f46e1752aa8307571d3c03ccf354f51c4c03b952ae
-- morph statement hash: ab366804fb0fe2946210145558badb9c22a05f951a19edc4f1bca081b39dbc85
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Operator.Basic

namespace MorphGenerated

theorem research_R3_op_triangle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : (E →L[ℝ] F)) (T : (E →L[ℝ] F)) : ((‖(S + T)‖) ≤ ((‖S‖) + (‖T‖))) := by
  have h1 : ((‖(S + T)‖) ≤ ((‖S‖) + (‖T‖))) := by
    first | exact ContinuousLinearMap.le_opNorm _ _ | exact norm_add_le _ _
  exact h1

#check @research_R3_op_triangle
#print axioms research_R3_op_triangle

theorem research_R3_op_triangle_stmt_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] : ((∀ (S : (E →L[ℝ] F)), (∀ (T : (E →L[ℝ] F)), ((‖(S + T)‖) ≤ ((‖S‖) + (‖T‖)))))) ↔ ((∀ (S : (E →L[ℝ] F)), (∀ (T : (E →L[ℝ] F)), ((‖(S + T)‖) ≤ ((‖S‖) + (‖T‖)))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
