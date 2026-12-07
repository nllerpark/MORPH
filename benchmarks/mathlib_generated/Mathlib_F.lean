-- source fingerprint: a7fe63fff044c6dffcd53352bb7f9010a55541364e2690ddd3afab18c8a36b9d
-- morph statement hash: bd47c17da95d25cd9b4c7dc21555037fc6b07b8e7ef84bcd71975e69cdbe270b
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Operator.Basic

namespace MorphGenerated

theorem bench_ML_F_op_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : (F →L[ℝ] G)) (T : (E →L[ℝ] F)) : ((‖(S.comp T)‖) ≤ ((‖S‖) * (‖T‖))) := by
  have h1 : ((‖(S.comp T)‖) ≤ ((‖S‖) * (‖T‖))) := by
    exact ContinuousLinearMap.opNorm_comp_le _ _
  exact h1

#check @bench_ML_F_op_norm
#print axioms bench_ML_F_op_norm

end MorphGenerated
