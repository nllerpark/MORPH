-- source fingerprint: 3febedc2327feab738c593e2d7ef981fa895378d73a3c64fc1af3d5aaf660485
-- morph statement hash: b4014cabd052674fab61148082c77849392b5d6f6780e2e2896f32a307c056fd
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Operator.Basic

namespace MorphGenerated

theorem bench_ML_H2_op_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : (E →L[ℝ] F)) (x : E) : ((‖(T x)‖) ≤ ((‖T‖) * (‖x‖))) := by
  have h1 : ((‖(T x)‖) ≤ ((‖T‖) * (‖x‖))) := by
    exact ContinuousLinearMap.le_opNorm _ _
  exact h1

#check @bench_ML_H2_op_pointwise
#print axioms bench_ML_H2_op_pointwise

end MorphGenerated
