-- source fingerprint: 16f8ed19adc2c7dec6d5065892105667fc1e9dd6756005c22ed93ec8af9c7125
-- morph statement hash: 4111471223929c7eb35f07260d0758a63b64d507504c0df6efb9784f42ab35fb
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

namespace MorphGenerated

theorem bench_ML_D_cauchy_schwarz {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) (y : E) : ((|(inner ℝ x y)|) ≤ ((‖x‖) * (‖y‖))) := by
  have h1 : ((|(inner ℝ x y)|) ≤ ((‖x‖) * (‖y‖))) := by
    exact abs_real_inner_le_norm _ _
  exact h1

#check @bench_ML_D_cauchy_schwarz
#print axioms bench_ML_D_cauchy_schwarz

end MorphGenerated
