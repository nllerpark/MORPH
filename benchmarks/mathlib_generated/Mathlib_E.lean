-- source fingerprint: 4dcec2422540e7abf9ef0db142d8e3c6fefa4acc5a2c54d59a55f0b8105cda39
-- morph statement hash: 501004c1f568104d585a9e094f8ea21e9407152bc5ce53ecb6ebbf1a8d281896
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace MorphGenerated

theorem bench_ML_E_orth_proj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection] (x : E) (y : E) : ((inner ℝ (K.starProjection x) y) = (inner ℝ x (K.starProjection y))) := by
  have h1 : ((inner ℝ (K.starProjection x) y) = (inner ℝ x (K.starProjection y))) := by
    simpa using Submodule.starProjection_isSymmetric _ _ _
  exact h1

#check @bench_ML_E_orth_proj
#print axioms bench_ML_E_orth_proj

end MorphGenerated
