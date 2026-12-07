-- source fingerprint: 4f3332683580b6a183f0fcc9c2be89644ccd70e13efb1ae356aa521795570911
-- morph statement hash: a73cd5e12912ce7eb3daa745884704e81b744bbef781f523918c1cb7f74d2dfe
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

namespace MorphGenerated

theorem bench_ML_A_linear_map {V : Type} [AddCommGroup V] [Module ℝ V] {W : Type} [AddCommGroup W] [Module ℝ W] (T : (V →ₗ[ℝ] W)) (a : ℝ) (b : ℝ) (x : V) (y : V) : ((T ((a • x) + (b • y))) = ((a • (T x)) + (b • (T y)))) := by
  have h1 : ((T ((a • x) + (b • y))) = ((a • (T x)) + (b • (T y)))) := by
    simp [map_add, map_smul]
  exact h1

#check @bench_ML_A_linear_map
#print axioms bench_ML_A_linear_map

end MorphGenerated
