-- source fingerprint: 1bfa9c62e285c25475337134fe3342010fae1edd3a40fbbf53f81b0f464960ed
-- morph statement hash: ec5fc7025e34ba56de982002516696c1cc6605c7db4431f2891812a83909bde5
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace MorphGenerated

theorem bench_ML_G_spectral_orth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : (E →ₗ[ℝ] E)) (u : E) (v : E) (lam : ℝ) (mu : ℝ) (hsym : (LinearMap.IsSymmetric T)) (hu : ((T u) = (lam • u))) (hv : ((T v) = (mu • v))) (hne : (lam ≠ mu)) : ((inner ℝ u v) = 0) := by
  have h1 : ((inner ℝ (T u) v) = (inner ℝ u (T v))) := by
    first | exact hsym _ _ | (simpa [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right] using hsym) | (rcases lt_or_gt_of_ne hsym with _ | _ <;> nlinarith) | linarith
  have h2 : ((lam * (inner ℝ u v)) = (mu * (inner ℝ u v))) := by
    first | exact h1 _ _ | (simpa [hu, hv, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right] using h1) | (rcases lt_or_gt_of_ne hv with _ | _ <;> nlinarith) | linarith
  have h3 : ((inner ℝ u v) = 0) := by
    first | exact h2 _ _ | (simpa [hne, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right] using h2) | (rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith) | linarith
  exact h3

#check @bench_ML_G_spectral_orth
#print axioms bench_ML_G_spectral_orth

end MorphGenerated
