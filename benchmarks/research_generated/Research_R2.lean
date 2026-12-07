-- source fingerprint: 575cf4f15b212b1825ec51987e8f62b46db892d43231d0cfd1e7bef16f2d0fcb
-- morph statement hash: febc2fddf9a9d54a5139f25458ca1297c5844033126794508fc5fe9278a3a689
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

theorem research_R2_orth_decomp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection] (x : E) : (x = ((K.starProjection x) + (x - (K.starProjection x)))) := by
  have h1 : (x = ((K.starProjection x) + (x - (K.starProjection x)))) := by
    first | abel | simp [Submodule.starProjection_eq_self_iff, Submodule.starProjection_apply_mem]
  exact h1

#check @research_R2_orth_decomp
#print axioms research_R2_orth_decomp

end MorphGenerated
