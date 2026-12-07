-- source fingerprint: c6366989138d81068f049996ccc01578a5c1f5d3ace754dd3d5befee303b8668
-- morph statement hash: 33806283dfd8a8d0e866736cfdbf03166bd76b9e8b80f548b87ec1d19e48962c
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace MorphGenerated

theorem research_R1_hilbert_parallelogram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : E) (y : E) : ((((‖(x + y)‖) ^ 2) + ((‖(x - y)‖) ^ 2)) = ((2 * ((‖x‖) ^ 2)) + (2 * ((‖y‖) ^ 2)))) := by
  have h1 : ((((‖(x + y)‖) ^ 2) + ((‖(x - y)‖) ^ 2)) = ((2 * ((‖x‖) ^ 2)) + (2 * ((‖y‖) ^ 2)))) := by
    simpa [mul_add] using parallelogram_law_with_norm ℝ _ _
  exact h1

#check @research_R1_hilbert_parallelogram
#print axioms research_R1_hilbert_parallelogram

theorem research_R1_hilbert_parallelogram_stmt_iff {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : ((∀ (x : E), (∀ (y : E), ((((‖(x + y)‖) ^ 2) + ((‖(x - y)‖) ^ 2)) = ((2 * ((‖x‖) ^ 2)) + (2 * ((‖y‖) ^ 2))))))) ↔ ((∀ (x : E), (∀ (y : E), ((((‖(x + y)‖) ^ 2) + ((‖(x - y)‖) ^ 2)) = ((2 * ((‖x‖) ^ 2)) + (2 * ((‖y‖) ^ 2))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
