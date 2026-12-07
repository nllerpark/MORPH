-- source fingerprint: c9adcd28c528f81f25bc549f3c7c25a5fecb71ec48df81503e99a642d6bda09a
-- morph statement hash: fd99489e1f684953157f4b0f3068fec3030e519d9e74730e85b4f13490f2ee24
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

namespace MorphGenerated

theorem research_R4_psd_gram (n : Nat) (A : Matrix (Fin n) (Fin n) ℝ) : (Matrix.PosSemidef ((Matrix.conjTranspose A) * A)) := by
  have h1 : (Matrix.PosSemidef ((Matrix.conjTranspose A) * A)) := by
    exact Matrix.posSemidef_conjTranspose_mul_self _
  exact h1

#check @research_R4_psd_gram
#print axioms research_R4_psd_gram

theorem research_R4_psd_gram_stmt_iff : ((∀ (n : Nat), (∀ (A : Matrix (Fin n) (Fin n) ℝ), (Matrix.PosSemidef ((Matrix.conjTranspose A) * A))))) ↔ ((∀ (n : Nat), (∀ (A : Matrix (Fin n) (Fin n) ℝ), (Matrix.PosSemidef ((Matrix.conjTranspose A) * A))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
