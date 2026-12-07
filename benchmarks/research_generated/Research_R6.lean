-- source fingerprint: 18923e5df2832d199633b22db84d4d440133ffe490fd53991d5e96d9e3bfd2da
-- morph statement hash: d79d956e28a88a076d1a2777c116b94caefe79a3ee1a1c2798c379fc8e5a12ee
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

namespace MorphGenerated

theorem research_R6_det_transpose_mul (n : Nat) (A : Matrix (Fin n) (Fin n) Int) (B : Matrix (Fin n) (Fin n) Int) : ((Matrix.det ((Matrix.transpose A) * B)) = ((Matrix.det A) * (Matrix.det B))) := by
  have h1 : ((Matrix.det ((Matrix.transpose A) * B)) = ((Matrix.det A) * (Matrix.det B))) := by
    simp [Matrix.det_mul, Matrix.det_transpose]
  exact h1

#check @research_R6_det_transpose_mul
#print axioms research_R6_det_transpose_mul

theorem research_R6_det_transpose_mul_stmt_iff : ((∀ (n : Nat), (∀ (A : Matrix (Fin n) (Fin n) Int), (∀ (B : Matrix (Fin n) (Fin n) Int), ((Matrix.det ((Matrix.transpose A) * B)) = ((Matrix.det A) * (Matrix.det B))))))) ↔ ((∀ (n : Nat), (∀ (A : Matrix (Fin n) (Fin n) Int), (∀ (B : Matrix (Fin n) (Fin n) Int), ((Matrix.det ((Matrix.transpose A) * B)) = ((Matrix.det A) * (Matrix.det B))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
