-- source fingerprint: 51cdef1d872e8f178a3c00decddd1f2b826af60b97add08aa896433468fecbd9
-- morph statement hash: 2219fe70bffc178a18e7396f858b82b8bf370b3bf4b390303315407c84353c1f
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

namespace MorphGenerated

theorem bench_ML_B_matrix_det (n : Nat) (A : Matrix (Fin n) (Fin n) Int) (B : Matrix (Fin n) (Fin n) Int) : ((Matrix.det (A * B)) = ((Matrix.det A) * (Matrix.det B))) := by
  have h1 : ((Matrix.det (A * B)) = ((Matrix.det A) * (Matrix.det B))) := by
    simp [Matrix.det_mul]
  exact h1

#check @bench_ML_B_matrix_det
#print axioms bench_ML_B_matrix_det

end MorphGenerated
