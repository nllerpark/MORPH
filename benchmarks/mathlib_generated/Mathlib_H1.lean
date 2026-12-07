-- source fingerprint: 55de3347f194d5dc5ed8365456f2efd0758502ca523631adccb1b8887e8feeaf
-- morph statement hash: 77ddd64c6ef430946de0ed4d160be658d4bbe91fe969dad8eb89b01e23d2612e
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

namespace MorphGenerated

theorem bench_ML_H1_trace_comm (n : Nat) (A : Matrix (Fin n) (Fin n) Int) (B : Matrix (Fin n) (Fin n) Int) : ((Matrix.trace (A * B)) = (Matrix.trace (B * A))) := by
  have h1 : ((Matrix.trace (A * B)) = (Matrix.trace (B * A))) := by
    first | exact Matrix.trace_mul_comm _ _ | simp [Matrix.trace_add, Matrix.trace_transpose]
  exact h1

#check @bench_ML_H1_trace_comm
#print axioms bench_ML_H1_trace_comm

end MorphGenerated
