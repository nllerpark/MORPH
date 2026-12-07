-- source fingerprint: d2ef88654ed787370718c2a5b58367b64f4f43244c9f90e2b6ea59486078d882
-- morph statement hash: 7f3848e3c79f495792e70e6a6b41723731a3998b96c152c179c3ff18e2a2062f
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Complex.Basic

namespace MorphGenerated

theorem bench_ML_H5_complex_diff_sq (z : ℂ) (w : ℂ) : (((z + w) * (z - w)) = ((z ^ 2) - (w ^ 2))) := by
  have h1 : (((z + w) * (z - w)) = ((z ^ 2) - (w ^ 2))) := by
    ring
  exact h1

#check @bench_ML_H5_complex_diff_sq
#print axioms bench_ML_H5_complex_diff_sq

end MorphGenerated
