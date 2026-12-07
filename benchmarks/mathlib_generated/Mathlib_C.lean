-- source fingerprint: 2c4452c7d32e68288b8ff87b75c8534bffd4ac6b7f1e66719c12ba9424cf58cb
-- morph statement hash: 1f52b133593e6990126811e09965feb47cb791b2e8aec1377f028b4603240d88
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

namespace MorphGenerated

theorem bench_ML_C_inner_product {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) (y : E) (z : E) : ((inner ℝ (x + y) z) = ((inner ℝ x z) + (inner ℝ y z))) := by
  have h1 : ((inner ℝ (x + y) z) = ((inner ℝ x z) + (inner ℝ y z))) := by
    simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm] <;> ring
  exact h1

#check @bench_ML_C_inner_product
#print axioms bench_ML_C_inner_product

end MorphGenerated
