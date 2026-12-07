-- source fingerprint: 3e50f4b96e65c238b365961dc4718c7747a4a7a7c64f7fb407ffad7f7b66d6ef
-- morph statement hash: 9c10648aa509b068f4142293e514860ce7514e18fce545131828016d3aec31ef
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Basic

namespace MorphGenerated

theorem bench_ML_K_limits (f : (Nat → ℝ)) (g : (Nat → ℝ)) (L1 : ℝ) (L2 : ℝ) (hf : (Filter.Tendsto f Filter.atTop (nhds L1))) (hg : (Filter.Tendsto g Filter.atTop (nhds L2))) : (Filter.Tendsto (fun k => ((f k) + (g k))) Filter.atTop (nhds (L1 + L2))) := by
  have h1 : (Filter.Tendsto (fun k => ((f k) + (g k))) Filter.atTop (nhds (L1 + L2))) := by
    first | exact Filter.Tendsto.add hf hg | exact Filter.Tendsto.mul hf hg
  exact h1

#check @bench_ML_K_limits
#print axioms bench_ML_K_limits

end MorphGenerated
