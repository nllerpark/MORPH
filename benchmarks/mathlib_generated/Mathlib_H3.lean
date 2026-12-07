-- source fingerprint: 3499286699d69d55b279e474a68d5a82353844b5bcdb0b8925070e08462ae189
-- morph statement hash: d264fabe0b96c03cdf1393b6c1a5865bf97c1608f1a0a652b179620d2be8271a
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

theorem bench_ML_H3_continuous_add (f : (ℝ → ℝ)) (g : (ℝ → ℝ)) (hf : (Continuous f)) (hg : (Continuous g)) : (Continuous (fun x => ((f x) + (g x)))) := by
  have h1 : (Continuous (fun x => ((f x) + (g x)))) := by
    first | exact Continuous.add hf hg | exact Continuous.mul hf hg | fun_prop
  exact h1

#check @bench_ML_H3_continuous_add
#print axioms bench_ML_H3_continuous_add

end MorphGenerated
