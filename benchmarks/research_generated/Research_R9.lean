-- source fingerprint: c0f4ef97f86bdcd14d2fa73fb2dd01d6978267ab5a5224997a5225e8f2a70755
-- morph statement hash: 5aa86e654a85aa28bed8be2fba5ea0894316e8ce765853bd239339fd9c07e946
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

theorem research_R9_convergence_linear (f : (Nat → ℝ)) (g : (Nat → ℝ)) (c : ℝ) (L1 : ℝ) (L2 : ℝ) (hf : (Filter.Tendsto f Filter.atTop (nhds L1))) (hg : (Filter.Tendsto g Filter.atTop (nhds L2))) : (Filter.Tendsto (fun k => ((c * (f k)) + (g k))) Filter.atTop (nhds ((c * L1) + L2))) := by
  have h1 : (Filter.Tendsto (fun k => ((c * (f k)) + (g k))) Filter.atTop (nhds ((c * L1) + L2))) := by
    first | exact Filter.Tendsto.add hf hg | exact Filter.Tendsto.mul hf hg | exact (Filter.Tendsto.const_mul _ hf).add hg
  exact h1

#check @research_R9_convergence_linear
#print axioms research_R9_convergence_linear

theorem research_R9_convergence_linear_stmt_iff : ((∀ (f : (Nat → ℝ)), (∀ (g : (Nat → ℝ)), (∀ (c : ℝ), (∀ (L1 : ℝ), (∀ (L2 : ℝ), ((Filter.Tendsto f Filter.atTop (nhds L1)) → ((Filter.Tendsto g Filter.atTop (nhds L2)) → (Filter.Tendsto (fun k => ((c * (f k)) + (g k))) Filter.atTop (nhds ((c * L1) + L2))))))))))) ↔ ((∀ (f : (Nat → ℝ)), (∀ (g : (Nat → ℝ)), (∀ (c : ℝ), (∀ (L1 : ℝ), (∀ (L2 : ℝ), ((Filter.Tendsto f Filter.atTop (nhds L1)) → ((Filter.Tendsto g Filter.atTop (nhds L2)) → (Filter.Tendsto (fun k => ((c * (f k)) + (g k))) Filter.atTop (nhds ((c * L1) + L2))))))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
