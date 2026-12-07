-- source fingerprint: d6c0adb68a24dd2d37b8bcb7a9bc29ddd4a1b665c22188a6e58e7c689015815d
-- morph statement hash: 8bfd8183be3a60b214a7625bfffccd1c284ed4a39dcaf53ec094d4c2032e8e5e
-- morph profile: lean4-std
import Std
import MorphRuntime

namespace MorphGenerated

theorem bench_I_finite_sums (n : Nat) : ((2 * (Morph.finSumNat n (fun i => i))) = (n * (n + 1))) := by
  have h1 : ((2 * (Morph.finSumNat n (fun i => i))) = (n * (n + 1))) := by
    exact Morph.gauss_sum_nat n
  exact h1

#print axioms bench_I_finite_sums

end MorphGenerated
