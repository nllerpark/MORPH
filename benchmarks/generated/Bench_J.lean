-- source fingerprint: dd201a2022f13b3112b4dcf2a943f23368489e9ba03821fd8da337ad6eb39387
-- morph statement hash: 8bfd8183be3a60b214a7625bfffccd1c284ed4a39dcaf53ec094d4c2032e8e5e
-- morph profile: lean4-std
import Std
import MorphRuntime

namespace MorphGenerated

theorem bench_J_induction (n : Nat) : ((2 * (Morph.finSumNat n (fun i => i))) = (n * (n + 1))) := by
  induction n with
  | zero =>
    have h0 : ((2 * (Morph.finSumNat 0 (fun i => i))) = (0 * (0 + 1))) := by
      simp [Morph.finSumNat] <;> grind
    exact h0
  | succ k ih =>
    have h_step : ((2 * (Morph.finSumNat (k + 1) (fun i => i))) = ((k + 1) * ((k + 1) + 1))) := by
      simp [Morph.finSumNat] <;> grind
    exact h_step

#print axioms bench_J_induction

end MorphGenerated
