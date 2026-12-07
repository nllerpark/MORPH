-- source fingerprint: c4c1d1f101befcd3321c1718f6e5d84853d8a259b72274e372af8291c237e8ec
-- morph statement hash: a976b2820ec7c474432feadcb18abf238b4b19985f031010075dfed4cc872142
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Complex.Basic

namespace MorphGenerated

theorem bench_ML_N_complex_arith (z : ℂ) (w : ℂ) : ((starRingEnd ℂ (z + w)) = ((starRingEnd ℂ z) + (starRingEnd ℂ w))) := by
  have h1 : ((starRingEnd ℂ (z + w)) = ((starRingEnd ℂ z) + (starRingEnd ℂ w))) := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring
  exact h1

#check @bench_ML_N_complex_arith
#print axioms bench_ML_N_complex_arith

end MorphGenerated
