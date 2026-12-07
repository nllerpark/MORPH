-- source fingerprint: df296cdf5cec44d857689049e471aefbcf1d1b8245d4fb127bbc90b1aaa17713
-- morph statement hash: 3b452fa0e7b6add624e23323380f416836c0c21b1e7eed807c7978d7c59da2da
-- morph profile: lean4-std
import Std
import MorphRuntime

namespace MorphGenerated

theorem bench_G_case_analysis {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] (x : R) : ((0 : R) ≤ (x ^ 2)) := by
  by_cases hpos : ((0 : R) ≤ x)
  ·
    have h_mul : ((0 : R) ≤ (x * x)) := by
      exact Morph.mul_nonneg_of_nonneg hpos hpos
    have h_res : ((0 : R) ≤ (x ^ 2)) := by
      grind
    exact h_res
  ·
    have hneg : ¬ ((0 : R) ≤ x) := hpos
    have h_neg : ((0 : R) ≤ (-x)) := by
      grind
    have h_mul2 : ((0 : R) ≤ ((-x) * (-x))) := by
      exact Morph.mul_nonneg_of_nonneg h_neg h_neg
    have h_res2 : ((0 : R) ≤ (x ^ 2)) := by
      grind
    exact h_res2

#print axioms bench_G_case_analysis

end MorphGenerated
