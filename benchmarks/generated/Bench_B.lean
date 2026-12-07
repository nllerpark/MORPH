-- source fingerprint: 2d67f903171b3bd2b2b40008c82d00697b57ec898a0acfea73ee2a3623d40581
-- morph statement hash: eb6acf12040572afeb955351e95bda28ef85a5d4279c214e7327c66f0c0d6ee5
-- morph profile: lean4-std
import Std
import MorphRuntime

namespace MorphGenerated

theorem bench_B_real_ineq {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] (a : R) (b : R) : (((2 * a) * b) ≤ ((a ^ 2) + (b ^ 2))) := by
  have h1 : ((0 : R) ≤ ((a - b) ^ 2)) := by
    exact Morph.sq_nonneg ((a - b))
  have h2 : (((a - b) ^ 2) = (((a ^ 2) - ((2 * a) * b)) + (b ^ 2))) := by
    grind
  have h3 : ((0 : R) ≤ (((a ^ 2) - ((2 * a) * b)) + (b ^ 2))) := by
    grind
  have h4 : (((2 * a) * b) ≤ ((a ^ 2) + (b ^ 2))) := by
    grind
  exact h4

#print axioms bench_B_real_ineq

end MorphGenerated
