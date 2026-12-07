-- source fingerprint: 7a7296c3428e9bceeee1370b8ff2cfa3b355613e8ef73b219f914bcf19e52934
-- morph statement hash: 25b4ae7dfd8ef1a20fc95033444f6931e200ecc58e36d17f9665985e671d68d1
-- morph profile: lean4-std
import Std
import MorphRuntime

namespace MorphGenerated

theorem bench_A_poly_identity {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] (a : R) (b : R) : (((a - b) ^ 2) = (((a ^ 2) - ((2 * a) * b)) + (b ^ 2))) := by
  have h1 : (((a - b) ^ 2) = (((a ^ 2) - ((2 * a) * b)) + (b ^ 2))) := by
    grind
  exact h1

#print axioms bench_A_poly_identity

end MorphGenerated
