-- source fingerprint: c45d7858c500601cfe69b54553d32679f498ebecbcbc7747730836ad294ef579
-- morph statement hash: f1a0c4c71ef62e56e8d2c3272ed022520de06a658ba8ddf17d84f492e522e233
-- morph profile: lean4-std
import Std
import MorphRuntime

namespace MorphGenerated

theorem bench_H_theorem_composition {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] (a : R) (b : R) : (((4 * a) * b) ≤ ((a + b) ^ 2)) := by
  have h1 : (((2 * a) * b) ≤ ((a ^ 2) + (b ^ 2))) := by
    exact Morph.am_gm_two a b
  have h2 : (((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2))) := by
    exact Morph.add_sq_expand a b
  have h3 : (((4 * a) * b) ≤ ((a + b) ^ 2)) := by
    grind
  exact h3

#print axioms bench_H_theorem_composition

end MorphGenerated
