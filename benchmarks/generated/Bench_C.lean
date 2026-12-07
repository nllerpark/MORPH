-- source fingerprint: 23eb8e8c632fd3af9b510a0baf5cc9637ea6e87f88dc0880d15955d403702429
-- morph statement hash: 61b5c723c5b73ead3adebe02a3589b29356cd72aa3fb6c2c05c26e3fabf8fd9e
-- morph profile: lean4-std
import Std
import MorphRuntime

namespace MorphGenerated

theorem bench_C_rational_arith (a : Rat) (b : Rat) (hb : (b ≠ (0 : Rat))) : (((a / b) * b) = a) := by
  have h1 : (((a / b) * b) = a) := by
    grind
  exact h1

#print axioms bench_C_rational_arith

end MorphGenerated
