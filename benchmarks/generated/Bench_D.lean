-- source fingerprint: a6b7085ae5fcc1f168e3250b8a859755a60e001f00f54218045ec1f27ffe392f
-- morph statement hash: 8926654c5a9480a61ab930e80a752ebc17d4d6685f7750cfd2536a06f493e806
-- morph profile: lean4-std
import Std
import MorphRuntime

namespace MorphGenerated

theorem bench_D_integer_arith (n : Int) : (((2 * n) + 1) ≠ (2 * n)) := by
  have h1 : (((2 * n) + 1) ≠ (2 * n)) := by
    omega
  exact h1

#print axioms bench_D_integer_arith

end MorphGenerated
