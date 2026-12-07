-- source fingerprint: 6ee9186b768634f9ca01b449a63bf8bb4749deda37c43ee44b0e840663507ffb
-- morph statement hash: 9d7f3368c6d1c5fa6c01027e7a61f5d5f5c158c14bc91364863a8079d2e0dd68
-- morph profile: lean4-std
import Std
import MorphRuntime

namespace MorphGenerated

theorem bench_L_exact_cert : (((17 ^ 2) + (144 ^ 2)) = (145 ^ 2)) := by
  have h1 : (((17 ^ 2) + (144 ^ 2)) = (145 ^ 2)) := by
    decide
  exact h1

#print axioms bench_L_exact_cert

end MorphGenerated
