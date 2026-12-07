-- source fingerprint: 0367f401f067b13b2f20dc337f553a02bfa040145d9d99f1091315b5b953f814
-- morph statement hash: ba0fda89b1934419a1ba308ed34728c9524de90321e08d1dedbd99818b8b6b65
-- morph profile: lean4-std
import Std
import MorphRuntime

namespace MorphGenerated

theorem bench_E_quantified (x : Int) : (∃ (y : Int), ((x + y) = (0 : Int))) := by
  have h1 : (∃ (y : Int), ((x + y) = (0 : Int))) := by
    refine ⟨(-x), ?_⟩
    grind
  exact h1

#print axioms bench_E_quantified

end MorphGenerated
