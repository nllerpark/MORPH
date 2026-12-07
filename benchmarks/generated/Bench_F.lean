-- source fingerprint: 260d6b7b25ed23add59fe5c66f9903baa4a3de1b9dfce7b0473796b00aa46de3
-- morph statement hash: d6694b77045ac3ca94c060bc159f078fb53d4aeeba6e7a7d8d5b410f0d39c789
-- morph profile: lean4-std
import Std
import MorphRuntime

namespace MorphGenerated

theorem bench_F_implication_conj (P : Prop) (Q : Prop) (h : (P ∧ Q)) : (Q ∧ P) := by
  have h1 : (Q ∧ P) := by
    grind
  exact h1

#print axioms bench_F_implication_conj

end MorphGenerated
