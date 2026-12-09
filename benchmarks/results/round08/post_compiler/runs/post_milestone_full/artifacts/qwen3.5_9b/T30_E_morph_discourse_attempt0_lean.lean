-- source fingerprint: f8c1fc3140cd5ecb65a2f89679c7011015c7e79766d85a23f0c35abfed601de6
-- morph statement hash: d6694b77045ac3ca94c060bc159f078fb53d4aeeba6e7a7d8d5b410f0d39c789
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem ConjunctionCommutativity (P : Prop) (Q : Prop) (h1 : (P ∧ Q)) : (Q ∧ P) := by
  have s1 : P := by
    tauto
  have s2 : Q := by
    tauto
  have h_therefore_1 : (Q ∧ P) := by
    tauto
  exact h_therefore_1

#check @ConjunctionCommutativity
#print axioms ConjunctionCommutativity

theorem ConjunctionCommutativity_stmt_iff : ((∀ (P : Prop), (∀ (Q : Prop), ((P ∧ Q) → (Q ∧ P))))) ↔ ((∀ (P : Prop), (∀ (Q : Prop), ((P ∧ Q) → (Q ∧ P))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
