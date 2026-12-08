-- source fingerprint: 21eec163323eeb14da505aa6767a022f7d4a43b8d35c5d04d0ead64e052288c4
-- morph statement hash: 6e20fd58b6ed5435628bd4dcb65c738ea6be0e659c5e9733f778e7232ab010e6
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem ConjunctionAssociativity (P : Prop) (Q : Prop) (R : Prop) (h1 : ((P ∧ Q) ∧ R)) : (P ∧ (Q ∧ R)) := by
  have s2 : R := by
    tauto
  have s1 : (P ∧ Q) := by
    tauto
  have s3 : P := by
    tauto
  have s4 : Q := by
    tauto
  have h_therefore_1 : (P ∧ (Q ∧ R)) := by
    tauto
  exact h_therefore_1

#check @ConjunctionAssociativity
#print axioms ConjunctionAssociativity

theorem ConjunctionAssociativity_stmt_iff : ((∀ (P : Prop), (∀ (Q : Prop), (∀ (R : Prop), (((P ∧ Q) ∧ R) → (P ∧ (Q ∧ R))))))) ↔ ((∀ (P : Prop), (∀ (Q : Prop), (∀ (R : Prop), (((P ∧ Q) ∧ R) → (P ∧ (Q ∧ R))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
