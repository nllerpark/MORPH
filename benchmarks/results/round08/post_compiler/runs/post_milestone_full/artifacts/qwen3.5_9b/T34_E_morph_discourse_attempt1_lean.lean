-- source fingerprint: 1bcc3c134ee6639b68236b4eeb293bdbca84fe77e67023572ba4fd1907d17185
-- morph statement hash: 6e20fd58b6ed5435628bd4dcb65c738ea6be0e659c5e9733f778e7232ab010e6
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem ConjunctionAssociativity (P : Prop) (Q : Prop) (R : Prop) (h1 : ((P ∧ Q) ∧ R)) : (P ∧ (Q ∧ R)) := by
  have s1 : P := by
    tauto
  have s2 : Q := by
    tauto
  have s3 : R := by
    tauto
  have h_therefore_1 : (P ∧ (Q ∧ R)) := by
    tauto
  exact h_therefore_1

#check @ConjunctionAssociativity
#print axioms ConjunctionAssociativity

theorem ConjunctionAssociativity_stmt_iff : ((∀ (P : Prop), (∀ (Q : Prop), (∀ (R : Prop), (((P ∧ Q) ∧ R) → (P ∧ (Q ∧ R))))))) ↔ ((∀ (P : Prop), (∀ (Q : Prop), (∀ (R : Prop), (((P ∧ Q) ∧ R) → (P ∧ (Q ∧ R))))))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
