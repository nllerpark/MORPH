-- source fingerprint: a0feb2e730317a078173bec2a6fb6356ac5705d00274597e6899494c37ee0733
-- morph statement hash: 18b5b157ab98d902bd13a6817664f10e96909a63ca3182d4aa5a71ddc6dd169f
-- morph profile: lean-mathlib
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace MorphGenerated

theorem conj_left_proj (P : Prop) (Q : Prop) (h1 : (P ∧ Q)) : P := by
  have h_therefore_1 : P := by
    tauto
  exact h_therefore_1

#check @conj_left_proj
#print axioms conj_left_proj

theorem conj_left_proj_stmt_iff : ((∀ (P : Prop), (∀ (Q : Prop), ((P ∧ Q) → P)))) ↔ ((∀ (P : Prop), (∀ (Q : Prop), ((P ∧ Q) → P)))) := by
  first | exact Iff.rfl | rfl | (constructor <;> intro h <;> exact h)

end MorphGenerated
