import Mathlib.Tactic

theorem conjunction_left_projection : ∀ (P Q : Prop), (P ∧ Q) → P :=
by tauto