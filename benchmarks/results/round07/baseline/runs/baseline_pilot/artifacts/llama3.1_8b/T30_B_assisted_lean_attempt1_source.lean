import Mathlib.Tactic.Tauto

theorem conj_comm {P Q : Prop} : (P ∧ Q) → (Q ∧ P) :=
  intro ⟨hp, hq⟩; exact ⟨hq, hp⟩