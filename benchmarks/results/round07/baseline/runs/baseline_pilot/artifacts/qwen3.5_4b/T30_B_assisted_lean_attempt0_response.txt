```lean4
import Mathlib.Tactic

theorem conjunction_comm {P Q : Prop} : (P ∧ Q) → (Q ∧ P) := by
  intro ⟨hp, hq⟩
  exact ⟨hq, hp⟩
```