-- External human-written Lean 4 file (zero MORPH annotations)

theorem human_exists_witness (x : Int) : ∃ y : Int, x + y = 0 :=
  Exists.intro (-x) (by omega)

theorem human_and_comm (P Q : Prop) (h : P ∧ Q) : Q ∧ P :=
  And.intro h.right h.left

theorem human_classical_dichotomy (x : Int) : x ≥ 0 ∨ x < 0 :=
  Classical.byCases (p := x ≥ 0) (fun h => Or.inl h) (fun h => Or.inr (by omega))
