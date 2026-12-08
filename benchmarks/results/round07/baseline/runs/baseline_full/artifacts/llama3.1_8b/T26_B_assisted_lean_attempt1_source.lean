import data.int.basic

theorem successor_witness_exists {x : ℤ} : ∃ y : ℤ, y = x + 1 :=
by exact ⟨x + 1, rfl⟩