-- Mini multi-lemma Lean 4 file for Level 6 project exposition & synchronization

theorem step_shift (a b : Int) (h : a ≤ b) : a + 1 ≤ b + 1 := by
  omega

theorem shifted_transitivity (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a + 1 ≤ c + 1 := by
  have s1 := step_shift a b h1
  have s2 := step_shift b c h2
  omega

theorem exact_triple_cert : (3 : Int) ^ 2 + 4 ^ 2 = 5 ^ 2 := by
  decide
