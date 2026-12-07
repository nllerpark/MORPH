-- External Lean 4 theorem for bidirectional round-trip verification

theorem chain_bound (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  omega
