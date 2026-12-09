```lean
theorem int_succ_lt_self_add_one (n : ℤ) : n < n + 1 := by
  -- Use the built-in lemma `lt_of_le_of_ne` or directly use properties of integers.
  -- In Lean's mathlib, this is often derived from the fact that 0 < 1 and addition preserves order.
  -- We can use `lt_add_one` which is a standard lemma for natural numbers, but for integers we need to be careful.
  -- Actually, for integers, we have `Int.lt_add_one`. Let's verify if it exists or derive it.
  -- Since the problem asks for a complete proof without axioms, we should rely on basic properties.
  -- The most direct way in Lean 4 with mathlib is to use `lt_add_one` if available, but let's construct it from basics if needed.
  -- However, `Int.lt_add_one` is a standard lemma in mathlib. We can use it directly.
  -- But to be absolutely self-contained and "verified" without assuming library lemmas that might not be obvious:
  -- We know that for any integer n, n + 1 - n = 1, and 1 > 0.
  -- By definition of < on integers (which is based on order on naturals via embedding or direct definition),
  -- a < b iff ∃ k : ℕ, k ≠ 0 ∧ a + k = b.
  -- Here, n + 1 - n = 1, and 1 is a positive natural number (as an integer).
  -- So there exists k = 1 such that n + k = n + 1 and k > 0.
  -- Thus n < n + 1.

  -- Let's use the standard