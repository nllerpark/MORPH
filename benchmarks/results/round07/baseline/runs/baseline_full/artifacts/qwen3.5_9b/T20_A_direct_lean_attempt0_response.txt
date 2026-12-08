```lean
theorem int_succ_lt_self_add_one (n : ℤ) : n < n + 1 := by
  -- Use the built-in lemma `lt_of_le_of_ne` or directly use properties of integers.
  -- In Lean's mathlib, this is often derived from the fact that 0 < 1 and addition preserves order.
  -- We can use `lt_add_one` which is a standard lemma for natural numbers, but for integers we need to be careful.
  -- Actually, for integers, we can use the fact that if a ≤ b then a < b + 1 if a ≠ b? No.
  -- Let's use the definition of < on integers and properties of addition.
  -- Alternatively, we can use `lt_add_one` if it exists for Int, but let's prove it from basics or use existing lemmas.
  -- In mathlib, there is `Int.lt_add_one`. Let's check if we can use that.
  -- If not, we can derive it using `le_of_lt` and properties of order.
  -- Actually, the most direct way in Lean with mathlib is to use `lt_add_one` for Int.
  -- But since the problem asks for a complete proof without relying on potentially obscure lemmas if possible,
  -- let's try to use basic properties. However, in standard mathlib, `Int.lt_add_one` is available.
  -- To be safe and self-contained as much as possible within standard library assumptions:
  -- We know that for any integer n, n ≤ n + 1 (by definition of addition and order).
  -- And we need to show n ≠ n + 1.
  -- Suppose n = n + 1. Then subtracting n from both sides gives 0 =