import Mathlib.Data.Real.Basic

theorem nonnegativity_of_square : ∀ x : ℝ, 0 ≤ x ^ 2 := by
  intro x
  -- The square of any real number is equal to the product of the number with itself.
  -- We use the property that for any real number a, a * a >= 0.
  have h : x ^ 2 = x * x := by simp [pow_two]
  rw [h]
  -- Apply the lemma `mul_self_nonneg` which states that for any real number a, a * a >= 0.
  exact mul_self_nonneg x