import Mathlib.Data.Rat.Defs

theorem rational_linear_inequality : ∀ (a b : ℚ), a ≤ b → 2 * a + 1 ≤ 2 * b + 1 := by
  intro a b h
  have h₁ : 2 * a ≤ 2 * b := by
    -- Use the fact that multiplication by a positive number preserves inequality
    linarith [h]
  -- Add 1 to both sides of the inequality
  linarith [h₁]