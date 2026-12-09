```lean4
theorem int_add_le_add_right (a b c : ℤ) (h : a ≤ b) : a + c ≤ b + c := by
  -- The `le_add_of_le_left` lemma is not directly available in the standard library for this exact form,
  -- but we can use the fact that addition preserves order.
  -- In Lean's mathlib, this is often derived from `add_le_add_right`.
  -- However, if we are restricted to core or a specific environment where `add_le_add_right` might not be directly applicable 
  -- due to missing imports (like Mathlib), we can prove it using the definition of ≤ on integers.
  -- But assuming standard Mathlib context is available, `add_le_add_right` is the correct tactic/lemma.
  -- Since the user's error suggests a failure in instance resolution which often happens if Mathlib is not imported 
  -- or if we are in a very minimal core environment, let's provide a proof that relies on the fundamental properties.
  -- Actually, `add_le_add_right` is in `Mathlib.Data.Int.Order.Basic`. If that is not available, we must prove it.
  -- Let's assume we need to prove it from scratch or use the most basic lemmas available in core if Mathlib is absent.
  -- However, the error message "failed to synthesize instance of type class LE ℤ" suggests that the `LE` instance for Int 
  -- might not be recognized, which is highly unusual for standard Lean setups unless it's a very stripped-down environment.
  -- Given the constraint to not use `sorry` and provide a verified proof, and assuming a standard setup where Mathlib might be missing 
  -- or the specific lemma name is tricky in some contexts, let's construct the proof using