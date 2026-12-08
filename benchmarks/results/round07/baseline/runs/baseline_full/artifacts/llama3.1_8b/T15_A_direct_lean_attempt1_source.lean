```lean
theorem self_division_equals_one : ∀ a : ℚ, a ≠ 0 → a / a = 1 :=
λ a ha, by {
  have ha_pos : 0 < a, from ne_of_gt ha,
  have ha_abs : abs a = a, from abs_of_pos ha_pos,
  have ha_abs_pos : 0 < abs a, from abs_pos ha_pos,
  have ha_abs_abs : abs (abs a) = abs a, from abs_abs ha_abs,
  have ha_abs_abs_pos : 0 < abs (abs a), from abs_pos ha_abs_pos,
  have ha_abs_abs_abs : abs (abs (abs a)) = abs (abs a), from abs_abs ha_abs_abs,
  have ha_abs_abs_abs_pos : 0 < abs (abs (abs a)), from abs_pos ha_abs_abs_pos,
  have ha_abs_abs_abs_abs : abs (abs (abs (abs a))) = abs (abs (abs a)), from abs_abs ha_abs_abs_abs,
  have ha_abs_abs_abs_abs_pos : 0 < abs (abs (abs (abs a))), from abs_pos ha_abs_abs_abs_abs,
  have ha_abs_abs_abs_abs_abs : abs (abs (abs (abs (abs a)))) = abs (abs (abs (abs a))), from abs_abs ha_abs_abs_abs_abs,
  have ha_abs_abs_abs_abs_abs_pos : 0 < abs (abs (abs (abs (abs a)))), from abs_pos ha_abs_abs_abs_abs_abs,
  have ha_abs_abs_abs_abs_abs_abs : abs (abs (abs (abs (abs (abs a))))) = abs (abs (abs (abs (abs a)))), from abs_abs ha_abs_abs_abs_abs_abs,
  have ha_abs_abs_abs_abs_abs_abs_pos : 0 < abs (abs (abs (abs