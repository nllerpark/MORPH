theorem struct_01_lemma_a (a b : Int) (h : a ≤ b) : a + 1 ≤ b + 1 := by omega
theorem struct_02_lemma_b (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : a + 1 ≤ c + 1 := by
  have s1 := struct_01_lemma_a a b h1
  have s2 := struct_01_lemma_a b c h2
  omega
theorem struct_03_chain_3 (a b c d : Int) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) : a ≤ d := by
  have h12 : a ≤ c := by omega
  omega
theorem struct_04_case_sign (x : Int) : x ≥ 0 ∨ x < 0 :=
  Classical.byCases (p := x ≥ 0) (fun h => Or.inl h) (fun h => Or.inr (by omega))
theorem struct_05_nested_cases (x y : Int) : (x ≥ 0 ∨ x < 0) ∧ (y ≥ 0 ∨ y < 0) :=
  And.intro (struct_04_case_sign x) (struct_04_case_sign y)
theorem struct_06_ind_add_zero (n : Nat) : n + 0 = n :=
  Nat.rec rfl (fun k ih => congrArg Nat.succ ih) n
theorem struct_07_ind_zero_add (n : Nat) : 0 + n = n :=
  Nat.rec rfl (fun k ih => congrArg Nat.succ ih) n
theorem struct_08_eq_chain (a b c : Int) (h1 : a = b) (h2 : b = c) : a = c :=
  Eq.trans h1 h2
theorem struct_09_eq_symm (a b : Int) (h : a = b) : b = a :=
  Eq.symm h
theorem struct_10_nested_quant (a : Int) : ∀ x : Int, ∃ y : Int, x + y = a :=
  fun x => Exists.intro (a - x) (by omega)
theorem struct_11_contra (P Q : Prop) (hp : P) (hnp : ¬ P) : Q :=
  absurd hp hnp
theorem struct_12_iff_symm (P Q : Prop) (h : P ↔ Q) : Q ↔ P :=
  Iff.intro h.mpr h.mp
theorem struct_13_and_assoc (P Q R : Prop) (h : (P ∧ Q) ∧ R) : P ∧ (Q ∧ R) :=
  And.intro h.1.1 (And.intro h.1.2 h.2)
theorem struct_14_or_assoc (P Q R : Prop) (h : (P ∨ Q) ∨ R) : P ∨ (Q ∨ R) :=
  Or.elim h (fun hpq => Or.elim hpq Or.inl (fun hq => Or.inr (Or.inl hq))) (fun hr => Or.inr (Or.inr hr))
theorem struct_15_dup_subproof (a b : Int) (ha : a ≥ 0) (hb : b ≥ 0) : a + b + a + b ≥ 0 := by
  have s1 : a + b ≥ 0 := by omega
  have s2 : a + b ≥ 0 := by omega
  omega
theorem struct_16_nat_sub_hazard (n : Nat) : n - n = 0 := Nat.sub_self n
theorem struct_17_int_div_hazard (a : Int) : a / 1 = a := Int.ediv_one a
theorem struct_18_comp_cert_large : (17 : Int) ^ 2 + 144 ^ 2 = 145 ^ 2 := by decide
theorem struct_19_exists_pair (x : Int) : ∃ y : Int, x + y = 10 := Exists.intro (10 - x) (by omega)
theorem struct_20_let_binding (x : Int) (hx : x ≥ 1) : x + x ≥ 2 :=
  let h1 : x + 1 ≥ 2 := by omega
  by omega
