import Std

/-!
# MORPH Runtime Library (`MorphRuntime`)

Zero-axiom mathematical support library built strictly on Lean 4's `Init` and `Std`.
Provides:
1. Ordered-field lemmas (`sq_nonneg`, `mul_self_nonneg`, `am_gm_two`, `pos_mul_pos`, `div_pos`, etc.)
   parametric over any linearly ordered field `[Lean.Grind.Field R]` + `Std.IsLinearOrder` + `Lean.Grind.OrderedRing`,
   witnessed non-vacuously by `Rat`.
2. Finite summation (`finSum`, `finSumNat`, `finSumInt`) with inductive lemmas.
3. Exact 2×2 matrices (`Mat2`) with addition, multiplication, transpose, trace, determinant,
   and proved algebraic identities (`det_mul`, `trace_add`, `trace_mul_comm`, `transpose_transpose`, `det_transpose`).
4. Exact computational certificate helpers.

No `sorry`, no `admit`, and no custom axioms are permitted anywhere in this module.
-/

namespace Morph

section FieldIdentities

variable {R : Type} [Lean.Grind.Field R]

theorem sub_sq_expand (a b : R) : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by
  grind

theorem add_sq_expand (a b : R) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  grind

theorem div_mul_cancel {a b : R} (hb : b ≠ (0 : R)) : (a / b) * b = a := by
  grind

end FieldIdentities

section OrderedFieldLemmas

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

omit [Lean.Grind.Field R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] in
theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := by
  rw [Std.LawfulOrderLT.lt_iff] at h
  exact h.1

omit [Lean.Grind.Field R] [Lean.Grind.OrderedRing R] in
theorem lt_of_le_of_ne {a b : R} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  rw [Std.LawfulOrderLT.lt_iff]
  refine ⟨hle, fun hba => hne (Std.IsPartialOrder.le_antisymm a b hle hba)⟩

omit [Lean.Grind.OrderedRing R] in
theorem ne_zero_of_pos {a : R} (ha : (0 : R) < a) : a ≠ (0 : R) := by
  intro h
  rw [h] at ha
  rw [Std.LawfulOrderLT.lt_iff] at ha
  exact ha.2 (Std.IsPreorder.le_refl (0 : R))

theorem mul_nonneg_of_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) :
    (0 : R) ≤ a * b := by
  by_cases ha0 : (0 : R) = a
  · rw [← ha0]; grind
  · have ha_pos : (0 : R) < a := lt_of_le_of_ne ha ha0
    by_cases hb0 : (0 : R) = b
    · rw [← hb0]; grind
    · have hb_pos : (0 : R) < b := lt_of_le_of_ne hb hb0
      have hmul : a * (0 : R) < a * b :=
        Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hb_pos ha_pos
      have h0 : (0 : R) < a * b := by grind
      exact le_of_lt h0

theorem mul_self_nonneg (x : R) : (0 : R) ≤ x * x := by
  rcases Std.IsLinearOrder.le_total (0 : R) x with hx | hx
  · exact mul_nonneg_of_nonneg hx hx
  · have hneg : (0 : R) ≤ -x := by grind
    have hprod : (0 : R) ≤ (-x) * (-x) := mul_nonneg_of_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    rw [← heq]
    exact hprod

theorem sq_nonneg (x : R) : (0 : R) ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  exact mul_self_nonneg x

theorem am_gm_two (a b : R) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h1 : (0 : R) ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have h2 : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := sub_sq_expand a b
  grind

theorem four_mul_le_add_sq (a b : R) : 4 * a * b ≤ (a + b) ^ 2 := by
  have h1 : 2 * a * b ≤ a ^ 2 + b ^ 2 := am_gm_two a b
  have h2 : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := add_sq_expand a b
  grind

theorem sum_sq_nonneg (a b : R) : (0 : R) ≤ a ^ 2 + b ^ 2 := by
  have ha : (0 : R) ≤ a ^ 2 := sq_nonneg a
  have hb : (0 : R) ≤ b ^ 2 := sq_nonneg b
  grind

omit [Std.LawfulOrderLT R] in
theorem pos_mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) :
    (0 : R) < a * b := by
  have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hb ha
  grind

theorem inv_pos_of_pos {a : R} (ha : (0 : R) < a) : (0 : R) < a⁻¹ := by
  have hne : a ≠ 0 := ne_zero_of_pos ha
  have h1 : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hne
  rcases Std.IsLinearOrder.le_total (0 : R) a⁻¹ with hle | hle
  · by_cases h0 : (0 : R) = a⁻¹
    · rw [← h0] at h1
      have h01 : (0 : R) = 1 := by grind
      exact False.elim (Lean.Grind.Field.zero_ne_one h01)
    · exact lt_of_le_of_ne hle h0
  · have hneg : (0 : R) ≤ -a⁻¹ := by grind
    have hprod : (0 : R) ≤ a * (-a⁻¹) := mul_nonneg_of_nonneg (le_of_lt ha) hneg
    have hneg1 : a * (-a⁻¹) = -1 := by grind
    rw [hneg1] at hprod
    have h01 : (0 : R) < (1 : R) := Lean.Grind.OrderedRing.zero_lt_one
    grind

theorem div_pos_of_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) :
    (0 : R) < a / b := by
  have hinv : (0 : R) < b⁻¹ := inv_pos_of_pos hb
  have hmul : (0 : R) < a * b⁻¹ := pos_mul_pos ha hinv
  have hdiv : a / b = a * b⁻¹ := Lean.Grind.Field.div_eq_mul_inv a b
  rw [hdiv]
  exact hmul

/-- Non-vacuity witness: `Rat` inhabits the ordered field assumptions used for `Real` in `lean4-std` mode. -/
theorem ordered_field_nonvacuous :
    (0 : Rat) ≤ ((1 : Rat) - (2 : Rat)) ^ 2 :=
  sq_nonneg ((1 : Rat) - (2 : Rat))

end OrderedFieldLemmas

section IntLemmas

theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    omega

theorem int_am_gm_two (a b : Int) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h1 : (0 : Int) ≤ (a - b) ^ 2 := int_sq_nonneg (a - b)
  grind

end IntLemmas

section FiniteSums

/-- Finite sum `∑_{i=0}^{n} f i` over `Nat`. -/
def finSumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => f 0
  | k + 1 => finSumNat k f + f (k + 1)

@[simp] theorem finSumNat_zero (f : Nat → Nat) : finSumNat 0 f = f 0 := rfl
@[simp] theorem finSumNat_succ (n : Nat) (f : Nat → Nat) :
    finSumNat (n + 1) f = finSumNat n f + f (n + 1) := rfl

/-- Finite sum `∑_{i=0}^{n} f i` over `Int`. -/
def finSumInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => f 0
  | k + 1 => finSumInt k f + f (k + 1)

@[simp] theorem finSumInt_zero (f : Nat → Int) : finSumInt 0 f = f 0 := rfl
@[simp] theorem finSumInt_succ (n : Nat) (f : Nat → Int) :
    finSumInt (n + 1) f = finSumInt n f + f (n + 1) := rfl

/-- Generic finite sum `∑_{i=0}^{n} f i` over any additive type. -/
def finSum {α : Type} [Add α] (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => finSum k f + f (k + 1)

@[simp] theorem finSum_zero {α : Type} [Add α] (f : Nat → α) : finSum 0 f = f 0 := rfl
@[simp] theorem finSum_succ {α : Type} [Add α] (n : Nat) (f : Nat → α) :
    finSum (n + 1) f = finSum n f + f (n + 1) := rfl

theorem gauss_sum_nat (n : Nat) : 2 * finSumNat n (fun i => i) = n * (n + 1) := by
  induction n with
  | zero => simp [finSumNat]
  | succ k ih =>
    simp [finSumNat]
    grind

theorem finSumNat_add (n : Nat) (f g : Nat → Nat) :
    finSumNat n (fun i => f i + g i) = finSumNat n f + finSumNat n g := by
  induction n with
  | zero => simp [finSumNat]
  | succ k ih =>
    simp [finSumNat, ih]
    omega

theorem finSumNat_const (n c : Nat) :
    finSumNat n (fun _ => c) = (n + 1) * c := by
  induction n with
  | zero => simp [finSumNat]
  | succ k ih =>
    simp [finSumNat, ih]
    grind

end FiniteSums

section Matrices

/-- Exact 2×2 matrix over a ring/field `α`. -/
structure Mat2 (α : Type) where
  a11 : α
  a12 : α
  a21 : α
  a22 : α
  deriving Repr, DecidableEq

namespace Mat2

def add {α : Type} [Add α] (A B : Mat2 α) : Mat2 α :=
  ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩

def sub {α : Type} [Sub α] (A B : Mat2 α) : Mat2 α :=
  ⟨A.a11 - B.a11, A.a12 - B.a12, A.a21 - B.a21, A.a22 - B.a22⟩

def mul {α : Type} [Add α] [Mul α] (A B : Mat2 α) : Mat2 α :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21,
   A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21,
   A.a21 * B.a12 + A.a22 * B.a22⟩

def transpose {α : Type} (A : Mat2 α) : Mat2 α :=
  ⟨A.a11, A.a21, A.a12, A.a22⟩

def trace {α : Type} [Add α] (A : Mat2 α) : α :=
  A.a11 + A.a22

def det {α : Type} [Sub α] [Mul α] (A : Mat2 α) : α :=
  A.a11 * A.a22 - A.a12 * A.a21

def id {α : Type} [OfNat α 0] [OfNat α 1] : Mat2 α :=
  ⟨1, 0, 0, 1⟩

instance {α : Type} [Add α] : Add (Mat2 α) := ⟨Mat2.add⟩
instance {α : Type} [Sub α] : Sub (Mat2 α) := ⟨Mat2.sub⟩
instance {α : Type} [Add α] [Mul α] : Mul (Mat2 α) := ⟨Mat2.mul⟩

theorem mul_def {α : Type} [Add α] [Mul α] (A B : Mat2 α) : A * B = Mat2.mul A B := rfl
theorem add_def {α : Type} [Add α] (A B : Mat2 α) : A + B = Mat2.add A B := rfl

theorem det_mul {R : Type} [Lean.Grind.CommRing R] (A B : Mat2 R) :
    det (A * B) = det A * det B := by
  cases A; cases B
  rw [mul_def]
  dsimp [Mat2.mul, Mat2.det]
  grind

theorem trace_add {R : Type} [Lean.Grind.CommRing R] (A B : Mat2 R) :
    trace (A + B) = trace A + trace B := by
  cases A; cases B
  rw [add_def]
  dsimp [Mat2.add, Mat2.trace]
  grind

theorem trace_mul_comm {R : Type} [Lean.Grind.CommRing R] (A B : Mat2 R) :
    trace (A * B) = trace (B * A) := by
  cases A; cases B
  rw [mul_def, mul_def]
  dsimp [Mat2.mul, Mat2.trace]
  grind

theorem transpose_transpose {α : Type} (A : Mat2 α) :
    transpose (transpose A) = A := by
  cases A; rfl

theorem det_transpose {R : Type} [Lean.Grind.CommRing R] (A : Mat2 R) :
    det (transpose A) = det A := by
  cases A
  dsimp [Mat2.transpose, Mat2.det]
  grind

end Mat2

end Matrices

section Certificates

/-- Exact computational certificate witness for decidable propositions. -/
theorem exact_decide {P : Prop} [Decidable P] (h : decide P = true) : P :=
  of_decide_eq_true h

end Certificates

end Morph
