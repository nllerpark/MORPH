import Std

/-!
# MORPH Information Theory, Semantic Sufficiency, Zero-Loss Compression & MDL

Formalizes with explicit probability/channel models (never using entropy as metaphor):
1. `det_preservation_implies_zero_risk_loss`: Deterministic semantic preservation implies
   zero Bayes-risk loss / PRISM decision sufficiency for every finite distribution.
2. `sufficiency_not_logical_validity`: Counterexample proving statistical sufficiency on
   the support of a distribution does NOT establish logical validity.
3. `fin_pigeonhole` & `zero_distortion_cardinality_bound`: Exact zero-distortion coding
   cardinality lower bound (`k ≥ m`).
4. `mdl_amortized_dominance` & `mdl_overhead_counterexample`: Exact MDL corpus break-even
   theorem AND counterexample when small-corpus compiler overhead dominates.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

namespace Morph.Information

/-! ## 1. Deterministic Semantic Preservation Implies Decision Sufficiency -/

def expectedLoss {α M A : Type} (sem : α → M) (ℓ : M → A → Rat)
    (w : List (α × Rat)) (π : α → A) : Rat :=
  w.foldl (fun acc p => acc + p.2 * ℓ (sem p.1) (π p.1)) 0

def DetSemPreserving {X Z M : Type} (sem : X → M) (enc : X → Z) (dec : Z → M) : Prop :=
  ∀ x : X, dec (enc x) = sem x

theorem det_preservation_implies_zero_risk_loss {X Z M A : Type}
    (sem : X → M) (enc : X → Z) (dec : Z → M)
    (hpres : DetSemPreserving sem enc dec)
    (ℓ : M → A → Rat) (w : List (X × Rat)) (δ : M → A) :
    expectedLoss sem ℓ w (fun x => δ (dec (enc x))) =
    expectedLoss sem ℓ w (fun x => δ (sem x)) := by
  have hfun : (fun x => δ (dec (enc x))) = (fun x => δ (sem x)) := by
    funext x
    rw [hpres x]
  rw [hfun]

/-! ## 2. Counterexample: Statistical Sufficiency on Support ≠ Logical Validity -/

theorem sufficiency_not_logical_validity :
    ∃ (sem : Bool → Bool) (enc : Bool → Bool) (dec : Bool → Bool)
      (w : List (Bool × Rat)) (ℓ : Bool → Bool → Rat),
      (expectedLoss sem ℓ w (fun x => dec (enc x)) = expectedLoss sem ℓ w sem) ∧
      ¬ DetSemPreserving sem enc dec := by
  refine ⟨id, (fun _ => true), id, [(true, 1)], (fun m a => if m = a then 0 else 1), ?_, ?_⟩
  · simp [expectedLoss]
  · intro h
    have hfalse := h false
    simp [id] at hfalse

/-! ## 3. Zero-Distortion Semantic Compression Lower Bound -/

theorem fin_pigeonhole :
    ∀ (n k : Nat) (f : Fin n → Fin k), Function.Injective f → n ≤ k := by
  intro n
  induction n with
  | zero => intro _ _ _; omega
  | succ n ih =>
    intro k f hfinj
    cases k with
    | zero =>
      exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
    | succ k' =>
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let yLast : Fin (k' + 1) := f last
      have hne_last : ∀ (i : Fin n), (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 ≠ yLast.1 := by
        intro i hv
        have heq : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = last :=
          hfinj (Fin.ext hv)
        have hval : i.1 = n := congrArg Fin.val heq
        omega
      let f' : Fin n → Fin k' := fun i =>
        let yi := f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        if hlt : yi.1 < yLast.1 then
          ⟨yi.1, by omega⟩
        else
          ⟨yi.1 - 1, by
            have hne := hne_last i
            omega⟩
      have hf'_inj : Function.Injective f' := by
        intro i j hij
        dsimp [f'] at hij
        split at hij <;> split at hij
        · have hv := congrArg Fin.val hij
          dsimp at hv
          have hfij : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
            hfinj (Fin.ext hv)
          have hvi := congrArg Fin.val hfij
          dsimp at hvi
          exact Fin.ext hvi
        · have hv := congrArg Fin.val hij
          dsimp at hv
          have hnj := hne_last j
          omega
        · have hv := congrArg Fin.val hij
          dsimp at hv
          have hni := hne_last i
          omega
        · have hv := congrArg Fin.val hij
          dsimp at hv
          have hni := hne_last i
          have hnj := hne_last j
          have heqv : (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 = (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1 := by omega
          have hfij : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
            hfinj (Fin.ext heqv)
          have hvi := congrArg Fin.val hfij
          dsimp at hvi
          exact Fin.ext hvi
      have hle := ih k' f' hf'_inj
      omega

theorem zero_distortion_cardinality_bound {X : Type} {m k : Nat}
    (sem : X → Fin m) (enc : X → Fin k) (dec : Fin k → Fin m)
    (hsurj : ∀ y : Fin m, ∃ x : X, sem x = y)
    (hzero : DetSemPreserving sem enc dec) :
    m ≤ k := by
  let g : Fin m → Fin k := fun y => enc (Classical.choose (hsurj y))
  have hginj : Function.Injective g := by
    intro y1 y2 heq
    have h1 : dec (g y1) = y1 := by
      dsimp [g]
      rw [hzero, Classical.choose_spec (hsurj y1)]
    have h2 : dec (g y2) = y2 := by
      dsimp [g]
      rw [hzero, Classical.choose_spec (hsurj y2)]
    rw [← h1, ← h2, heq]
  exact fin_pigeonhole m k g hginj

/-! ## 4. Minimum Description Length (MDL) Amortized Cost & Overhead Counterexample -/

def totalMDL (L_fixed c_per_thm N : Nat) : Nat :=
  L_fixed + N * c_per_thm

theorem mdl_amortized_dominance
    (L_fixed c_morph c_direct N : Nat)
    (hsave : c_morph < c_direct)
    (hbreak : L_fixed < N * (c_direct - c_morph)) :
    totalMDL L_fixed c_morph N < totalMDL 0 c_direct N := by
  unfold totalMDL
  have hadd : c_morph + (c_direct - c_morph) = c_direct := by omega
  have hmul : N * c_direct = N * c_morph + N * (c_direct - c_morph) := by
    calc N * c_direct
        = N * (c_morph + (c_direct - c_morph)) := by rw [hadd]
      _ = N * c_morph + N * (c_direct - c_morph) := Nat.mul_add N c_morph (c_direct - c_morph)
  omega

theorem mdl_overhead_counterexample :
    ∃ (L_fixed c_morph c_direct N : Nat),
      c_morph < c_direct ∧
      totalMDL 0 c_direct N < totalMDL L_fixed c_morph N := by
  refine ⟨700, 100, 150, 5, by omega, ?_⟩
  decide

end Morph.Information
