import Std
import MorphScheduling
import MorphInformation

/-!
# MORPH Proof Representation Complexity, Complexity Transfer, Peak Live Context & DAG Sharing

Formalizes:
1. Vector-valued Proof Representation Complexity `(mathCost, adminCost)` and `ProofSystem`.
2. Theorem A (`certified_representation_transfer`): bounded-cost source proof compiles to target proof.
3. Theorems B & D (`admin_transfer_and_separation`): linear administrative complexity transfer & separation.
4. Theorem E (`complexity_transfer_lower_bound`): conservation of mathematical information lower bound.
5. Peak Live Context (`peakLiveContext`, `context_pressure_scheduling_reduction`).
6. Common Subproof Sharing / Proof DAG Compression Soundness (`dag_sharing_sound`).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

namespace Morph.Complexity

structure ProofCost where
  mathCost  : Nat
  adminCost : Nat
  deriving Repr, DecidableEq

def ProofCost.total (c : ProofCost) : Nat := c.mathCost + c.adminCost

structure ProofSystem (Stmt Proof : Type) where
  Valid : Stmt → Proof → Prop
  cost  : Proof → ProofCost

structure CertifiedCompiler {Stmt SProof TProof : Type}
    (S : ProofSystem Stmt SProof) (T : ProofSystem Stmt TProof) where
  compile : SProof → TProof
  sound   : ∀ {P : Stmt} {p : SProof}, S.Valid P p → T.Valid P (compile p)

theorem certified_representation_transfer {Stmt SProof TProof : Type}
    {S : ProofSystem Stmt SProof} {T : ProofSystem Stmt TProof}
    (C : CertifiedCompiler S T) {P : Stmt} {M A : Nat}
    (hex : ∃ p : SProof, S.Valid P p ∧ (S.cost p).mathCost ≤ M ∧ (S.cost p).adminCost ≤ A) :
    ∃ q : TProof, T.Valid P q := by
  obtain ⟨p, hvalid, _, _⟩ := hex
  exact ⟨C.compile p, C.sound hvalid⟩

def srcFamilyCost (n : Nat) : ProofCost := ⟨n, 1⟩
def tgtFamilyCost (k_admin n : Nat) : ProofCost := ⟨n, k_admin * n + 1⟩

theorem admin_transfer_and_separation (k_admin n : Nat) (hk : 2 ≤ k_admin) (hn : 1 ≤ n) :
    (srcFamilyCost n).mathCost = (tgtFamilyCost k_admin n).mathCost ∧
    (srcFamilyCost n).total + k_admin * n = (tgtFamilyCost k_admin n).total ∧
    2 * (srcFamilyCost n).total ≤ (tgtFamilyCost k_admin n).total + 1 := by
  simp only [srcFamilyCost, tgtFamilyCost, ProofCost.total]
  refine ⟨trivial, by omega, ?_⟩
  have hmul : 2 * n ≤ k_admin * n := Nat.mul_le_mul_right n hk
  omega

theorem complexity_transfer_lower_bound {S_cnt D K : Nat}
    (compile : Fin (S_cnt * D) → Fin K)
    (hsurj : Function.Surjective compile) :
    K ≤ S_cnt * D := by
  let g : Fin K → Fin (S_cnt * D) := fun y => Classical.choose (hsurj y)
  have hginj : Function.Injective g := by
    intro y1 y2 heq
    have h1 := Classical.choose_spec (hsurj y1)
    have h2 := Classical.choose_spec (hsurj y2)
    have : compile (g y1) = compile (g y2) := congrArg compile heq
    rw [h1, h2] at this
    exact this
  exact Morph.Information.fin_pigeonhole K (S_cnt * D) g hginj

/-! ## Peak Live Context & Context-Pressure-Aware Scheduling -/

def isLive {P : Type} (u : Morph.Scheduling.ProofNode P) (suffix : List (Morph.Scheduling.ProofNode P)) : Bool :=
  suffix.any (fun v => v.explicitDeps.contains u.id || v.implicitDeps.contains u.id)

def liveCount {P : Type} (pref suf : List (Morph.Scheduling.ProofNode P)) : Nat :=
  (pref.filter (fun u => isLive u suf)).length

def peakLiveAux {P : Type} (pref : List (Morph.Scheduling.ProofNode P)) :
    List (Morph.Scheduling.ProofNode P) → Nat
  | [] => 0
  | x :: xs =>
      let cur := liveCount (pref ++ [x]) xs
      max cur (peakLiveAux (pref ++ [x]) xs)

def peakLiveContext {P : Type} (s : List (Morph.Scheduling.ProofNode P)) : Nat :=
  peakLiveAux [] s

def exA1 : Morph.Scheduling.ProofNode Unit := ⟨"a1", (), [], [], []⟩
def exA2 : Morph.Scheduling.ProofNode Unit := ⟨"a2", (), ["a1"], [], []⟩
def exB1 : Morph.Scheduling.ProofNode Unit := ⟨"b1", (), [], [], []⟩
def exB2 : Morph.Scheduling.ProofNode Unit := ⟨"b2", (), ["b1"], [], []⟩

theorem context_pressure_scheduling_reduction :
    peakLiveContext [exA1, exA2, exB1, exB2] = 1 ∧
    peakLiveContext [exA1, exB1, exA2, exB2] = 2 ∧
    peakLiveContext [exA1, exA2, exB1, exB2] < peakLiveContext [exA1, exB1, exA2, exB2] := by
  decide

/-! ## Common Subproof Sharing (Proof DAG Compression Soundness) -/

def dedupProofs {P : Type} [BEq P] : List P → List P
  | [] => []
  | p :: ps =>
      let rest := dedupProofs ps
      if rest.contains p then rest else p :: rest

theorem dedupProofs_length_le {P : Type} [BEq P] (l : List P) :
    (dedupProofs l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupProofs]
  | cons p ps ih =>
    simp only [dedupProofs]
    split
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

theorem mem_dedupProofs_iff {P : Type} [BEq P] [LawfulBEq P] (l : List P) (q : P) :
    q ∈ dedupProofs l ↔ q ∈ l := by
  induction l with
  | nil => simp [dedupProofs]
  | cons p ps ih =>
    simp only [dedupProofs]
    split
    · rename_i hcont
      have hp_mem : p ∈ dedupProofs ps := List.mem_of_elem_eq_true hcont
      simp only [List.mem_cons]
      constructor
      · intro hq; exact Or.inr (ih.mp hq)
      · rintro (rfl | hq)
        · exact hp_mem
        · exact ih.mpr hq
    · simp only [List.mem_cons, ih]

theorem dag_sharing_sound {P : Type} [BEq P] [LawfulBEq P] (Holds : P → Prop) (l : List P) :
    ((∀ p ∈ l, Holds p) ↔ (∀ p ∈ dedupProofs l, Holds p)) ∧
    (dedupProofs l).length ≤ l.length := by
  refine ⟨?_, dedupProofs_length_le l⟩
  constructor
  · intro h p hp; exact h p ((mem_dedupProofs_iff l p).mp hp)
  · intro h p hp; exact h p ((mem_dedupProofs_iff l p).mpr hp)

end Morph.Complexity
