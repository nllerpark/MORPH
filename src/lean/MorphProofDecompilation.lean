import Std

/-!
# MORPH Round 5 — Curry–Howard Proof-Term Decompilation (`Morph.Decomp`)

Formalizes proof-term reconstruction from typed lambda/Curry–Howard proof terms
(`LeanProofTerm`, `LeanTyped Γ p P`) into scoped natural-deduction derivations
(`NDDeriv`, `NDValid Γ d P`), preserving binder identity, hypothesis scope,
branch-local assumptions, and referenced external theorems.

Proves (zero `sorry`, zero `admit`, zero custom axioms):
- **Theorem B (`proof_decompilation_soundness`)**: `LeanTyped Γ p P → NDValid Γ (decompileProof p) P`
- **Theorem G (`decompile_scope_preservation`)**: Branch-local assumptions in case/disjunction
  elimination are discharged when leaving the branch and never pollute the outer context `Γ`.
- **Theorem H (`compositional_decompilation`)**: Decompilation commutes compositionally with
  implication elimination, conjunction introduction, and branch elimination.
-/

namespace Morph.Decomp

/-- Propositional / logical formula skeleton for Curry–Howard proof-term decompilation. -/
inductive LProp where
  | atom   : String → LProp
  | pTrue  : LProp
  | pFalse : LProp
  | pNot   : LProp → LProp
  | pAnd   : LProp → LProp → LProp
  | pOr    : LProp → LProp → LProp
  | pImp   : LProp → LProp → LProp
  deriving Repr, DecidableEq

/-- Verified proof-term AST mirroring Curry–Howard / Lean core proof constructors. -/
inductive LeanProofTerm where
  | hyp      : Nat → LeanProofTerm
  | triv     : LeanProofTerm
  | lam      : LProp → LeanProofTerm → LeanProofTerm
  | app      : LeanProofTerm → LeanProofTerm → LeanProofTerm
  | andIntro : LeanProofTerm → LeanProofTerm → LeanProofTerm
  | andLeft  : LeanProofTerm → LeanProofTerm
  | andRight : LeanProofTerm → LeanProofTerm
  | orInl    : LProp → LeanProofTerm → LeanProofTerm
  | orInr    : LProp → LeanProofTerm → LeanProofTerm
  | orElim   : LeanProofTerm → LeanProofTerm → LeanProofTerm → LeanProofTerm
  | exfalso  : LProp → LeanProofTerm → LeanProofTerm
  | emCase   : LProp → LeanProofTerm → LeanProofTerm → LeanProofTerm
  | thmRef   : String → LProp → LeanProofTerm
  deriving Repr, DecidableEq

/-- Library of verified external theorem declarations (axiomatically valid in environment). -/
abbrev ThmEnv := String → LProp → Prop

/-- Typing judgment `Γ ⊢_Lean p : P` (De Bruijn indexed context `Γ : List LProp`). -/
inductive LeanTyped (env : ThmEnv) : List LProp → LeanProofTerm → LProp → Prop where
  | tHyp {Γ : List LProp} {i : Nat} {P : LProp} :
      Γ[i]? = some P → LeanTyped env Γ (.hyp i) P
  | tTriv {Γ : List LProp} :
      LeanTyped env Γ .triv .pTrue
  | tLam {Γ : List LProp} {A B : LProp} {body : LeanProofTerm} :
      LeanTyped env (A :: Γ) body B → LeanTyped env Γ (.lam A body) (.pImp A B)
  | tApp {Γ : List LProp} {A B : LProp} {f a : LeanProofTerm} :
      LeanTyped env Γ f (.pImp A B) → LeanTyped env Γ a A → LeanTyped env Γ (.app f a) B
  | tAndIntro {Γ : List LProp} {A B : LProp} {p q : LeanProofTerm} :
      LeanTyped env Γ p A → LeanTyped env Γ q B → LeanTyped env Γ (.andIntro p q) (.pAnd A B)
  | tAndLeft {Γ : List LProp} {A B : LProp} {p : LeanProofTerm} :
      LeanTyped env Γ p (.pAnd A B) → LeanTyped env Γ (.andLeft p) A
  | tAndRight {Γ : List LProp} {A B : LProp} {p : LeanProofTerm} :
      LeanTyped env Γ p (.pAnd A B) → LeanTyped env Γ (.andRight p) B
  | tOrInl {Γ : List LProp} {A B : LProp} {p : LeanProofTerm} :
      LeanTyped env Γ p A → LeanTyped env Γ (.orInl B p) (.pOr A B)
  | tOrInr {Γ : List LProp} {A B : LProp} {p : LeanProofTerm} :
      LeanTyped env Γ p B → LeanTyped env Γ (.orInr A p) (.pOr A B)
  | tOrElim {Γ : List LProp} {A B C : LProp} {d p1 p2 : LeanProofTerm} :
      LeanTyped env Γ d (.pOr A B) →
      LeanTyped env (A :: Γ) p1 C →
      LeanTyped env (B :: Γ) p2 C →
      LeanTyped env Γ (.orElim d p1 p2) C
  | tExfalso {Γ : List LProp} {C : LProp} {p : LeanProofTerm} :
      LeanTyped env Γ p .pFalse → LeanTyped env Γ (.exfalso C p) C
  | tEmCase {Γ : List LProp} {A C : LProp} {p1 p2 : LeanProofTerm} :
      LeanTyped env (A :: Γ) p1 C →
      LeanTyped env ((.pNot A) :: Γ) p2 C →
      LeanTyped env Γ (.emCase A p1 p2) C
  | tThmRef {Γ : List LProp} {name : String} {P : LProp} :
      env name P → LeanTyped env Γ (.thmRef name P) P

/-- Scoped natural-deduction derivation tree (target of proof-term decompilation). -/
inductive NDDeriv where
  | useHyp    : Nat → NDDeriv
  | trivTrue  : NDDeriv
  | assumeImp : LProp → NDDeriv → NDDeriv
  | modusPon  : NDDeriv → NDDeriv → NDDeriv
  | pairAnd   : NDDeriv → NDDeriv → NDDeriv
  | projAndL  : NDDeriv → NDDeriv
  | projAndR  : NDDeriv → NDDeriv
  | injOrL    : LProp → NDDeriv → NDDeriv
  | injOrR    : LProp → NDDeriv → NDDeriv
  | casesOr   : NDDeriv → NDDeriv → NDDeriv → NDDeriv
  | absurd    : LProp → NDDeriv → NDDeriv
  | classical : LProp → NDDeriv → NDDeriv → NDDeriv
  | citeThm   : String → LProp → NDDeriv
  deriving Repr, DecidableEq

/-- Independent validity judgment for scoped natural-deduction derivations. -/
inductive NDValid (env : ThmEnv) : List LProp → NDDeriv → LProp → Prop where
  | vHyp {Γ : List LProp} {i : Nat} {P : LProp} :
      Γ[i]? = some P → NDValid env Γ (.useHyp i) P
  | vTriv {Γ : List LProp} :
      NDValid env Γ .trivTrue .pTrue
  | vAssume {Γ : List LProp} {A B : LProp} {d : NDDeriv} :
      NDValid env (A :: Γ) d B → NDValid env Γ (.assumeImp A d) (.pImp A B)
  | vMP {Γ : List LProp} {A B : LProp} {df da : NDDeriv} :
      NDValid env Γ df (.pImp A B) → NDValid env Γ da A → NDValid env Γ (.modusPon df da) B
  | vPair {Γ : List LProp} {A B : LProp} {d1 d2 : NDDeriv} :
      NDValid env Γ d1 A → NDValid env Γ d2 B → NDValid env Γ (.pairAnd d1 d2) (.pAnd A B)
  | vProjL {Γ : List LProp} {A B : LProp} {d : NDDeriv} :
      NDValid env Γ d (.pAnd A B) → NDValid env Γ (.projAndL d) A
  | vProjR {Γ : List LProp} {A B : LProp} {d : NDDeriv} :
      NDValid env Γ d (.pAnd A B) → NDValid env Γ (.projAndR d) B
  | vInjL {Γ : List LProp} {A B : LProp} {d : NDDeriv} :
      NDValid env Γ d A → NDValid env Γ (.injOrL B d) (.pOr A B)
  | vInjR {Γ : List LProp} {A B : LProp} {d : NDDeriv} :
      NDValid env Γ d B → NDValid env Γ (.injOrR A d) (.pOr A B)
  | vCasesOr {Γ : List LProp} {A B C : LProp} {dd d1 d2 : NDDeriv} :
      NDValid env Γ dd (.pOr A B) →
      NDValid env (A :: Γ) d1 C →
      NDValid env (B :: Γ) d2 C →
      NDValid env Γ (.casesOr dd d1 d2) C
  | vAbsurd {Γ : List LProp} {C : LProp} {d : NDDeriv} :
      NDValid env Γ d .pFalse → NDValid env Γ (.absurd C d) C
  | vClassical {Γ : List LProp} {A C : LProp} {d1 d2 : NDDeriv} :
      NDValid env (A :: Γ) d1 C →
      NDValid env ((.pNot A) :: Γ) d2 C →
      NDValid env Γ (.classical A d1 d2) C
  | vCite {Γ : List LProp} {name : String} {P : LProp} :
      env name P → NDValid env Γ (.citeThm name P) P

/-- Deterministic Curry–Howard proof-term decompiler `D(p)`. -/
def decompileProof : LeanProofTerm → NDDeriv
  | .hyp i          => .useHyp i
  | .triv           => .trivTrue
  | .lam A b        => .assumeImp A (decompileProof b)
  | .app f a        => .modusPon (decompileProof f) (decompileProof a)
  | .andIntro p q   => .pairAnd (decompileProof p) (decompileProof q)
  | .andLeft p      => .projAndL (decompileProof p)
  | .andRight p     => .projAndR (decompileProof p)
  | .orInl B p      => .injOrL B (decompileProof p)
  | .orInr A p      => .injOrR A (decompileProof p)
  | .orElim d p1 p2 => .casesOr (decompileProof d) (decompileProof p1) (decompileProof p2)
  | .exfalso C p    => .absurd C (decompileProof p)
  | .emCase A p1 p2 => .classical A (decompileProof p1) (decompileProof p2)
  | .thmRef n P     => .citeThm n P

/-- Recompiler from natural-deduction derivation back to Lean proof term. -/
def recompileND : NDDeriv → LeanProofTerm
  | .useHyp i         => .hyp i
  | .trivTrue         => .triv
  | .assumeImp A d    => .lam A (recompileND d)
  | .modusPon df da   => .app (recompileND df) (recompileND da)
  | .pairAnd d1 d2    => .andIntro (recompileND d1) (recompileND d2)
  | .projAndL d       => .andLeft (recompileND d)
  | .projAndR d       => .andRight (recompileND d)
  | .injOrL B d       => .orInl B (recompileND d)
  | .injOrR A d       => .orInr A (recompileND d)
  | .casesOr dd d1 d2 => .orElim (recompileND dd) (recompileND d1) (recompileND d2)
  | .absurd C d       => .exfalso C (recompileND d)
  | .classical A d1 d2 => .emCase A (recompileND d1) (recompileND d2)
  | .citeThm n P      => .thmRef n P

/-- **Theorem B (Proof Decompilation Soundness)**:
    Every verified Curry–Howard proof term decompiles to a valid scoped natural-deduction
    derivation establishing the exact same proposition under the exact same context `Γ`. -/
theorem proof_decompilation_soundness {env : ThmEnv} {Γ : List LProp} {p : LeanProofTerm} {P : LProp}
    (ht : LeanTyped env Γ p P) :
    NDValid env Γ (decompileProof p) P := by
  induction ht with
  | tHyp h => exact .vHyp h
  | tTriv => exact .vTriv
  | tLam _ ih => exact .vAssume ih
  | tApp _ _ ihf iha => exact .vMP ihf iha
  | tAndIntro _ _ ih1 ih2 => exact .vPair ih1 ih2
  | tAndLeft _ ih => exact .vProjL ih
  | tAndRight _ ih => exact .vProjR ih
  | tOrInl _ ih => exact .vInjL ih
  | tOrInr _ ih => exact .vInjR ih
  | tOrElim _ _ _ ihd ih1 ih2 => exact .vCasesOr ihd ih1 ih2
  | tExfalso _ ih => exact .vAbsurd ih
  | tEmCase _ _ ih1 ih2 => exact .vClassical ih1 ih2
  | tThmRef h => exact .vCite h

/-- Soundness of recompiling a valid `NDDeriv` back into a verified Lean proof term. -/
theorem recompileND_sound {env : ThmEnv} {Γ : List LProp} {d : NDDeriv} {P : LProp}
    (hv : NDValid env Γ d P) :
    LeanTyped env Γ (recompileND d) P := by
  induction hv with
  | vHyp h => exact .tHyp h
  | vTriv => exact .tTriv
  | vAssume _ ih => exact .tLam ih
  | vMP _ _ ihf iha => exact .tApp ihf iha
  | vPair _ _ ih1 ih2 => exact .tAndIntro ih1 ih2
  | vProjL _ ih => exact .tAndLeft ih
  | vProjR _ ih => exact .tAndRight ih
  | vInjL _ ih => exact .tOrInl ih
  | vInjR _ ih => exact .tOrInr ih
  | vCasesOr _ _ _ ihd ih1 ih2 => exact .tOrElim ihd ih1 ih2
  | vAbsurd _ ih => exact .tExfalso ih
  | vClassical _ _ ih1 ih2 => exact .tEmCase ih1 ih2
  | vCite h => exact .tThmRef h

/-- **Theorem H (Compositional Decompilation)**:
    Decompiling composite proof terms equals composing the decompiled subderivations. -/
theorem compositional_decompilation (f a p1 p2 d : LeanProofTerm) :
    decompileProof (.app f a) = .modusPon (decompileProof f) (decompileProof a) ∧
    decompileProof (.andIntro p1 p2) = .pairAnd (decompileProof p1) (decompileProof p2) ∧
    decompileProof (.orElim d p1 p2) = .casesOr (decompileProof d) (decompileProof p1) (decompileProof p2) :=
  ⟨rfl, rfl, rfl⟩

/-- **Theorem G (Scope Preservation & Branch Discharge)**:
    Decompiling a classical case split keeps branch assumptions strictly inside their child
    scopes `(A :: Γ)` and `(¬A :: Γ)`, leaving the outer context `Γ` unchanged. -/
theorem decompile_scope_preservation {env : ThmEnv} {Γ : List LProp} {A C : LProp}
    {p1 p2 : LeanProofTerm}
    (h1 : LeanTyped env (A :: Γ) p1 C)
    (h2 : LeanTyped env ((.pNot A) :: Γ) p2 C) :
    NDValid env Γ (decompileProof (.emCase A p1 p2)) C :=
  .vClassical (proof_decompilation_soundness h1) (proof_decompilation_soundness h2)

end Morph.Decomp
