import Std
import MorphCertValidator

/-!
# MORPH Round 5 — Reverse Mathematical Semantics (`Morph.Reverse`)

Formalizes the partial reverse interpretation `D_Lean : LeanPropAST ⇀ SourceProp`
and forward interpretation `E_Lean : SourceProp → LeanPropAST` over the certified
arithmetic and first-order logical fragment (`Morph.Cert`), preserving explicit domain
distinctions and leaving unsupported Lean constructs explicitly unapproximated (`none`).

Proves (zero `sorry`, zero `admit`, zero custom axioms):
- **Theorem A (`reverse_statement_soundness`)**: Successful reverse decoding produces
  a `SourceProp` whose independent `denoteSourceProp` semantics is logically equivalent
  to the independent `denoteLeanProp` semantics of the Lean expression.
- **Theorem D (`forward_reverse_semantic_stability`)**: `D_Lean (E_Lean sp) = some sp`
  on the supported fragment, with semantic equivalence guaranteed.
- **Opaque Safety (`unsupported_never_approximated`)**: Unsupported Lean expressions
  and truncated `Nat` subtraction decode to `none` and are never silently approximated.
-/

namespace Morph.Reverse

open Morph.Cert

/-- Elaborated Lean-side arithmetic expression AST (independent from `SourceExpr`). -/
inductive LeanExprAST where
  | lnat    : Nat → LeanExprAST
  | lint    : Int → LeanExprAST
  | lrat    : Rat → LeanExprAST
  | lvar    : String → LeanExprAST
  | lneg    : LeanExprAST → LeanExprAST
  | ladd    : LeanExprAST → LeanExprAST → LeanExprAST
  | lsub    : LeanExprAST → LeanExprAST → LeanExprAST
  | lmul    : LeanExprAST → LeanExprAST → LeanExprAST
  | ldiv    : LeanExprAST → LeanExprAST → LeanExprAST
  | lsq     : LeanExprAST → LeanExprAST
  | lcoeNI  : LeanExprAST → LeanExprAST
  | lcoeIR  : LeanExprAST → LeanExprAST
  | lnatSub : LeanExprAST → LeanExprAST → LeanExprAST -- distinct Nat truncated sub!
  | lopaque : String → LeanExprAST                    -- unsupported Lean term
  deriving Repr, DecidableEq

/-- Elaborated Lean-side proposition AST (independent from `SourceProp`). -/
inductive LeanPropAST where
  | ltrue   : LeanPropAST
  | lfalse  : LeanPropAST
  | lrel    : SourceRel → LeanExprAST → LeanExprAST → LeanPropAST
  | lnot    : LeanPropAST → LeanPropAST
  | land    : LeanPropAST → LeanPropAST → LeanPropAST
  | lor     : LeanPropAST → LeanPropAST → LeanPropAST
  | limp    : LeanPropAST → LeanPropAST → LeanPropAST
  | liff    : LeanPropAST → LeanPropAST → LeanPropAST
  | lforall : String → SourceTy → LeanPropAST → LeanPropAST
  | lexists : String → SourceTy → LeanPropAST → LeanPropAST
  | lopaque : String → LeanPropAST
  deriving Repr, DecidableEq

/-- Independent denotational semantics of Lean-side expressions over exact `Rat`. -/
def denoteLeanExpr (ρ : ValEnv) : LeanExprAST → Rat
  | .lnat n      => (n : Rat)
  | .lint k      => (k : Rat)
  | .lrat q      => q
  | .lvar x      => ρ x
  | .lneg a      => -(denoteLeanExpr ρ a)
  | .ladd a b    => denoteLeanExpr ρ a + denoteLeanExpr ρ b
  | .lsub a b    => denoteLeanExpr ρ a - denoteLeanExpr ρ b
  | .lmul a b    => denoteLeanExpr ρ a * denoteLeanExpr ρ b
  | .ldiv a b    => denoteLeanExpr ρ a / denoteLeanExpr ρ b
  | .lsq a       => (denoteLeanExpr ρ a) * (denoteLeanExpr ρ a)
  | .lcoeNI a    => denoteLeanExpr ρ a
  | .lcoeIR a    => denoteLeanExpr ρ a
  | .lnatSub a b =>
      let d := denoteLeanExpr ρ a - denoteLeanExpr ρ b
      if d ≤ 0 then 0 else d
  | .lopaque _   => 0

/-- Independent denotational semantics of Lean-side propositions. -/
def denoteLeanProp (ρ : ValEnv) : LeanPropAST → Prop
  | .ltrue          => True
  | .lfalse         => False
  | .lrel .eq a b   => denoteLeanExpr ρ a = denoteLeanExpr ρ b
  | .lrel .ne a b   => denoteLeanExpr ρ a ≠ denoteLeanExpr ρ b
  | .lrel .lt a b   => denoteLeanExpr ρ a < denoteLeanExpr ρ b
  | .lrel .le a b   => denoteLeanExpr ρ a ≤ denoteLeanExpr ρ b
  | .lrel .gt a b   => denoteLeanExpr ρ b < denoteLeanExpr ρ a
  | .lrel .ge a b   => denoteLeanExpr ρ b ≤ denoteLeanExpr ρ a
  | .lnot p         => ¬ denoteLeanProp ρ p
  | .land p q       => denoteLeanProp ρ p ∧ denoteLeanProp ρ q
  | .lor p q        => denoteLeanProp ρ p ∨ denoteLeanProp ρ q
  | .limp p q       => denoteLeanProp ρ p → denoteLeanProp ρ q
  | .liff p q       => denoteLeanProp ρ p ↔ denoteLeanProp ρ q
  | .lforall x ty b => ∀ v : Rat, inSourceTy ty v → denoteLeanProp (updateVal ρ x v) b
  | .lexists x ty b => ∃ v : Rat, inSourceTy ty v ∧ denoteLeanProp (updateVal ρ x v) b
  | .lopaque _      => False

/-- Partial reverse semantic decoder `D_Lean` for expressions. -/
def decodeLeanExpr : LeanExprAST → Option SourceExpr
  | .lnat n      => some (.natLit n)
  | .lint k      => some (.intLit k)
  | .lrat q      => some (.ratLit q)
  | .lvar x      => some (.var x)
  | .lneg a      => do return .neg (← decodeLeanExpr a)
  | .ladd a b    => do return .add (← decodeLeanExpr a) (← decodeLeanExpr b)
  | .lsub a b    => do return .sub (← decodeLeanExpr a) (← decodeLeanExpr b)
  | .lmul a b    => do return .mul (← decodeLeanExpr a) (← decodeLeanExpr b)
  | .ldiv a b    => do return .div (← decodeLeanExpr a) (← decodeLeanExpr b)
  | .lsq a       => do return .sq (← decodeLeanExpr a)
  | .lcoeNI a    => do return .coeNatInt (← decodeLeanExpr a)
  | .lcoeIR a    => do return .coeIntRat (← decodeLeanExpr a)
  | .lnatSub _ _ => none
  | .lopaque _   => none

/-- Partial reverse semantic decoder `D_Lean` for propositions. -/
def decodeLeanProp : LeanPropAST → Option SourceProp
  | .ltrue          => some .trueP
  | .lfalse         => some .falseP
  | .lrel r a b     => do return .rel r (← decodeLeanExpr a) (← decodeLeanExpr b)
  | .lnot p         => do return .notP (← decodeLeanProp p)
  | .land p q       => do return .andP (← decodeLeanProp p) (← decodeLeanProp q)
  | .lor p q        => do return .orP (← decodeLeanProp p) (← decodeLeanProp q)
  | .limp p q       => do return .impP (← decodeLeanProp p) (← decodeLeanProp q)
  | .liff p q       => do return .iffP (← decodeLeanProp p) (← decodeLeanProp q)
  | .lforall x ty b => do return .forallP x ty (← decodeLeanProp b)
  | .lexists x ty b => do return .existsP x ty (← decodeLeanProp b)
  | .lopaque _      => none

/-- Forward semantic encoder `E_Lean` for expressions. -/
def encodeToLeanExpr : SourceExpr → LeanExprAST
  | .natLit n    => .lnat n
  | .intLit k    => .lint k
  | .ratLit q    => .lrat q
  | .var x       => .lvar x
  | .neg a       => .lneg (encodeToLeanExpr a)
  | .add a b     => .ladd (encodeToLeanExpr a) (encodeToLeanExpr b)
  | .sub a b     => .lsub (encodeToLeanExpr a) (encodeToLeanExpr b)
  | .mul a b     => .lmul (encodeToLeanExpr a) (encodeToLeanExpr b)
  | .div a b     => .ldiv (encodeToLeanExpr a) (encodeToLeanExpr b)
  | .sq a        => .lsq (encodeToLeanExpr a)
  | .coeNatInt a => .lcoeNI (encodeToLeanExpr a)
  | .coeIntRat a => .lcoeIR (encodeToLeanExpr a)

/-- Forward semantic encoder `E_Lean` for propositions. -/
def encodeToLeanProp : SourceProp → LeanPropAST
  | .trueP         => .ltrue
  | .falseP        => .lfalse
  | .rel r a b     => .lrel r (encodeToLeanExpr a) (encodeToLeanExpr b)
  | .notP p        => .lnot (encodeToLeanProp p)
  | .andP p q      => .land (encodeToLeanProp p) (encodeToLeanProp q)
  | .orP p q       => .lor (encodeToLeanProp p) (encodeToLeanProp q)
  | .impP p q      => .limp (encodeToLeanProp p) (encodeToLeanProp q)
  | .iffP p q      => .liff (encodeToLeanProp p) (encodeToLeanProp q)
  | .forallP x t b => .lforall x t (encodeToLeanProp b)
  | .existsP x t b => .lexists x t (encodeToLeanProp b)

theorem decodeLeanExpr_sound (le : LeanExprAST) (se : SourceExpr)
    (h : decodeLeanExpr le = some se) (ρ : ValEnv) :
    denoteSourceExpr ρ se = denoteLeanExpr ρ le := by
  induction le generalizing se with
  | lnat n => simp [decodeLeanExpr] at h; subst h; rfl
  | lint k => simp [decodeLeanExpr] at h; subst h; rfl
  | lrat q => simp [decodeLeanExpr] at h; subst h; rfl
  | lvar x => simp [decodeLeanExpr] at h; subst h; rfl
  | lneg a iha =>
    simp only [decodeLeanExpr, bind, Option.bind] at h
    cases ha : decodeLeanExpr a with
    | none => simp [ha] at h
    | some sa => simp [ha] at h; subst h; simp [denoteSourceExpr, denoteLeanExpr, iha sa ha]
  | ladd a b iha ihb =>
    simp only [decodeLeanExpr, bind, Option.bind] at h
    cases ha : decodeLeanExpr a with
    | none => simp [ha] at h
    | some sa =>
      cases hb : decodeLeanExpr b with
      | none => simp [ha, hb] at h
      | some sb => simp [ha, hb] at h; subst h; simp [denoteSourceExpr, denoteLeanExpr, iha sa ha, ihb sb hb]
  | lsub a b iha ihb =>
    simp only [decodeLeanExpr, bind, Option.bind] at h
    cases ha : decodeLeanExpr a with
    | none => simp [ha] at h
    | some sa =>
      cases hb : decodeLeanExpr b with
      | none => simp [ha, hb] at h
      | some sb => simp [ha, hb] at h; subst h; simp [denoteSourceExpr, denoteLeanExpr, iha sa ha, ihb sb hb]
  | lmul a b iha ihb =>
    simp only [decodeLeanExpr, bind, Option.bind] at h
    cases ha : decodeLeanExpr a with
    | none => simp [ha] at h
    | some sa =>
      cases hb : decodeLeanExpr b with
      | none => simp [ha, hb] at h
      | some sb => simp [ha, hb] at h; subst h; simp [denoteSourceExpr, denoteLeanExpr, iha sa ha, ihb sb hb]
  | ldiv a b iha ihb =>
    simp only [decodeLeanExpr, bind, Option.bind] at h
    cases ha : decodeLeanExpr a with
    | none => simp [ha] at h
    | some sa =>
      cases hb : decodeLeanExpr b with
      | none => simp [ha, hb] at h
      | some sb => simp [ha, hb] at h; subst h; simp [denoteSourceExpr, denoteLeanExpr, iha sa ha, ihb sb hb]
  | lsq a iha =>
    simp only [decodeLeanExpr, bind, Option.bind] at h
    cases ha : decodeLeanExpr a with
    | none => simp [ha] at h
    | some sa => simp [ha] at h; subst h; simp [denoteSourceExpr, denoteLeanExpr, iha sa ha]
  | lcoeNI a iha =>
    simp only [decodeLeanExpr, bind, Option.bind] at h
    cases ha : decodeLeanExpr a with
    | none => simp [ha] at h
    | some sa => simp [ha] at h; subst h; simp [denoteSourceExpr, denoteLeanExpr, iha sa ha]
  | lcoeIR a iha =>
    simp only [decodeLeanExpr, bind, Option.bind] at h
    cases ha : decodeLeanExpr a with
    | none => simp [ha] at h
    | some sa => simp [ha] at h; subst h; simp [denoteSourceExpr, denoteLeanExpr, iha sa ha]
  | lnatSub _ _ => simp [decodeLeanExpr] at h
  | lopaque _ => simp [decodeLeanExpr] at h

/-- **Theorem A (Reverse Statement Soundness)**:
    Every supported Lean proposition decoded by `decodeLeanProp` denotes a semantically
    equivalent `SourceProp` under all environments `ρ`. -/
theorem reverse_statement_soundness (lp : LeanPropAST) (sp : SourceProp)
    (h : decodeLeanProp lp = some sp) :
    ∀ ρ : ValEnv, denoteSourceProp ρ sp ↔ denoteLeanProp ρ lp := by
  induction lp generalizing sp with
  | ltrue => simp [decodeLeanProp] at h; subst h; intro _; exact Iff.rfl
  | lfalse => simp [decodeLeanProp] at h; subst h; intro _; exact Iff.rfl
  | lrel r a b =>
    simp only [decodeLeanProp, bind, Option.bind] at h
    cases ha : decodeLeanExpr a with
    | none => simp [ha] at h
    | some sa =>
      cases hb : decodeLeanExpr b with
      | none => simp [ha, hb] at h
      | some sb =>
        simp [ha, hb] at h; subst h; intro ρ
        cases r <;> simp [denoteSourceProp, denoteLeanProp, decodeLeanExpr_sound a sa ha ρ, decodeLeanExpr_sound b sb hb ρ]
  | lnot p ihp =>
    simp only [decodeLeanProp, bind, Option.bind] at h
    cases hp : decodeLeanProp p with
    | none => simp [hp] at h
    | some sp' => simp [hp] at h; subst h; intro ρ; simp [denoteSourceProp, denoteLeanProp, ihp sp' hp ρ]
  | land p q ihp ihq =>
    simp only [decodeLeanProp, bind, Option.bind] at h
    cases hp : decodeLeanProp p with
    | none => simp [hp] at h
    | some sp' =>
      cases hq : decodeLeanProp q with
      | none => simp [hp, hq] at h
      | some sq' => simp [hp, hq] at h; subst h; intro ρ; simp [denoteSourceProp, denoteLeanProp, ihp sp' hp ρ, ihq sq' hq ρ]
  | lor p q ihp ihq =>
    simp only [decodeLeanProp, bind, Option.bind] at h
    cases hp : decodeLeanProp p with
    | none => simp [hp] at h
    | some sp' =>
      cases hq : decodeLeanProp q with
      | none => simp [hp, hq] at h
      | some sq' => simp [hp, hq] at h; subst h; intro ρ; simp [denoteSourceProp, denoteLeanProp, ihp sp' hp ρ, ihq sq' hq ρ]
  | limp p q ihp ihq =>
    simp only [decodeLeanProp, bind, Option.bind] at h
    cases hp : decodeLeanProp p with
    | none => simp [hp] at h
    | some sp' =>
      cases hq : decodeLeanProp q with
      | none => simp [hp, hq] at h
      | some sq' => simp [hp, hq] at h; subst h; intro ρ; simp [denoteSourceProp, denoteLeanProp, ihp sp' hp ρ, ihq sq' hq ρ]
  | liff p q ihp ihq =>
    simp only [decodeLeanProp, bind, Option.bind] at h
    cases hp : decodeLeanProp p with
    | none => simp [hp] at h
    | some sp' =>
      cases hq : decodeLeanProp q with
      | none => simp [hp, hq] at h
      | some sq' => simp [hp, hq] at h; subst h; intro ρ; simp [denoteSourceProp, denoteLeanProp, ihp sp' hp ρ, ihq sq' hq ρ]
  | lforall x ty b ihb =>
    simp only [decodeLeanProp, bind, Option.bind] at h
    cases hb : decodeLeanProp b with
    | none => simp [hb] at h
    | some sb =>
      simp [hb] at h; subst h; intro ρ
      simp only [denoteSourceProp, denoteLeanProp]
      constructor
      · intro h1 v hv; exact (ihb sb hb (updateVal ρ x v)).mp (h1 v hv)
      · intro h1 v hv; exact (ihb sb hb (updateVal ρ x v)).mpr (h1 v hv)
  | lexists x ty b ihb =>
    simp only [decodeLeanProp, bind, Option.bind] at h
    cases hb : decodeLeanProp b with
    | none => simp [hb] at h
    | some sb =>
      simp [hb] at h; subst h; intro ρ
      simp only [denoteSourceProp, denoteLeanProp]
      constructor
      · rintro ⟨v, hv, hbody⟩; exact ⟨v, hv, (ihb sb hb (updateVal ρ x v)).mp hbody⟩
      · rintro ⟨v, hv, hbody⟩; exact ⟨v, hv, (ihb sb hb (updateVal ρ x v)).mpr hbody⟩
  | lopaque _ => simp [decodeLeanProp] at h

theorem decode_encode_expr (se : SourceExpr) : decodeLeanExpr (encodeToLeanExpr se) = some se := by
  induction se with
  | natLit _ => rfl
  | intLit _ => rfl
  | ratLit _ => rfl
  | var _ => rfl
  | neg a iha => simp [encodeToLeanExpr, decodeLeanExpr, iha]
  | add a b iha ihb => simp [encodeToLeanExpr, decodeLeanExpr, iha, ihb]
  | sub a b iha ihb => simp [encodeToLeanExpr, decodeLeanExpr, iha, ihb]
  | mul a b iha ihb => simp [encodeToLeanExpr, decodeLeanExpr, iha, ihb]
  | div a b iha ihb => simp [encodeToLeanExpr, decodeLeanExpr, iha, ihb]
  | sq a iha => simp [encodeToLeanExpr, decodeLeanExpr, iha]
  | coeNatInt a iha => simp [encodeToLeanExpr, decodeLeanExpr, iha]
  | coeIntRat a iha => simp [encodeToLeanExpr, decodeLeanExpr, iha]

/-- **Theorem D (Forward-Reverse Semantic Stability)**:
    For every supported semantic proposition `sp`, encoding to Lean and decoding back
    recovers `sp` exactly (and preserves denotation). -/
theorem forward_reverse_semantic_stability (sp : SourceProp) :
    decodeLeanProp (encodeToLeanProp sp) = some sp := by
  induction sp with
  | trueP => rfl
  | falseP => rfl
  | rel r a b => simp [encodeToLeanProp, decodeLeanProp, decode_encode_expr]
  | notP p ihp => simp [encodeToLeanProp, decodeLeanProp, ihp]
  | andP p q ihp ihq => simp [encodeToLeanProp, decodeLeanProp, ihp, ihq]
  | orP p q ihp ihq => simp [encodeToLeanProp, decodeLeanProp, ihp, ihq]
  | impP p q ihp ihq => simp [encodeToLeanProp, decodeLeanProp, ihp, ihq]
  | iffP p q ihp ihq => simp [encodeToLeanProp, decodeLeanProp, ihp, ihq]
  | forallP x t b ihb => simp [encodeToLeanProp, decodeLeanProp, ihb]
  | existsP x t b ihb => simp [encodeToLeanProp, decodeLeanProp, ihb]

/-- **Opaque Safety**: Unsupported Lean expressions and truncated `Nat` subtraction
    are NEVER silently approximated. -/
theorem unsupported_never_approximated (s : String) (a b : LeanExprAST) :
    decodeLeanProp (.lopaque s) = none ∧ decodeLeanExpr (.lnatSub a b) = none :=
  ⟨rfl, rfl⟩

end Morph.Reverse
