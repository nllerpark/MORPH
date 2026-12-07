-- The original prototype imported Mathlib for convenience, but Mathlib is not
-- required for the core definitions used here.  Removing the import avoids a
-- dependency on the external Mathlib library, allowing the project to build
-- with the standard Lean distribution alone.

namespace Morphed

/-- Syntax of our minimal language -/
inductive Expr where
  | int  : Int → Expr
  | var  : String → Expr
  | add  : Expr → Expr → Expr
  | sub  : Expr → Expr → Expr
  | mul  : Expr → Expr → Expr
  | letE : String → Expr → Expr → Expr
  deriving Repr

/-- Types -/
inductive Ty where
  | int : Ty
  deriving Repr, DecidableEq

/-- Typing context -/
abbrev Ctx := List (String × Ty)

open Expr Ty

/-- Type checking -/
partial def inferType (Γ : Ctx) : Expr → Option Ty
  | Expr.int _ => some Ty.int
  | Expr.var x => (Γ.find? (fun p => p.1 = x)).map Prod.snd
  | Expr.add e₁ e₂ | Expr.sub e₁ e₂ | Expr.mul e₁ e₂ =>
      match inferType Γ e₁, inferType Γ e₂ with
      | some Ty.int, some Ty.int => some Ty.int
      | _, _ => none
  | Expr.letE x e₁ e₂ =>
      match inferType Γ e₁ with
      | some t => inferType ((x, t) :: Γ) e₂
      | none => none

/-- Evaluation semantics -/
def eval (env : List (String × Int)) : Expr → Option Int
  | Expr.int n => some n
  | Expr.var x => (env.find? (fun p => p.1 = x)).map Prod.snd
  | Expr.add e₁ e₂ => do let v₁ ← eval env e₁; let v₂ ← eval env e₂; some (v₁ + v₂)
  | Expr.sub e₁ e₂ => do let v₁ ← eval env e₁; let v₂ ← eval env e₂; some (v₁ - v₂)
  | Expr.mul e₁ e₂ => do let v₁ ← eval env e₁; let v₂ ← eval env e₂; some (v₁ * v₂)
  | Expr.letE x e₁ e₂ => do let v₁ ← eval env e₁; eval ((x, v₁) :: env) e₂
/- The full type‑preservation theorem (progress + preservation) is a central
   research contribution of MORPH.  Providing a complete proof requires a
   well‑formedness relation between typing contexts and runtime environments
   (e.g., a bijective mapping of variable names to values).  That development is
   left as an open research obligation and will be tracked in `OPEN_OBLIGATIONS.md`.
-/

    
/- In the meantime we provide a small, fully proved lemma that the evaluator
   behaves correctly on integer literals. -/
theorem eval_int (n : Int) (env : List (String × Int)) : eval env (Expr.int n) = some n := by
  simp [eval]
end Morphed
