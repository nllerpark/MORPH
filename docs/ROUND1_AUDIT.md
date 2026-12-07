# Independent Audit of MORPH Round 1

**Audit Date:** 2026-12-07
**Baseline Repository State:** Branch `main`, 0 prior git commits; SHA-256 checksums frozen in [`research/state/ROUND1_BASELINE.json`](../research/state/ROUND1_BASELINE.json).

---

## 1. Theorem-by-Theorem Independent Audit

Every theorem in [`src/lean/MorphMetatheory.lean`](../src/lean/MorphMetatheory.lean) was re-inspected directly at the Lean source level without relying on theorem names or prior summaries.

| Theorem | Exact Formal Statement | What It Actually Establishes | What It Does **NOT** Establish |
|---|---|---|---|
| `morphed_type_soundness` | `∀ e Γ env t, EnvMatches Γ env → inferTypeTotal Γ e = some t → ∃ v : Int, eval env e = some v` | Progress/termination of `Morphed.eval` on the 6-constructor integer-only toy AST `Morphed.Expr` (`int`, `var`, `add`, `sub`, `mul`, `letE`), against a separate total copy `inferTypeTotal`. | Does **not** even prove `inferTypeTotal = Morphed.inferType` (which is `partial`). Does **not** cover `src/morph/` (`Rat`, `Real`, `Mat2`, `FinSum`, `Prop`, quantifiers, division, or Lean codegen). |
| `validBlock_sound` | `ValidBlock Δ steps Δ' → ∀ ρ, ctxHolds ρ Δ → ctxHolds ρ Δ'` | If an abstract list of integer `IRProp` steps already carries kernel proofs `StepSound (restrictCtx Δ deps) p` for every step, then `ctxHolds` propagates to the extended list `Δ'`. | Assumes every step is *already* semantically sound (`hstep`). Unused `IRStep` struct even contains a dummy `sound := fun _ => trivial` field. Has zero connection to `src/morph/ir.py` or `lean_emitter.py`. |
| `scoped_case_split_sound` | `StepSound (("_case_pos", cond)::Δ) goal → StepSound (("_case_neg", .not cond)::Δ) goal → StepSound Δ goal` | Direct 10-line wrapper around Lean's classical `by_cases` on `denoteProp ρ cond`. | Does **not** prove lexical scope isolation of nested `CaseSplitNode` regions, nor correctness of `src/morph/passes/dependency.py`. |
| `scope_weakening` | `(∀ e ∈ Δ₁, e ∈ Δ₂) → StepSound Δ₁ p → StepSound Δ₂ p` | 2-line monotonicity of `ctxHolds` under `List` inclusion. | Does **not** handle variable shadowing, binder capture, or dependent-type telescopes. |
| `independent_swap_sound` | `StepSound (restrictCtx Δ deps₁) p₁ → StepSound (restrictCtx Δ deps₂) p₂ → ∀ ρ, ctxHolds ρ Δ → ctxHolds ρ ((id₁,p₁)::(id₂,p₂)::Δ) ∧ ctxHolds ρ ((id₂,p₂)::(id₁,p₁)::Δ)` | Two steps that both depend only on `Δ` can be appended in either order. | Does **not** verify Kahn's topological sort over arbitrary DAGs, nor implicit dependencies (metavariables, typeclass constraints, variable shadowing, or mutable scopes). |
| `frontend_independence` | `F₁ s₁ = some ir → F₂ s₂ = some ir → ∀ ρ, (match F₁ s₁ ...) ↔ (match F₂ s₂ ...)` | Pure congruence tautology (`rw [h₁, h₂]`). | Does **not** prove that `python_frontend.py`, `tex_frontend.py`, and `discourse_frontend.py` agree on semantically equivalent source texts. |
| `statement_preservation` | `proved_ir = stmt_ir → (∀ ρ, denoteProp ρ proved_ir) → (∀ ρ, denoteProp ρ stmt_ir)` | Pure equality substitution (`subst heq; exact hproved`). | Does **not** verify that the **elaborated Lean theorem type** matches the source specification, nor guard against shared parser bugs (e.g., both frontends misparsing `Nat` subtraction or division). |

---

## 2. Missing Correspondence Between Executable Compiler and Formal Model

1. **No refinement link**: The executable compiler (`src/morph/*.py`) is written in Python; `MorphMetatheory.lean` models a disconnected, much smaller integer-only calculus. There is no extraction, translation-validation proof, or bisimulation connecting Python AST/IR objects to `MorphMetatheory.IRProp`.
2. **Parser-only statement check weakness (Round 1)**: Round 1's `statement_check.py` only compared two ASTs produced by MORPH's own Python/TeX parsers (`alpha_canonical_prop`). If the Lean emitter mis-rendered an operator (e.g., `Nat` truncating subtraction, division precedence, or implicit coercion), or if both parsers shared a bug, `statement_check.py` would still report `preserved: True`!
3. **Coarse trust boundary**: Round 1 collapsed verification into `PROVED` / `OPEN` without separating `SOURCE_VALIDATED`, `IR_VALIDATED`, `TARGET_ELABORATED`, `KERNEL_VERIFIED`, and `SEMANTICALLY_CERTIFIED`.
4. **Hardcoded/standalone runtime only**: Round 1 had no live Mathlib linking, no Lean-environment theorem search/unification linker, and no blind local-LLM evaluation.

## 3. Round 2 Corrective Architecture

- Never claim end-to-end mechanized compiler preservation without an established correspondence.
- Introduce **independent elaborated-Lean statement inspection** (`#check` / Lean meta introspection script comparing the *actual Lean-elaborated Expr* of the compiled theorem against an independent specification oracle and adversarial checks!).
- Link real **Mathlib** (`lean-mathlib` profile reusing local prebuilt Mathlib `06535612` on `leanprover/lean4:v4.35.0-rc2`) while preserving `lean-core` (`leanprover/lean4:v4.36.0`).
- Build an **environment-backed Lean/Mathlib theorem linker** that queries the live Lean environment (`Lean.Environment` meta-query) rather than relying on hardcoded strings.
- Enforce a **5-stage trust boundary** (`SOURCE_VALIDATED`, `IR_VALIDATED`, `TARGET_ELABORATED`, `KERNEL_VERIFIED`, `SEMANTICALLY_CERTIFIED`) with security hardening against raw Lean injection, path traversal, and command injection.
