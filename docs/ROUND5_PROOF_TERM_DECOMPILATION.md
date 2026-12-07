# MORPH Round 5 — Curry–Howard Proof-Term Decompilation

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphProofDecompilation.lean`) + `IMPLEMENTED ALGORITHM` (`src/morph/reverse/proof_term_decoder.py`)

## 1. Machine-Checked Decompilation Soundness (`src/lean/MorphProofDecompilation.lean`)

Models typed Curry–Howard proof terms (`LeanTyped env Γ p P`) and independently valid scoped natural-deduction derivations (`NDValid env Γ d P`) with De Bruijn contexts `Γ : List LProp` covering hypotheses, truth, implication intro/elim (`lam`/`app`), conjunction intro/elim (`andIntro`/`andLeft`/`andRight`), disjunction intro/elim (`orInl`/`orInr`/`orElim`), contradiction (`exfalso`), classical case splits (`emCase`), and external verified theorem references (`thmRef`):

- **`VERIFIED THEOREM` (`proof_decompilation_soundness` — Theorem B)**:
  $$\mathrm{LeanTyped}\ \mathrm{env}\ \Gamma\ p\ P \implies \mathrm{NDValid}\ \mathrm{env}\ \Gamma\ (\mathrm{decompileProof}\ p)\ P.$$
- **`VERIFIED THEOREM` (`decompile_scope_preservation` — Theorem G)**: Branch-local assumptions `(A :: Γ)` and `(¬A :: Γ)` in `emCase` remain strictly inside their child scopes and never pollute the outer context `Γ`.
- **`VERIFIED THEOREM` (`compositional_decompilation` — Theorem H)**: `decompileProof` commutes structurally with `app`, `andIntro`, and `orElim`.

## 2. Executable Proof-Term Decompiler (`src/morph/reverse/proof_term_decoder.py`)

Walks the actual extracted `Lean.Expr` proof body (`value_expr`) into a `ScopedDerivation` tree of `DerivStep` nodes with nested `branches` (never flattening dependent scopes into an unscoped DAG):
- `lam` → `intro_var` / `intro_hyp`
- `let` → `have` (with decoded local proposition type)
- `bvar` → `use_hyp` (or `app bvar args` → modus ponens)
- `And.intro`, `And.left`/`And.right`/`proj And` → `and_intro`, `and_elim`
- `Or.inl`/`Or.inr`, `Or.elim`/`Or.casesOn` → `or_intro`, `or_elim` (preserving isolated child scopes)
- `Exists.intro` → `exists_intro` (recovering the exact mathematical witness term, e.g., `-x`, `x + 1`, `2 * n`, `10 - x`!)
- `Classical.byCases`/`Decidable.byCases`/`dite` → `classical_cases` (explicitly tagging `is_classical = True` when `Classical.byCases` is used)
- `Nat.rec`/`Nat.recOn`/`Nat.brecOn`/`Nat.casesOn` → `induction` (base case + inductive step scopes)
- `Eq.refl`/`Eq.trans`/`Eq.symm`/`Eq.mp`/`Eq.mpr`/`Eq.subst` → `eq_refl` / `eq_chain`
- `False.elim`/`absurd` → `contradiction`
- Direct verified Mathlib/Lean lemma applications → `apply_theorem`

Verified empirically on external human-written Lean proofs (`test_01_human_written_curry_howard_decompilation`) and real Mathlib `.olean` proofs (e.g., recovering `Or.casesOn` + `pow_succ_nonneg` + `Exists.casesOn` directly from Mathlib's `sq_nonneg`).
