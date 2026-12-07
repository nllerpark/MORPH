# MORPH Round 5 — Reverse Mathematical Language Generation

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphSemanticGeneration.lean`) + `IMPLEMENTED ALGORITHM` (`src/morph/linguistics/semantic_generation.py`)

## 1. Semantic Generation as a One-to-Many Relation `Generate(m, s)`

In forward compilation (Round 4), Lambek categorial grammar + Montague semantics map grammatical structures into a shared semantic normal form. In reverse compilation (Round 5), `Generate(m, s)` realizes a semantic object $m$ into one or more valid mathematical surface representations:

- **`VERIFIED THEOREM` (`Morph.SemGen.discourse_non_uniqueness`)**: Proves formally that two syntactically distinct controlled discourse phrases (`phraseImp A B` vs `altStyleImp A B`) denote the exact same proposition (`interpPhrase` equality) — establishing that semantic generation is genuinely one-to-many, not a syntactic bijection.
- **`VERIFIED THEOREM` (`Morph.SemGen.semantic_generation_soundness` — Theorem C)**: Every valid scoped natural-deduction derivation `NDValid env Γ d P` generates a controlled discourse proof whose **independently defined** semantic interpretation (`parseDiscourseToND`) establishes `P` under `Γ`.

## 2. Deterministic Grammar-Based Realizers (`src/morph/linguistics/semantic_generation.py`)

Reusing Round 4's shared AST (`Expr`, `PropExpr`, `Binder`, `Assumption`) and `MathType` hierarchy:
1. **Standard Mathematical TeX Realizer** (`type_to_tex`, `expr_to_tex`, `prop_to_tex`):
   - Maps scalar domains to `\mathbb{N}`, `\mathbb{Z}`, `\mathbb{Q}`, `\mathbb{R}`, `\mathbb{C}`, `\mathbb{Z}/n\mathbb{Z}`, matrices to `\mathrm{Mat}_{n\times n}(T)`, norms/inner products to `\lVert x \rVert` / `\langle x, y \rangle`, determinants/traces to `\det(A)` / `\mathrm{tr}(A)`, precedence-aware arithmetic without redundant parentheses.
   - Preserves opaque terms explicitly as `\mathrm{...}` / `\mathsf{...}` (never silently substituting a misleading familiar symbol).
2. **Canonical Controlled Discourse Realizer** (`realize_binders(..., style="canonical")`, `realize_prop_controlled`):
   - Emits exact MORPH controlled discourse grammar (`Theorem / Let / Assume / Goal / Since / Certify / Therefore / QED`) directly parsable back by Round 4's forward Lambek + DRT parser for non-circular semantic certification and round-trip Lean verification.
3. **Human Mathematical Prose Realizer** (`realize_binders(..., style="prose")`):
   - Groups consecutive same-type binders naturally (`"Let $a$ and $b$ be real numbers."`).
