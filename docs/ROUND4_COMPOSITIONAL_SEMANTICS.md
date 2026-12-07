# MORPH Round 4 — Montague Compositional Semantics

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphLambek.lean`) + `IMPLEMENTED ALGORITHM` (`src/morph/linguistics/compositional_semantics.py`)

## 1. Homomorphic Semantic Interpretation

Every grammatical category $A \in \mathrm{LCat}$ maps to a Lean semantic type $\llbracket A \rrbracket$ (`interpCat A : Type 0`), with directional slashes interpreted as function types:
- $\llbracket A / B \rrbracket = \llbracket B \rrbracket \to \llbracket A \rrbracket$
- $\llbracket A \setminus B \rrbracket = \llbracket A \rrbracket \to \llbracket B \rrbracket$
- $\llbracket A \otimes B \rrbracket = \llbracket A \rrbracket \times \llbracket B \rrbracket$

Every Lambek derivation $d : \Gamma \vdash A$ maps via `interpSeq d` to a semantic function $\llbracket \Gamma \rrbracket \to \llbracket A \rrbracket$ satisfying strict compositionality (`compositionality_rdiv`, `compositionality_ldiv`):
$$\llbracket \mathrm{compose}(a, b) \rrbracket = \mathrm{semanticCompose}(\llbracket a \rrbracket, \llbracket b \rrbracket).$$

## 2. Typed Lambda Calculus & Shared Semantic Normal Form

In `src/morph/linguistics/compositional_semantics.py`, MORPH implements:
- Simple semantic types (`SemType`: `e[sort]`, `t`, `τ → σ`)
- Typed lambda terms (`SemVar`, `SemConst`, `SemLam`, `SemApp`, `SemQuant`, `SemConnective`)
- Capture-avoiding substitution (`substitute`) and normal-order beta-reduction (`beta_reduce`)
- Alpha-canonicalization (`alpha_canonical_semterm`) renaming bound variables to `b0, b1, ...`
- Shared canonical normal form `semantic_normal_form(prop)` producing `(SemTerm, sha256_prefix)`

**Cross-Frontend Equivalence (`IMPLEMENTED ALGORITHM`, verified in `test_09_cross_frontend_semantic_equivalence`)**:
Equivalent mathematical statements authored in Python (`u, v : Int`), TeX (`a, b \in \mathbb{Z}`), and Discourse (`x, y be integers`) compile to the EXACT same alpha-invariant De Bruijn semantic hash and identical Montague normal form.

## 3. Quantifier Scope Ambiguity Enumeration

Unlike naive translators that silently pick one quantifier order, `detect_quantifier_ambiguity(sentence)` enumerates all competing readings (`QuantifierReading`):
- `"For every x in Real, x < y for some y in Real."` produces:
  - `R1_surface_scope`: $\forall x:\mathrm{Real}.\, \exists y:\mathrm{Real}.\, (x < y)$
  - `R2_inverse_scope`: $\exists y:\mathrm{Real}.\, \forall x:\mathrm{Real}.\, (x < y)$
- Unparenthesized mixed connectives (`"P and Q implies R"`) produce both left- and right-associated readings.
- Whenever `len(readings) > 1`, MORPH halts with `QUANTIFIER_SCOPE_AMBIGUITY` and requires explicit prefix quantifiers or parentheses.
