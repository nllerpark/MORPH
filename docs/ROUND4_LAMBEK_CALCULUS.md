# MORPH Round 4 — Noncommutative Lambek Calculus & Type-Logical Parsing

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphLambek.lean`) + `IMPLEMENTED ALGORITHM` (`src/morph/linguistics/lambek_grammar.py`)

## 1. Formal Calculus (`Morph.Linguistics` in `src/lean/MorphLambek.lean`)

**`DEFINITION` (`LCat`)**: Atomic mathematical discourse categories (`term`, `prop`, `binder`, `hyp`, `thmRef`, `step`, `block`) closed under:
- Left division `A \ B` (`ldiv A B`): expects `A` on the left to produce `B`
- Right division `A / B` (`rdiv A B`): expects `B` on the right to produce `A`
- Noncommutative resource-sensitive tensor `A ⊗ B` (`prod A B`)

**`DEFINITION` (`LambekSeq : List LCat → LCat → Type`)**: Proof-relevant noncommutative Lambek sequent calculus with rules `ax`, `rdivR`, `rdivL`, `ldivR`, `ldivL`, `prodR`, `prodL`. No structural exchange rule is permitted: word order is strictly enforced.

## 2. Machine-Checked Theorems (Zero `sorry`, Zero Custom Axioms)

Verified by `#print axioms` in `src/lean/MorphLambek.lean`:
- **`VERIFIED THEOREM` (`left_residuation`)**: Explicit bijection `(interpCat (A ⊗ B) → interpCat C) ≃ (interpCat B → interpCat (A \ C))`.
- **`VERIFIED THEOREM` (`right_residuation`)**: Explicit bijection `(interpCat (A ⊗ B) → interpCat C) ≃ (interpCat A → interpCat (C / B))`.
- **`VERIFIED THEOREM` (`compositionality_rdiv`)**: `interpSeq (appRdiv A B) (f, (b, ())) = f b`.
- **`VERIFIED THEOREM` (`compositionality_ldiv`)**: `interpSeq (appLdiv A B) (a, (f, ())) = f a`.
- **`VERIFIED THEOREM` (`grammatical_not_logically_valid`)**: Explicit counterexample proving grammatical derivability does not imply logical validity.

## 3. Executable Noncommutative Chart Parser (`src/morph/linguistics/lambek_grammar.py`)

`LambekChartParser` implements a CKY-style dynamic-programming chart parser over `LexToken` sequences using four sound Lambek rules:
1. Forward Application (`app_rdiv`): `(A / B), B ⊢ A` with semantic action `f(b)`
2. Backward Application (`app_ldiv`): `A, (A \ B) ⊢ B` with semantic action `f(a)`
3. Forward Composition (`comp_rdiv`): `(A / B), (B / C) ⊢ (A / C)` with semantic action `λc. f(g(c))`
4. Backward Composition (`comp_ldiv`): `(A \ B), (B \ C) ⊢ (A \ C)` with semantic action `λa. g(f(a))`

### Ambiguity and Noncommutativity Enforcement
- Reversing `"Therefore", "x > 0"` into `"x > 0", "Therefore"` fails to derive `Step` (tested in `test_01_lambek_noncommutative_chart_parser_and_compositionality`).
- When multiple distinct derivations span `[0, n]`, `LambekParseResult.ambiguous = True` and the compiler emits `AMBIGUOUS_PARSE` rather than silently choosing one reading.

## 4. Known Boundaries (`OPEN OBLIGATION`)
- Lexical segmentation of free-form mathematical prose remains restricted to MORPH's controlled & semi-natural mathematical discourse lexicon; arbitrary informal LaTeX/textbook English outside the lexicon returns `LAMBEK_PARSE_ERROR` cleanly rather than hallucinating an AST.
