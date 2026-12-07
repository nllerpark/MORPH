# MORPH Round 4 — Mathematical Linguistics Foundation

**Epistemic Status**: `DEFINITION` + `VERIFIED THEOREM` (Lean 4) + `IMPLEMENTED ALGORITHM` (Python)

## 1. Purpose and Architectural Role

Round 4 elevates MORPH from surface pattern matching to a formal mathematical linguistics pipeline connecting mathematical discourse, Python proof scripts, and TeX theorem statements to a single certified Proof IR and Lean 4 kernel output:

```
Surface Mathematical Text (Discourse / Python / TeX)
        |
        v  [1. Noncommutative Lambek Categorial Parser]   (MorphLambek.lean / lambek_grammar.py)
Typed Grammatical Derivation Tree (proof-relevant)
        |
        v  [2. Montague Compositional Semantics]          (MorphLambek.lean / compositional_semantics.py)
Shared Typed Semantic Normal Form + Scope-Ambiguity Check
        |
        v  [3. Discourse Representation Structure D]      (MorphDiscourse.lean / discourse_context.py)
Resolved Entities, Hypotheses, Scopes, Facts, Obligations
        |
        v  [4. Attribute Grammar & De Bruijn Transducer]  (MorphDiscourse.lean / attribute_constraints.py, tree_transducer.py)
Typed Proof IR + Frontend Transducer Certificate
        |
        v  [5. Certified Translation Validation -> Lean Kernel]
```

## 2. Core Epistemic Separation

A central result proved in Round 4 (`Morph.Linguistics.grammatical_not_logically_valid` in `src/lean/MorphLambek.lean`) is the strict separation of four orthogonal properties:

| Layer | Question Answered | Formal Witness in MORPH |
|-------|------------------|-------------------------|
| **Grammaticality** | Does token sequence $\Gamma$ derive category $A$ in Lambek calculus? | `LambekSeq Γ A` (`MorphLambek.lean`), `LambekDerivation` (`lambek_grammar.py`) |
| **Semantic Well-Typedness** | Does the derivation denote a unique well-typed semantic object? | `interpSeq d ctx : interpCat A`, `SemTerm`, `detect_quantifier_ambiguity` |
| **Context/Scope Validity** | Are all anaphors, variables, and hypotheses accessible and non-discharged? | `DRSWellFormed` (`MorphDiscourse.lean`), `DiscourseRepresentation` |
| **Logical Validity** | Is the denoted proposition provable in Lean's type theory? | Independent Lean 4 kernel verification + clean axiom audit |

**`COUNTEREXAMPLE` (`Morph.Linguistics.grammatical_not_logically_valid`)**: The sentence `"Therefore False"` has a valid Lambek derivation `deriveTherefore : LambekSeq [.rdiv .step .prop, .prop] .step` and a well-typed Montague denotation `False : Prop`, yet `¬ interpSeq deriveTherefore (id, (False, ()))`. Grammatical parsing and compositional semantics NEVER certify logical truth; the Lean 4 kernel remains the sole authority on provability.

## 3. Targeted Linguistic Benchmark Families (12/12 Verified)

All 12 required linguistic benchmark families are implemented and verified in `tests/test_round4_linguistics.py`:
1. Nested quantifiers (`∀x, ∃y`) — parsed, alpha-normalized, and verified.
2. Ambiguous quantifier & connective scope — explicitly rejected with `QUANTIFIER_SCOPE_AMBIGUITY` / `AMBIGUOUS_PARSE` and enumerated alternative readings.
3. Anaphoric references (`the preceding inequality`, `the previous assumption`, `the preceding lemma`, `the same argument`, `the complementary case`).
4. Implicit domains (`Let x be an arbitrary real number`, `Let n be a natural number`).
5. Overloaded notation (`^` vs `**`, `=` vs `==`, Unicode `≤, ≥, ≠`).
6. Multi-sentence proof composition via noncommutative Lambek chart parsing.
7. Discharged hypotheses — citing closed-branch hypotheses rejected with `DISCHARGED_HYPOTHESIS_REFERENCE`.
8. Complementary & nested case analysis — verified end-to-end by Lean kernel.
9. Discourse induction — verified end-to-end by Lean kernel.
10. Long-range references across multi-step discourse.
11. Repeated subproofs — compressed via scope-respecting DAG sharing and verified by Lean kernel.
12. Cross-frontend semantic equivalence — identical alpha-invariant De Bruijn hashes across Python, TeX, and Discourse.
