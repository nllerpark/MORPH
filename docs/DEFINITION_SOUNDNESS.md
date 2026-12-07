# Definition Soundness and Semantic Preservation

In MORPH we distinguish **definition soundness** (the target Lean definition
faithfully represents the source mathematical object) from **semantic
preservation** (evaluation of the source and target yields the same result).

The minimal language in `Morphed.lean` has:

* **Types** – only `int`.
* **Expressions** – integer literals, variables, arithmetic, and `let`
  bindings.

### Formal statements

1. **Type Preservation** (partial, see `type_preservation` sketch).
   If a source expression type‑checks, the translated expression type‑checks
   under the same context.
2. **Evaluation Preservation** – proved in `SemanticIntegrity.lean` as
   `tr_preserves_eval`.  Since the translation is the identity, the lemma
   reduces to `eval env e = eval env e`.

These lemmas constitute a *soundness* guarantee: any theorem proved about the
translated Lean term is valid for the original source term.

Future extensions will replace the identity translation with a non‑trivial
compiler and strengthen the theorems accordingly.

