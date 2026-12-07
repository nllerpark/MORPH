# MORPH Round 5 — Reverse Discourse Generation (`D = (U, C, H, B, E, O)`)

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphSemanticGeneration.lean`, `src/lean/MorphDiscourse.lean`) + `IMPLEMENTED ALGORITHM` (`src/morph/linguistics/discourse_generation.py`)

## 1. Reusing Round 4's Discourse Representation Structure in Reverse

`generate_discourse_from_derivation` instantiates Round 4's `DiscourseRepresentation` $D = (U, C, H, B, E, O)$ during reverse generation:
- Populates $U$ with quantified variables/entities, $C$ with active typeclass assumptions, $H$ with theorem hypotheses, and $B$ with lexical branch scopes.
- **Safe Anaphoric Reference Generation**: Emits natural discourse references such as `"By the preceding inequality (h1), ..."` **only** when the DRS confirms the antecedent is unique, active, and non-discharged in the current scope (`anaphora_emitted` log). Ambiguous or discharged antecedents are never referenced anaphorically.
- **Non-Circular Discourse-Generation Certification**: In `MorphReverseCompiler.decompile_extracted`, generated controlled discourse is independently re-parsed through Round 4's forward Lambek+DRT parser (`parse_rich_discourse`) and compared via alpha-invariant De Bruijn statement hash against the decoded Lean statement — setting `exposition_semantically_certified = True` only upon exact semantic match.

## 2. Formal Soundness Guarantee (`Morph.SemGen.semantic_generation_soundness`)
Proved in Lean 4 without `sorry` or custom axioms: if `NDValid env Γ d P`, then `DiscourseValid env Γ (genDiscourseProof d) P`, where `DiscourseValid` is defined via the **independent** parser `parseDiscourseToND`, never tautologically as "generation succeeded".
