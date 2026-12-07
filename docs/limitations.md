# Known Limitations & Scope Boundaries

MORPH is a research infrastructure with formally demarcated scope boundaries:

1. **Not a General-Purpose Automatic Theorem Prover**: MORPH does not discover hard mathematical proofs, deep induction invariants, or research-level lemmas automatically. By `Morph.Complexity.complexity_transfer_lower_bound` (Theorem E), MORPH transfers administrative Lean complexity (`adminCost`) while conserving intrinsic mathematical complexity (`mathCost`).
2. **Not Unrestricted Mathematical Translation**: Free-form textbook English/LaTeX prose outside MORPH's controlled mathematical discourse lexicon returns `LAMBEK_PARSE_ERROR` or `QUANTIFIER_SCOPE_AMBIGUITY` cleanly rather than guessing.
3. **Not Every Lean Proof Reconstructs to a Complete Human Proof**:
   - Elaboration is provably non-injective (`Morph.Bidirectional.forward_non_injective_info_loss`): authorial intent, comments, variable naming style, and erased tactic scripts cannot be recovered from `.olean` proof terms without optional provenance metadata.
   - Opaque or axiom-backed declarations with unavailable proof bodies remain explicit `OPAQUE_THEOREM_REFERENCE` entries.
   - Unmodeled Mathlib constants (`Dist.dist`, custom dependent type families) remain explicit `PARTIAL_EXPOSITION` opaque terms (`9/102` in the Round 5 benchmark).
4. **Abstract Lean Models vs Python Implementation TCB**: Machine-checked theorems in `src/lean/` prove soundness of the formal models; only `MorphCertValidator.lean` (`validateStmtCert_sound`) is executed inside Lean's kernel per compiled scalar/FOL theorem. Surface character lexing and non-scalar Mathlib types remain in the audited Python TCB (`docs/THEOREM_INVENTORY.md`, `docs/verification_model.md`).
5. **No Universal Security or Readability Claim**: Passing 12/12 forward and 19/19 reverse adversarial mutation categories validates specific threat models, not universal security. Structural exposition metrics and PRISM sufficiency (`0.9979`) do not replace empirical human-mathematician comprehension studies (none has been conducted yet).
6. **General Logical Equivalence Undecidability**: `morph sync` conservatively returns `UNKNOWN` when neither exact digests, alpha-invariant De Bruijn hashes, nor structural hypothesis strengthening/weakening apply.
