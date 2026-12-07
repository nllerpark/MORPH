# MORPH Round 5 — Information Loss & Impossibility Limits of Proof Decompilation

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphBidirectional.lean`)

## 1. Machine-Checked Non-Injectivity & Impossibility Theorem

**`VERIFIED THEOREM` (`Morph.Bidirectional.forward_non_injective_info_loss`, zero axioms)**:
Exhibits two distinct annotated source proofs `s1 ≠ s2` (differing in authorial commentary `"Use symmetry"` vs `"Direct calculation"` and variable naming style `"alpha_beta"` vs `"x_y"`) that elaborate to the **exact same** kernel proof term (`elaborate s1 = elaborate s2`), and proves:
$$\neg \exists\, g : \mathrm{LeanProofTerm} \to \mathrm{AnnotatedSourceProof},\quad g(\mathrm{elaborate}(s_1)) = s_1 \;\land\; g(\mathrm{elaborate}(s_2)) = s_2.$$

## 2. Four Strictly Distinguished Notions of Reversibility

| Reversibility Level | Achievable Without Extra Metadata? | MORPH Round 5 Guarantee |
|--------------------|-----------------------------------|-------------------------|
| **Semantic Reversibility** (modulo `SemEquiv`) | **YES** (on supported fragment) | Proved in `MorphReverseSemantics.lean` & `MorphBidirectional.lean` (`quotient_roundtrip_id`) |
| **Inferential Proof Reversibility** (valid derivation of same $P$) | **YES** (on Curry–Howard & certificate fragments) | Proved in `MorphProofDecompilation.lean` & `MorphBidirectional.lean` (`reverse_forward_verification`) |
| **Proof-Strategy Recoverability** (exact tactic script) | **PARTIAL / NO in general** | Recovered where Curry–Howard structure survives; otherwise honestly marked `CERTIFIED_ALTERNATIVE_DERIVATION` |
| **Syntactic / Historical Recoverability** (authorial intent, variable choices, motivation, failed attempts) | **IMPOSSIBLE** (`forward_non_injective_info_loss`) | Never fabricated; optional MORPH forward provenance metadata may record supplementary hints without ever becoming required for external Lean proofs |
