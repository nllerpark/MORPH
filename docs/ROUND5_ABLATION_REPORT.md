# MORPH Round 5 — Causal Ablation Report

**Epistemic Status**: `EXPERIMENTAL RESULT` (Raw JSON: `benchmarks/round5_ablation_results.json`, `tests/test_round5_adversarial.py`)

## 1. Certified Exposition Compression ON (Level 4) vs OFF (Level 3) Across All 104 Declarations

| Metric | Compression OFF (Level 3) | Compression ON (Level 4) | Causal Delta |
|--------|--------------------------|--------------------------|--------------|
| Total Derivation Steps | `341` | `189` | **-44.57% (`-152` steps)** |
| Total TeX Exposition Bytes | `156,607` | `125,292` | **-20.00% (`-31,315` bytes)** |
| Mean PRISM Deterministic Sufficiency | `0.9979` | `0.9979` | **0.0000 (zero loss!)** |
| Hypotheses / Typeclasses Dropped | `0` | `0` | **0 (100% preserved)** |

## 2. Contribution of Each Round 4 + Round 5 Component

| Component | Mathematical Role | Independent Verification | Measured Effect |
|-----------|------------------|--------------------------|-----------------|
| **Real `Lean.Environment` Extraction** | Eliminates regex guessing on Lean syntax | 102/102 extracted with exact `Lean.Expr` + `collectAxioms` | Unlocks real Mathlib `.olean` proof terms (`sq_nonneg`, `Matrix.det_mul`, `parallelogram_law_with_norm`) |
| **Reverse Semantics `D_Lean` + Opaque Preservation** | Faithful statement decoding (`MorphReverseSemantics.lean`) | `test_RM09`, `test_RM10`, `test_RM18` | 93/102 full decode + 9/102 honest `PARTIAL_EXPOSITION` (zero silent approximation) |
| **Curry–Howard & Certificate Decompiler** | Scoped derivation recovery (`MorphProofDecompilation.lean`) | `test_01`, `test_RM14`, `test_RM15`, `test_RM17` | Recovers `And`/`Or.elim`/`Exists` witnesses/`Classical.byCases`/`Nat.rec` + mathematical tactic certificates |
| **Round 4 De Bruijn Transducer + Lambek/DRT Re-Parse** | Non-circular exposition certification & sync (`MorphBidirectional.lean`) | `test_04`, `test_05`, `test_RM01–RM08`, `test_RM12`, `test_RM16` | **8/10** full kernel `ROUND_TRIP_VERIFIED`; **19/19 (100%)** adversarial mutation detection |
| **Certified Exposition Compression** | Removes redundant binder echoes, duplicates, chained `Eq.trans` (`MorphExpositionCompression.lean`) | `round5_ablation_results.json` | **-44.57%** steps, **-20.00%** TeX bytes, **0.0000** PRISM sufficiency loss |
| **Deterministic Path vs Optional LLM (Arm F)** | Guarantees zero-hallucination exposition without LLM | `round5_benchmark_results.json` | Deterministic: `0` LLM tokens, `100%` classical/opaque disclosure; Arm F LLM: `4,447` tok, `0/12` certified, missed classical axiom on `3/12` |
