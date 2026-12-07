# MORPH Round 5 — Experimental Results (104 Declarations, 6 Arms)

**Epistemic Status**: `EXPERIMENTAL RESULT` (Raw JSON: `benchmarks/round5_benchmark_results.json`)
**Wall-Clock Time**: `79.74 s` (including live Lean 4 extraction across 4 tiers, 10 true Lean-kernel round-trip verifications, Level 6 project generation, and separated Arm F LLM baseline).
**ASTOP Hardware Telemetry**:
- Before: `IDLE gpu=0.0% cpu=19.2% mem_free=51.2GiB`
- After (immediately following optional Arm F Ollama run): `BUSY gpu=91.0% cpu=41.1% mem_free=49.6GiB`

---

## 1. Benchmark Coverage Across 4 Mathematical Tiers (104 Declarations, Zero Yang-Mills/GRH)

| Tier | Description | Target | Extracted | Clean Axioms | Proof Terms Extracted | Fully Decoded Stmts | Partial (Opaque Preserved) | Mean PRISM Sufficiency (L4) |
|------|-------------|--------|-----------|--------------|-----------------------|---------------------|----------------------------|-----------------------------|
| **Tier A** | External human-written elementary Lean (poly/ineq/rat/int/quant/logic/decide) | 30 | **30/30** | 30/30 | 30/30 | **30/30 (100%)** | 0 | **1.0000** |
| **Tier B** | Real prebuilt Mathlib undergrad (algebra/fields/abs/matrix det & trace) | 30 | **28/30*** | 28/28 | 28/28 | **28/28 (100%)** | 0 | **0.9926** |
| **Tier C** | Real prebuilt Mathlib advanced (Hilbert/norms/inner/parallelogram/PSD/topology) | 20 | **20/20** | 20/20 | 20/20 | **15/20 (75%)** | **5** (`dist`, `id`) | **1.0000** |
| **Tier D** | Structured multi-lemma, case, induction, hazards + MORPH Lean metatheory | 24 | **24/24** | 24/24 | 24/24 | **20/24 (83.3%)** | **4** (custom metatheory ops) | **1.0000** |
| **TOTAL** | **All 4 Tiers** | **104** | **102/104** | **102/102** | **102/102** | **93/102 (91.2%)** | **9/102 (8.8%)** | **0.9979** |

*\*Note on 2 missing Tier B names (`mul_zero`, `zero_mul`): absent from the 4 imported Tier B submodules (they live in `Mathlib.Algebra.GroupWithZero.Defs`), honestly reported as `missing` without fabrication.*

---

## 2. Six-Arm Comparison Summary (Arms A–E Deterministic vs Separated Optional Arm F)

| Arm | Mode | LLM Required? | Statements Decoded | Proof Reconstruction | Certified Semantic / Provenance | Exposition Compression vs L3 | Adversarial Mutation Detection |
|-----|------|---------------|--------------------|----------------------|----------------------------------|------------------------------|--------------------------------|
| **A** | Raw Lean source | No | Requires Lean fluency | Raw tactic/term syntax | Kernel-only (no human TeX) | — | — |
| **B** | Lean `ppExpr` pretty-printing | No | Raw Lean notation (`∀ {R} [inst]`) | None (type only) | Type only | — | — |
| **C** | MORPH Level 1 Statement TeX | No | **93/102 full + 9 opaque** | None (explicitly labeled) | Sync manifest + De Bruijn hash | Statement-only | **19/19 (100%)** |
| **D** | MORPH Level 3 Structured Proof | No | **93/102 full + 9 opaque** | **102/102** scoped derivations | PRISM `0.9979`, full provenance | Baseline (`341` steps, `156.6 KB`) | **19/19 (100%)** |
| **E** | MORPH Level 4 Certified Compressed | No | **93/102 full + 9 opaque** | **102/102** compressed + **8/10** true kernel round-trip | PRISM `0.9979`, **100%** classical/hazard/opaque preservation | **-44.57% steps (`189`), -20.00% TeX bytes (`125.3 KB`)** | **19/19 (100%)** |
| **F** | Optional Local LLM (`qwen3.5:9b`, 12 decls, *strictly separated*) | **Yes** (`4,447` tok, `45.5 s`) | Free-form prose | Unverified narrative | **0/12 certified**; omitted classical-axiom warning on **3/12** declarations | Uncontrolled | Uncertified |

## 3. True End-to-End Round-Trip Verification (`Lean → Controlled Discourse → Forward MORPH → Lean Kernel`)
On 10 diverse Tier A + D theorems (`elem_01_sq_sum`, `elem_07_am_gm_2`, `elem_11_rat_div_cancel`, `elem_14_int_succ_lt`, `elem_17_int_trans`, `elem_27_pythag_345`, `struct_01_lemma_a`, `struct_03_chain_3`, `struct_08_eq_chain`, `struct_18_comp_cert_large`):
- **8/10 (80.0%)** achieved full **`ROUND_TRIP_VERIFIED`** through Lean 4's kernel.
- **2/10** (`elem_07_am_gm_2`, `elem_11_rat_div_cancel`) achieved **`EXPOSITION_SEMANTICALLY_CERTIFIED`** (exact De Bruijn statement hash preserved on forward re-parse, while forward tactic routing on the reconstructed discourse needed an explicit `sq_nonneg`/`field_simp` directive).

## 4. Reproducible Human-Mathematician Evaluation Protocol (No Fabricated Human Data)
No human participants were fabricated. Structural metrics do NOT establish human comprehension by themselves. An authorized future IRB-approved mathematician study should compare Arms A, B, D, and E across 20 stratified Mathlib/project theorems measuring: (1) assumption identification accuracy, (2) dependency identification accuracy, (3) seeded-error detection rate (using `RM01–RM19`), (4) reading time, and (5) confidence calibration.
