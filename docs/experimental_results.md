# Consolidated Experimental Results (Rounds 2–5)

All raw experimental logs are preserved in `benchmarks/`. This record distinguishes development vs held-out sets, notes resource asymmetries honestly, and reports exact denominators.

## 1. Round 2 — Initial Local-LLM Blind Benchmark (`benchmarks/llm_blind_results.json`)
- **Model**: `llama3.1:8b` (local Ollama), 8 theorems, strict prompt leak-guard (zero Lean syntax in MORPH prompts), max 2 repair rounds.
- **Result**: Blind MORPH **4/8 (50%)** (`1/8` first-pass, 100% certified, `37.1 s`, `1,719` output tok) vs Direct Lean 4 **0/8 (0%)** (`126.6 s`, `1,909` output tok).

## 2. Round 3 — Controlled 40-Theorem × 3-Arm × 2-Model Experiment (`benchmarks/controlled_experiment_results.json`)
- **Controls**: 40 theorems (**25 dev + 15 held-out**), randomized order, `temperature=0.1`, `seed=42`, `max_repairs=1`, `num_predict=384`, `think: false` for `qwen3.5:9b`.
- **Arms**: A = Direct Lean 4; B = Blind MORPH (full `MORPH_SOURCE_SPEC.md`, zero Lean hints); C = Assisted Lean 4 (domain lemma/tactic hints).

| Model | Arm A (Direct Lean) | Arm B (MORPH Blind, 100% Cert) | Arm C (Assisted Lean) | Held-Out (15) A / B / C | McNemar B vs A |
|-------|---------------------|--------------------------------|-----------------------|-------------------------|----------------|
| `llama3.1:8b` | 1/40 (2.5%) | **14/40 (35.0%)**, CI `[0.221, 0.505]` | 6/40 (15.0%) | 1/15 / 2/15 / 2/15 | $p = 0.000977$ |
| `qwen3.5:9b` | 5/40 (12.5%) | **26/40 (65.0%)**, CI `[0.495, 0.779]` | 3/40 (7.5%) | 4/15 / 7/15 / 0/15 | $p = 4.9\times 10^{-5}$ |

*Caveat noted in Round 3*: Uncached repetition of the 699-token full spec caused Arm B to use ~4× more input tokens than Direct Lean (`67k–78k` vs `15k–19k`).

## 3. Round 4 — Controlled 7-Arm × 20-Fresh-Held-Out-Theorem × 2-Model Experiment (`benchmarks/round4_experiment_results.json`)
- **Controls**: **20 completely fresh held-out theorems** (`H01–H20`), `temperature=0.1`, `seed=42`, `max_repairs=1`, `num_predict=320`, wall time `1371.01 s`, Apple M4 Max (`astop`: pre `IDLE gpu=0%`, mid `BUSY gpu=56%`, end `BUSY gpu=78%`).
- **Important Resource Asymmetry Note**: Arm B (Assisted Lean) received an explicit **per-theorem Mathlib tactic hint** (`assisted_lean_hint`) and has **0/20 certified statement preservation**, whereas MORPH Arms C/D/E received **zero per-theorem hints** (blind theorem statement only) and enforced **100% certified statement preservation**.

| Arm | `qwen3.5:9b` Verified (Cert) | `qwen3.5:9b` In Tok | `llama3.1:8b` Verified (Cert) | `llama3.1:8b` In Tok |
|-----|------------------------------|---------------------|-------------------------------|----------------------|
| **A** Direct Lean (blind) | 6/20 (0 cert) | 6,873 | 2/20 (0 cert) | 7,282 |
| **B** Assisted Lean *(per-thm hint!)* | 15/20 (0 cert) | 10,381 | 10/20 (0 cert) | 12,395 |
| **C** MORPH R3 Python (Full Spec) | 9/20 (9 cert) | 38,220 | 5/20 (5 cert) | 37,917 |
| **D** MORPH R4 Python (Compact Spec) | 6/20 (6 cert) | 18,673 (-51.1%) | 3/20 (3 cert) | 16,954 (-55.3%) |
| **E** MORPH R4 Discourse (Lambek+DRT) | **12/20 (12 cert)** | **12,972 (-66.1%)** | 3/20 (3 cert) | **13,568 (-64.2%)** |
| **F** MORPH R4 Unopt (No Share/Sched) | 6/20 (6 cert) | 18,673 | 3/20 (3 cert) | 16,555 |
| **G** MORPH R4 Uncertified *(diagnostic)* | *8/20 (0 cert, **4 slips = 50%!**)* | 16,327 | *3/20 (0 cert, 0 slips)* | 16,583 |

- **Key Takeaways**: (1) Round 4 Discourse (`Arm E`) doubled blind Direct Lean on `qwen3.5:9b` (`12/20` vs `6/20`) while cutting input tokens by 66.1% vs Arm C; (2) disabling certification (`Arm G`) allowed 4/8 passing proofs to silently drift from the target statement; (3) stripping worked examples from Python spec (`Arm D`) saved >51% tokens but lowered Python DSL accuracy vs full spec (`Arm C`).

## 4. Round 5 — 104-Declaration Deterministic Reverse Benchmark & Ablations (`benchmarks/round5_benchmark_results.json`)
- **Zero LLM in Arms A–E**; 4 mathematical tiers (30 Tier A external elementary Lean, 30 Tier B Mathlib undergrad, 20 Tier C Mathlib advanced Hilbert/norms/PSD/topology, 24 Tier D structured + MORPH metatheory), wall time `79.74 s`.
- **Exact Measured Denominators**:
  - Extracted cleanly from live `Lean.Environment`: **102/104** (2 missing Tier B names `mul_zero`/`zero_mul` were absent from the imported submodule list and reported as `missing`).
  - Clean axioms & proof terms extracted: **102/102** extracted declarations.
  - Fully decoded semantic statements: **93/102 (91.2%)**; partial expositions with explicit opaque terms: **9/102 (8.8%)** (`dist_comm`, `dist_triangle`, `dist_self`, `dist_nonneg`, `continuous_id`, and 4 MORPH metatheory theorems).
  - True Lean-kernel round-trip verification: **8/10** reached `ROUND_TRIP_VERIFIED`; **2/10** (`elem_07_am_gm_2`, `elem_11_rat_div_cancel`) reached `EXPOSITION_SEMANTICALLY_CERTIFIED`.
  - Exposition compression (Level 4 vs Level 3): steps **`341 → 189` (-44.57%)**, TeX size **`156,607 → 125,292` bytes (-20.00%)**, PRISM deterministic sufficiency score **`0.9979`** before and after compression (measures deterministic coverage over 9 audit questions; does not by itself constitute a formal proof of semantic equivalence).
  - Adversarial mutation detection: **19/19 (100%)** targeted reverse mutation categories detected (not claimed as universal security coverage).
  - **Separated Optional Arm F (`qwen3.5:9b`, 12 declarations)**: `0/12` certified, omitted classical-axiom warnings on `3/12` declarations (`4,447` tokens, `45.53 s`).
  - **Human-Subject Evaluation**: **None conducted.** Structural and PRISM metrics do not establish actual human comprehension.
