# MORPH Round 4 — Causal Ablation Report

**Epistemic Status**: `EXPERIMENTAL RESULT` (Deterministic compiler ablations in `benchmarks/round4_ablation_results.json` + Live LLM ablations in `benchmarks/round4_experiment_results.json`)

## 1. Deterministic Compiler-Side Causal Ablations (`benchmarks/round4_ablation.py`)

Measured under Lean 4 kernel verification (`astop` telemetry: `IDLE gpu=0.0% cpu=7.7% mem_free=41.3GiB`, wall time `14.64 s`):

### Ablation 1: Lambek + DRT Discourse Engine vs Legacy Round 1 Discourse
| Benchmark Case | Category | R4 Lambek+DRT | Legacy R1 Discourse | Causal Gain |
|----------------|----------|---------------|---------------------|-------------|
| `anaphora_inequality` | Positive (`By the preceding inequality`) | **PROVED** (1 anaphor) | OPEN (`UNRECOGNIZED_DISCOURSE`) | +1 |
| `anaphora_assumption` | Positive (`By the previous assumption`) | **PROVED** (1 anaphor) | OPEN (`UNRECOGNIZED_DISCOURSE`) | +1 |
| `complementary_case` | Positive (`In the second case`) | **PROVED** (1 anaphor) | OPEN (`UNRECOGNIZED_DISCOURSE`) | +1 |
| `natural_let_and_same_arg` | Positive (`Let x be an arbitrary integer`, `By the same argument`) | **PROVED** (1 anaphor) | OPEN (`UNRECOGNIZED_DISCOURSE`) | +1 |
| `ambiguous_quantifier_scope` | Negative (`For every x ... for some y`) | **REJECTED (`QUANTIFIER_SCOPE_AMBIGUITY`)** | Unspecific syntax error | Exact ambiguity diagnosis |
| `discharged_branch_hyp` | Negative (citing Case 1 `h_pos` in Case 2) | **REJECTED (`DISCHARGED_HYPOTHESIS_REFERENCE`)** | Unspecific syntax error | Exact scope soundness |
| **Total** | **6 cases** | **6/6 (100%)** | **0/6 (0%)** | **+100 percentage points** |

### Ablation 2: Common Subproof Sharing (Proof DAG Compression) ON vs OFF
| Benchmark Case | Kernel Verified | IR Nodes (OFF → ON) | Duplicates Removed | IR Bytes (OFF → ON) |
|----------------|-----------------|---------------------|--------------------|---------------------|
| `dag_dup_3x` | PROVED (both) | **4 → 2 (-50.0%)** | 2 | **457 → 294 (-35.7%)** |
| `dag_dup_chain_4x` | PROVED (both) | **5 → 3 (-40.0%)** | 2 | **573 → 415 (-27.6%)** |

### Ablation 3: Context-Pressure-Aware Scoped Scheduling ON vs OFF
| Benchmark Case | Admissibility | Kernel Verified | Peak Live (OFF → ON) | Avg Live (OFF → ON) |
|----------------|---------------|-----------------|----------------------|---------------------|
| `sched_interleaved_2chains` | Preserved | PROVED (both) | 2 → 2 *(antichain floor)* | **1.400 → 1.200 (-14.3%)** |
| `sched_interleaved_3chains` | Preserved | PROVED (both) | 3 → 3 *(antichain floor)* | **2.143 → 1.714 (-20.0%)** |
| Disjoint chains (`MorphRepComplexity.lean`) | Preserved | Lean `decide` | **2 → 1 (-50.0%)** | Strictly reduced |

### Ablation 4: Attribute Grammar & Partial-Operation Constraints ON vs OFF
| Benchmark Case | Attribute Constraints ON | Attribute Constraints OFF |
|----------------|--------------------------|---------------------------|
| `unchecked_partial_div` (`x / y` without `y != 0`) | **Detected** (4 `DIVISION_NONZERO_OBLIGATION`s) | Missed (`DIVISION_NONZERO_OBLIGATION` absent) |
| `guarded_partial_div` (`y != 0` assumed) | **Clean** (0 obligations) | Clean |
| `operator_domain_det_scalar` (`det(x : Int)`) | **Rejected** | Rejected (typechecker) |
| **Total Accuracy** | **3/3 (100%)** | **2/3 (66.7%)** |

### Ablation 5: MDL Prompt Specification Compression
- Full Round 3 Spec (`MORPH_SOURCE_SPEC.md`): `2,796` bytes (`699` est. tokens)
- Compact Round 4 Spec (`MORPH_SOURCE_SPEC_COMPACT.md`): `832` bytes (`208` est. tokens) — **-70.24% static spec compression**

---

## 2. Live LLM Causal Ablations (`benchmarks/round4_experiment_results.json`)

| Ablation Axis | Comparison | `qwen3.5:9b` | `llama3.1:8b` | Causal Conclusion |
|---------------|------------|--------------|---------------|-------------------|
| **Certificate Validation** | Arm D (Certified) vs Arm G (Uncertified) | `6/20` (0 slips) vs `8/20` (**4 slips = 50% drifted!**) | `3/20` vs `3/20` (0 slips) | Certification prevents silent statement drift on real LLM outputs |
| **Discourse vs Compact Python** | Arm E (Discourse) vs Arm D (Compact Python) | **12/20 (12,972 tok)** vs 6/20 (18,673 tok) | 3/20 (13,568 tok) vs 3/20 (16,954 tok) | Compact Lambek+DRT discourse cuts tokens AND doubles verified rate on `qwen3.5:9b` |
| **Prompt Compression** | Arm D (Compact) vs Arm C (Full Spec) | Input **-51.14%**, score `9/20 → 6/20` | Input **-55.29%**, score `5/20 → 3/20` | Removing worked Python examples saves >50% tokens but hurts 8B–9B Python DSL formatting |
| **IR Optimization Safety** | Arm D (Share+Sched ON) vs Arm F (OFF) | `6/20` vs `6/20` (identical) | `3/20` vs `3/20` (identical) | Zero soundness/accuracy regression on short LLM proofs; gains activate on multi-step DAGs |
