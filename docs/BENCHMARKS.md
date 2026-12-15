# MORPH Benchmarks, Ablations, and Empirical Results

This document consolidates MORPH's deterministic verification benchmarks,
internally frozen theory-sensitive paired benchmarks, historical reproductions,
and local LLM evaluations. Every number is verified against raw archived JSON
outputs. No private research names, private filesystem paths, or raw private
model responses are exposed.

> [!IMPORTANT]
> **Provenance, Independence, and Statistical Disclosures**:
> - **No third-party public preregistration**: All benchmark specifications and
>   locks below were **internally frozen** (SHA-256 hashed locally prior to
>   execution), not publicly preregistered in an external registry.
> - **Development-informed vs. unestablished-independence suites**: Historical
>   Round 3 (`n=40`), Round 4 (`n=20`), and v0.7.0 longitudinal suites are
>   **development-informed**. The frozen 140-case general suite
>   (`morph-expanded-140-v1`) and its 14-case common-support slice
>   (`morph-expanded-140-v1-common-support-14`) are labeled
>   **`externally_sourced_unestablished_independence`**: statements were authored
>   from external textbook/course topic families with proof witnesses excluded
>   from prompts, but independence from LLM pretraining data is unestablished.
>   **Do not treat these as independent held-out LLM evaluations.**
> - **Pooled McNemar dependence**: Pooling across models (`n=42`: `14` problems
>   × `3` models) or models × arms (`n=84`) repeats the same `14` problems across
>   rows, violating McNemar's i.i.d. independence assumption. Pooled McNemar
>   `p`-values are therefore reported as **descriptive summaries only**; the
>   non-repeated paired tests are the per-model per-arm exact McNemar tests
>   (`n=14`).
> - **Common-support scores vs. unmeasured full-suite conservative lower bounds**:
>   In Section 4, only the `14` common-support cases were evaluated with local
>   LLMs. Dividing accepted counts by `140` (or `420`) yields **conservative
>   lower bounds** assuming `0` passes on the `126` unmeasured cases — **not**
>   observed full-suite pass rates (in particular, `direct_lean` and
>   `search_assisted_lean` were not run on the other `126` cases).
> - **Local-only evaluation subjects**: All model-assisted runs used locally
>   installed Ollama models on loopback (`127.0.0.1`) with full SHA-256 digest
>   verification and zero hosted API calls.

---

## 1. Separated Deterministic Verification Suite (`0` LLM Calls)

Measured deterministically against the release candidate (`0` LLM calls; Lean
`v4.36.0` core + isolated local Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`,
Lean `v4.35.0`):

| Category | Passed / Total | Failures / Errors / Skipped | Wall Time |
|---|---:|---:|---:|
| Forward compilation & error recovery | `111 / 111` | `0 / 0 / 0` | `215.6s` |
| Semantic preservation, reverse & round-trip | `153 / 153` | `0 / 0 / 0` | `995.8s` |
| Adversarial certification & security | `89 / 89` | `0 / 0 / 0` | `565.1s` |
| **Total deterministic suite** | **`353 / 353`** | **`0 / 0 / 0`** | **`1776.5s`** |

Post-change targeted regressions additionally verified:
- `tests/test_reverse_dependent_nat_bridge.py`: `10 / 10` OK
- `tests/test_reverse_kernel_certificate.py`: `18 / 18` OK
- `tests/test_kernel_replay_integration.py` (pinned local Mathlib): `2 / 2` OK
  (`TensorProduct.add_tmul` and `Nat.card α = Fintype.card α` retain hazards
  when `roundtrip=False` and discharge cleanly via
  `KERNEL_RECONSTRUCTION_VERIFIED` when `roundtrip=True`; opaque
  `Nat.card (Fin n)` fails closed even under replay)
- Combined reverse/adversarial/benchmark policy batch: `143 / 143` OK (`98.1s`)

---

## 2. Internally Frozen Theory-Sensitive Paired Benchmark & Isolated Ablations

Compares the last published commit (`2b07517`, pre-theory baseline), the full
release candidate (`current_full`), and isolated feature ablations on identical
fixed inputs (**compiler/theory effects**, zero LLM variance).

### 2.1 Dependent Nat/Fin/Pi Serialized Wire (`MorphSerializedWire.lean`)

| Suite & Subset | `2b07517` Baseline | Candidate (v1) | Candidate (v2) | `ablation_no_serialized_wire_cert` | Notes |
|---|---:|---:|---:|---:|---|
| Internally frozen v1 valid (`n=6`) | `0 / 6` | `1 / 6` | **`4 / 6`** | `0 / 6` | Verified nonzero `OfNat.ofNat` + `HAdd.hAdd`/`Nat.add` metadata raises valid certification `1/6 → 4/6`. The remaining `2/6` fail closed honestly because Lean 4 abstracts compound `Nat.succ_pos` proofs into `._proof_1` auxiliary constants. |
| Internally frozen v1 negative (`n=6`) | `0 / 6` (no checker) | **`6 / 6` rejected** | **`6 / 6` rejected** | `0 / 6` (disabled) | `0` false acceptances across unbound local, mismatched positivity witness, wrong universe, duplicate JSON key, unknown extra field, forged index. |
| Separately frozen v2 valid (`n=4`) | `0 / 4` | — | **`4 / 4`** | `0 / 4` | `HAdd`, beta-applied `OfNat`, `Nat.succ`/`Nat.add`, and `Fin.mk` definitions certified end-to-end. |
| Separately frozen v2 negative (`n=3`) | `0 / 3` | — | **`3 / 3` rejected** | — | Mismatched `OfNat` dictionary (`9` vs `4`), wrong `HAdd` universe (`u_1`), wrong `Add` instance (`instAddInt`) rejected in both Python and Lean. |

### 2.2 Algebraic/Typeclass Decoding & Exposition Compression

- **`TensorProduct` decoding**: `(m₁ + m₂) ⊗ₜ[R] n = m₁ ⊗ₜ[R] n + m₂ ⊗ₜ[R] n`
  moved from `fully_decoded=False` (`1` opaque term) in `2b07517` to
  `fully_decoded=True` (`0` opaque terms) in `current_full`, while retaining
  `TENSOR_PRODUCT_TMUL_OUTSIDE_CERT_FRAGMENT` fail-closed until discharged by
  exact kernel replay (`KERNEL_RECONSTRUCTION_VERIFIED`, replay not synthesis).
- **Exposition compression**: across `8` multi-step derivations,
  `enable_compression=True` reduced step count from `29` (`ablation_no_compression`)
  to `10` (`-65.5%`) while preserving scope.
- **Forbidden-axiom negative controls**: `sorryAx` and custom axioms are
  rejected from proof certification (`clean_axioms=False`,
  `derivation_certified=False`, `roundtrip_verified=False`).

### 2.3 Bounded DAG Sharing Scaling (`depths d = 4..24`) — Baseline Reconciliation

Three distinct regimes are explicitly separated so there is no ambiguity between
`0/5`, `3/5`, and `5/5`:
- **`2b07517` baseline (`0 / 5`)**: lacked `kernel_certificate.py` and `proofDag`
  extraction completely.
- **Candidate v1 (`3 / 5`)**: under the initial default `value_depth=16`,
  `d = 4, 8, 12` passed kernel verification while `d = 16, 20` failed closed
  with `depth_limit`.
- **Candidate v2 (`5 / 5` on v1 depths `d = 4..20`, plus `d = 24` in v2)**:
  with configurable bounded `value_depth=64, max_dag_nodes=10_000`:

| Depth / Budget Control | `dag_nodes` | `tree_expansion` | `current_full` (DAG shared) | `ablation_no_dag_sharing` (tree-unrolled) | Byte Delta |
|---|---:|---:|---|---|---:|
| `d = 4` | `18` | `78` | `908` B (`ok=True`) | `985` B (`ok=True`) | `-7.8%` |
| `d = 8` | `22` | `130` | `1,461` B (`ok=True`) | `1,681` B (`ok=True`) | `-13.1%` |
| `d = 12` | `26` | `182` | `2,021` B (`ok=True`) | `2,385` B (`ok=True`) | `-15.3%` |
| `d = 16` | `30` | `234` | `2,581` B (`ok=True`) | `3,093` B (`ok=True`) | `-16.6%` |
| `d = 20` | `34` | `286` | `3,141` B (`ok=True`) | `3,801` B (`ok=True`) | `-17.4%` |
| `d = 24` (separately frozen v2) | `38` | `338` | `3,701` B (`ok=True`) | `4,509` B (`ok=True`) | `-17.9%` |
| Tight `max_dag_nodes=8` | `13` | — | Fail-closed (`node_limit`) | Fail-closed | Safe budget cap |
| Tight `max_emitted_bytes=100` | `26` | — | Fail-closed (`byte budget`) | Fail-closed | Safe budget cap |

### 2.4 Cached Identical LLM Output Replay (Compiler-Only Effect Isolation)

Replaying `33` identical cached pilot MORPH-arm LLM responses (`0` new LLM
inference, `0` prompt change) against `2b07517` vs. `current_full`:
- **Environment confounder disclosed**: `2b07517` did not support
  `MORPH_MATHLIB_DIR` in `env_config.py`, so `lean-mathlib` verification deltas
  reflect isolated-workspace resolution rather than parser changes.
- **Unconfounded parse deltas**: `morph_tex` gained `+1` parsed (`1/12 → 2/12`)
  from generic `_expand_numeric_products`; `morph_discourse` (`4/9 → 4/9`) and
  `morph_python` (`2/12 → 2/12`) showed `0` static-replay parse delta. Diagnosis
  confirmed static failures were predominantly off-grammar model outputs
  (`7/12` `PYTHON_SYNTAX_ERROR` in Python; `7/12` free-form prose
  `UNRECOGNIZED_DISCOURSE` in TeX), properly rejected fail-closed.

---

## 3. Historical Reproduction (Development-Informed, Exact Digests, Zero Regression)

Reproduced historical Round 3 Python (`n=40`) and Round 4 Discourse (`n=20`) on
pre-curation baseline vs. current candidate with exact historical model digests,
identical cases, matched budgets, and independent `Lean.Meta.isDefEq` +
`ALLOWED_AXIOMS` auditing (`exact-v2`):

| Suite & Arm | Model & Verified Digest | Baseline (`first / final` exact) | Candidate (`first / final` exact) | Delta |
|---|---|---:|---:|---|
| Round 3 Python (`n=40`) | `llama3.1:8b` (`46e0c10c...`, `Q4_K_M`) | `11 / 14` | `11 / 14` | `0` (identical) |
| Round 3 Python (`n=40`) | `qwen3.5:9b` (`6488c96f...`, historical GGUF `Q4_K_M`) | `19 / 29` | `19 / 29` | `0` (identical) |
| Round 4 Discourse (`n=20`) | `llama3.1:8b` (`46e0c10c...`, `Q4_K_M`) | `3 / 4` | `3 / 4` | `0` (identical) |
| Round 4 Discourse (`n=20`) | `qwen3.5:9b` (`6488c96f...`, historical GGUF `Q4_K_M`) | `5 / 14` | `5 / 14` | `0` (identical) |

*(Preserved public v0.7.0 longitudinal baseline on the 40-case development suite:
`480/480` cells across 4 arms × 3 models showed no significant paired drift
between frozen baseline and post-milestone rerun; exact McNemar `p ≥ 0.289`.)*

---

## 4. General 140-Case Suite & Targeted 14-Case Common-Support Local LLM Comparison

- **Internally frozen 140-case suite** (`morph-expanded-140-v1`, status
  `externally_sourced_unestablished_independence`): `20` cases each across
  `arithmetic`, `algebra`, `linear_algebra`, `analysis`, `logic`, `topology`,
  and `dependent_higher` (`140/140` reference proofs kernel-verified with zero
  `sorry`; `140/140` minimal `checker_imports` verified).
- **Verified MORPH frontend support probes**: `24/140` Python, `23/140`
  Discourse, `15/140` TeX, and **`14/140` common across all 5 arms**
  (`arithmetic_14, 15, 16, 20`, `algebra_07, 08, 09`, `analysis_01..07`).
- **Installed local models (loopback-only)**: `qwen3.5:4b`
  (`7f3251fa6878a78a606bcb3c074283306e5ad2ea411a7774a9dd98a4bc7f2d13`, `nvfp4`),
  `llama3.1:8b` (`46e0c10c039e019119339687c3c1757cc81b9da49709a3b3924863ba87ca666e`,
  `Q4_K_M`), `qwen3.5:9b`
  (`d63f830f28d515fefea546f213fca7a75e9dd5176ef51a6deabc952d1c99a911`, `nvfp4`);
  `temp=0.1`, `seed=42`, `max_tokens_per_pass=384`, `max_passes=2`, `num_ctx=32768`.

### 4.1 Prompt-Only vs. Compiler-Only Root-Cause Analysis (`llama3.1:8b`)

In the initial 210-cell run, `llama3.1:8b` scored `0/14` on `morph_python` and
`0/14` on `morph_discourse` despite scoring `14/40` and `4/20` historically. An
internally frozen 2×2 crossed experiment (identical model/digest/compiler/budgets)
crossed `Historical_12` and `New_14` against `P_old` (historical compact grammar)
and `P_new` (prior prose `docs/MORPH_SOURCE_SPEC.md`, which omitted `Assume`,
`Therefore`, and explicit Python syntax constraints):
- On `New_14`: `morph_python` (`n=14`, non-repeated): `P_old` `5/14` vs. `P_new`
  `0/14` (`5` collapsed vs. `0` gained, exact McNemar `p = 0.0625`);
  `morph_discourse` (`n=14`, non-repeated): `P_old` `5/14` vs. `P_new` `0/14`
  (`5` collapsed vs. `0` gained, exact McNemar `p = 0.0625`). All `5/5` recovered
  discourse cases were implication theorems requiring `Assume`.
- Descriptive pooled summary across `New_14` Python+Discourse (`28` paired cells,
  repeating the `14` problems across 2 arms): `10/28` vs. `0/28` (`10` vs. `0`,
  descriptive McNemar `p = 0.00195`). Across all `40` crossed cells: `15` vs. `1`
  (descriptive `p = 0.00052`).
- **Causal conclusion**: The collapse was caused by **prompt grammar omissions**
  in the prior `docs/MORPH_SOURCE_SPEC.md` prose, not a compiler regression.

### 4.2 Before vs. After General `MORPH_SOURCE_SPEC.md` Fix (All 3 Local Models)

After adding the missing general grammar rules (`Assume`, `Therefore`, unique
step names, no `import`/loops, `==` for equality, valid `by=` names) to
[MORPH_SOURCE_SPEC.md](MORPH_SOURCE_SPEC.md) (zero target-answer leakage;
unchanged `morph_tex` control arm):

#### Per-Model Non-Repeated Paired Results (`n=14` Common-Support Cases)

| Model | Arm | Pre (`first / final`, `/14`) | Post (`first / final`, `/14`) | Post 95% Wilson CI | Paired `0→1` / `1→0` | Exact McNemar `p` (non-repeated `n=14`) |
|---|---|---:|---:|---|---:|---:|
| `qwen3.5:4b` | `morph_python` | `3 / 4` (`28.6%`) | **`11 / 11` (`78.6%`)** | `[52.4%, 92.4%]` | `7` / `0` | **`0.0156`** |
| `qwen3.5:4b` | `morph_discourse` | `10 / 11` (`78.6%`) | **`11 / 11` (`78.6%`)** | `[52.4%, 92.4%]` | `2` / `2` | `1.000` |
| `qwen3.5:4b` | `morph_tex` (unchanged control) | `1 / 3` (`21.4%`) | `1 / 3` (`21.4%`) | `[7.6%, 47.6%]` | `0` / `0` | `1.000` |
| `llama3.1:8b` | `morph_python` | `0 / 0` (`0.0%`) | **`1 / 5` (`35.7%`)** | `[16.3%, 61.2%]` | `5` / `0` | `0.0625` |
| `llama3.1:8b` | `morph_discourse` | `0 / 0` (`0.0%`) | `1 / 1` (`7.1%`) | `[1.3%, 31.5%]` | `1` / `0` | `1.000` |
| `llama3.1:8b` | `morph_tex` (unchanged control) | `0 / 1` (`7.1%`) | `0 / 1` (`7.1%`) | `[1.3%, 31.5%]` | `0` / `0` | `1.000` |
| `qwen3.5:9b` | `morph_python` | `5 / 8` (`57.1%`) | **`8 / 9` (`64.3%`)** | `[38.8%, 83.7%]` | `3` / `2` | `1.000` |
| `qwen3.5:9b` | `morph_discourse` | `7 / 7` (`50.0%`) | **`9 / 9` (`64.3%`)** | `[38.8%, 83.7%]` | `4` / `2` | `0.6875` |
| `qwen3.5:9b` | `morph_tex` (unchanged control) | `4 / 4` (`28.6%`) | `4 / 4` (`28.6%`) | `[11.7%, 54.7%]` | `0` / `0` | `1.000` |

*(Preserved baseline Lean arms on the same `14` cases: `qwen3.5:4b` `direct_lean` `2/3`, `search_assisted_lean` `3/5`; `llama3.1:8b` `direct_lean` `0/0`, `search_assisted_lean` `2/3`; `qwen3.5:9b` `direct_lean` `1/6`, `search_assisted_lean` `8/8`.)*

#### Pooled Descriptive Summary (`n=42` Common-Support Cells = `14` Problems × `3` Models)

| Arm | First Pass (`/42` observed) | Final Pass (`/42` observed) | Unmeasured Full-Suite Conservative Lower Bound (`/420`)* | Pre → Post Paired (`0→1` / `1→0`, descriptive pooled McNemar `p`†) |
|---|---:|---:|---:|---|
| **`morph_python`** | **`20 / 42` (`47.6%`)** | **`25 / 42` (`59.5%`)** | `≥ 25 / 420` (`≥ 6.0%`) | `12 → 25` (`15` / `2`, descriptive `p = 0.00235`) |
| **`morph_discourse`** | **`21 / 42` (`50.0%`)** | **`21 / 42` (`50.0%`)** | `≥ 21 / 420` (`≥ 5.0%`) | `18 → 21` (`7` / `4`, descriptive `p = 0.549`) |
| `search_assisted_lean` (preserved) | `13 / 42` (`31.0%`) | `16 / 42` (`38.1%`) | `≥ 16 / 420` (`≥ 3.8%`, `126` cases unmeasured) | unchanged baseline |
| `direct_lean` (preserved) | `3 / 42` (`7.1%`) | `9 / 42` (`21.4%`) | `≥ 9 / 420` (`≥ 2.1%`, `126` cases unmeasured) | unchanged baseline |
| `morph_tex` (unchanged control) | `5 / 42` (`11.9%`) | `8 / 42` (`19.0%`) | `≥ 8 / 420` (`≥ 1.9%`) | `8 → 8` (`0` / `0`, `p = 1.000`) |

\* Conservative lower bounds assume `0` passes on the `126` unmeasured cases outside the `14`-case common-support slice; they are **not** observed full-suite pass rates.
† Descriptive only: pooling across `3` models repeats the same `14` problems and does not satisfy i.i.d. McNemar independence.

---

## 5. Artifact Provenance, Original vs. Sanitized SHA-256 Digests, and Availability

All `18` public reproducibility artifacts are indexed in
[benchmarks/reproducibility/manifest.json](../benchmarks/reproducibility/manifest.json)
and verified end-to-end (file hashes, zero PII/path leaks, and rerun aggregate
counts/McNemar `p`-values) by
[benchmarks/verify_reproducibility.py](../benchmarks/verify_reproducibility.py).
Three files are sanitized/derived (`sanitized = true`); their **original**
archived SHA-256 (or derivation provenance) and **public sanitized** SHA-256
are both recorded below. For
local LLM result JSONs, both the **file SHA-256** and the runner's internal
`results_sha256` payload digest are reported.

| Public Artifact | Status | Original SHA-256 | Public / Sanitized SHA-256 |
|---|---|---|---|
| [benchmarks/models.json](../benchmarks/models.json) | Original | `08c5fd7529c610db205caad1bc79898529bc6afc2439ea2468f2f1c4e5dfbe55` | identical |
| [docs/MORPH_SOURCE_SPEC.md](MORPH_SOURCE_SPEC.md) (post-spec-fix) | Original | `20d4e3194f02f3363385a46e1cdec947db350feea8bcf02e94b86bf2b42ddb43` | identical (`pre-fix` snapshot: `8f5948a40a9f89c444a78b58b8976df85878ca952a20dae2019ec77001e16c1e`) |
| [suite_140/cases_v1.json](../benchmarks/reproducibility/suite_140/cases_v1.json) (`140` cases) | Original | `b392d65322aaf24bd7caaf000ceb431fff8a641eff90177ad66e462a1bcc60a5` | identical |
| [targeted_14/cases_v1.json](../benchmarks/reproducibility/targeted_14/cases_v1.json) (`14` cases) | Original | `be5f3f1b36192408c0250f33d64028cc4c5bb757ded9dc3aa97c152fdcb0cb27` | identical |
| [targeted_14/results_14_common.json](../benchmarks/reproducibility/targeted_14/results_14_common.json) (`210` records) | Original | `10d9ca57c6033ca33e469faee31c96fdacebb3fb53cdc7f647ea68f47a14315d` (payload `results_sha256`: `e4875b9d41aecb87f0551171b7c4c61bb8e8583e841de00599b41c29b1b47cf7`) | identical |
| [targeted_14_specfix_v2/results_14_morph_specfix_v2.json](../benchmarks/reproducibility/targeted_14_specfix_v2/results_14_morph_specfix_v2.json) (`126` records) | Original | `340f24aebfbad5c15ee4cac8ed90e308d1031afef7bd7ad741125b735e758e84` (payload `results_sha256`: `c6bda21e5d4584f3c0c330e78979dd391c0205b4c1524d1110716f82d3822138`) | identical |
| [theory_ablations/theory_benchmark_v1.sanitized.json](../benchmarks/reproducibility/theory_ablations/theory_benchmark_v1.sanitized.json) | **Sanitized** (local paths & label redacted) | `36e0622446e3627f67333c8f51f5d52d6c1a4f1974a60cfdd1003e808bcd4c9b` | `f6ffd0bc7e7a253b233701d81db990c558a0306089913461dfe730e583e5815c` |
| [theory_ablations/results_ABC.sanitized.json](../benchmarks/reproducibility/theory_ablations/results_ABC.sanitized.json) | **Sanitized** (`4` traceback paths redacted) | `d0b70a0f19c5f365ecc9bedef8488934efe1a6f5e246ac16434b3a7779bb932a` | `dd6fd1ea948d92728c6eeafb7f1df57560ba38d41fcf9e871989586d73fabdd1` |
| [theory_ablations/results_DE.json](../benchmarks/reproducibility/theory_ablations/results_DE.json) | Original | `282a517dd4c6f371de7216d575abeee8a957de9f000202b2e4d0b18cb5651f72` | identical |
| [theory_ablations/theory_benchmark_heldout_v2.json](../benchmarks/reproducibility/theory_ablations/theory_benchmark_heldout_v2.json) | Original | `a9cff7e7f163807049d8653470006abdfe86ed23bbe7168f1225f20dbe2a4e81` | identical |
| [theory_ablations/results_v2_and_heldout.json](../benchmarks/reproducibility/theory_ablations/results_v2_and_heldout.json) | Original | `bfb35c7784e49e0791a61ca70bd155085b48e9d89ab2724593affa211c037140` | identical |
| [llama_rca/rca_design_v1.json](../benchmarks/reproducibility/llama_rca/rca_design_v1.json) | Original | `2b4efcf25824291af067b2e3ddb0d72ad615c19b03697f044987f61f268f6e30` | identical |
| [llama_rca/rca_results_v1.json](../benchmarks/reproducibility/llama_rca/rca_results_v1.json) | Original | `2a472d8f406ec8ec0f7dd09d5e61c005ed0744c9d07b1a421fbd383057cc963d` | identical |
| [historical_exact_v2/summary_240.json](../benchmarks/reproducibility/historical_exact_v2/summary_240.json) (`240` records) | **Sanitized summary** (aggregated from `240` per-case JSONs) | derived from `240` archived `exact-v2` files | `4770b8169b8d5e792c00898b85e39122b0741bfb69f7b20a40ac383ce63682f5` |

### Explicitly Unavailable / Non-Vendored Artifacts

- **Raw per-pass local LLM response captures** (pilot capture v5, targeted-14 raw completions, Llama 2×2 RCA raw completions): **privately archived, not redistributed** by repository policy. All per-record verification statuses, diagnostic codes, token/time metrics, and source SHA-256 digests are preserved in the public JSON files above.
- **Local Ollama model weights** (`qwen3.5:4b`, `qwen3.5:9b`, `llama3.1:8b`): multi-gigabyte third-party weights are not vendored in git; exact digests are pinned in [benchmarks/models.json](../benchmarks/models.json).
- **Pinned isolated Mathlib checkout** (`56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean `v4.35.0`): external repository configured via `MORPH_LEAN_WORKSPACE`.
- **Pre-theory baseline worktree (`2b07517`)**: public commit on `origin/main`; create a local git worktree at `2b07517` to rerun paired pre-theory comparisons.

### Publicly Reproducible Commands (Included in Repository)

```sh
# 1. Build Lean 4 formal library (23 modules, 318 theorem declarations)
lake build Morphed

# 2. Run repo-wide axiom & forbidden-construct audit
python3 scripts/audit_axioms.py

# 3. Run deterministic Python/Lean regression & adversarial test suite
python3 -m unittest discover -s tests -p 'test_*.py'

# 4. Verify all 18 reproducibility artifact hashes, privacy rules, and rerun aggregate metrics
python3 benchmarks/verify_reproducibility.py

# 5. Run public deterministic theory-ablation checks (DAG sharing without Lean, or full with Lean)
python3 benchmarks/run_theory_ablations.py --dag-only
python3 benchmarks/run_theory_ablations.py

# 6. Run development-informed pilot benchmark (requires local Ollama + pinned local Mathlib)
MORPH_LEAN_WORKSPACE=/path/to/local/mathlib \
MORPH_MATHLIB_DIR=/path/to/local/mathlib \
python3 benchmarks/run_local.py --pilot --output /tmp/morph_pilot_results.json
```
