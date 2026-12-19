# Controlled A/B Performance & Equivalence Benchmark: Reverse Kernel Certificate DAG Hardening (2026-12-19)

## 1. Protocol & Environment

- **Arms**:
  - **Baseline (`A`)**: frozen `src/morph/reverse/kernel_certificate.py` from commit `90855e16dd7094e8474bd6e901d8a70e5af5c306` (`sha256: 5d6a7666de6ea17754f57a88873fada6e4c910372e74cb1039ffcec139609103`), extracted read-only via `git show` into an isolated temporary `src` overlay (no `git checkout`, no repo mutation).
  - **Candidate (`B`)**: current hardened `src/morph/reverse/kernel_certificate.py` (`sha256: 5ce8f0a44bb444341e007e19320fc29af1527bb3c2cea7d2ecffa8b2404c968f`) in an identical temporary `src` overlay.
- **Machine & Toolchain**:
  - Host: `macOS-27.2.1-arm64`, `Apple M3 Ultra` (`32` CPUs), Python `3.15.2`
  - Repo Lean toolchain: `leanprover/lean4:v4.36.0`
  - Isolated Mathlib workspace: `/private/tmp/morph-mathlib-isolated` (`leanprover/lean4:v4.35.0`)
- **Execution Controls**:
  - Every trial runs in a fresh Python subprocess (`PYTHONDONTWRITEBYTECODE=1`) with cold module/dependency caches and uncontaminated `ru_maxrss`.
  - Alternating A/B order (`A, B, B, A, ...`).
  - Timing trials run **without** `tracemalloc` (with `2` in-process warmups for normal/synthetic cases, `0` warmups for adversarial cases; `1` discarded warmup pair for end-to-end certification).
  - Memory trials (`tracemalloc` peak + `ru_maxrss` delta) run in **separate** identically alternating subprocesses.
- **Reproducible Artifacts**:
  - Runner: [run_dag_hardening_ab.py](../benchmarks/dag_hardening_ab/run_dag_hardening_ab.py)
  - Frozen real Mathlib proof DAGs: [real_proof_dags_20261219.json](../benchmarks/dag_hardening_ab/real_proof_dags_20261219.json)
  - Full raw samples & summaries: [results_20261219.json](../benchmarks/dag_hardening_ab/results_20261219.json)

---

## 2. Renderer-Only Results (`22` Cases Across `3` Strata)

### 2.1 Equivalence & Acceptance Parity
- **`both_ok_byte_identical`: `15 / 15`** (all `6` real Mathlib proof DAGs, all `8` synthetic strata, and `adv_binop_diamond_18_in_budget`): exact UTF-8 output SHA-256, exact byte length, and exact final `fresh[0]` counter match on every case.
- **`both_ok_diff`: `0`** (zero silent rendering divergences).
- **`old_only_accepted`: `0`** (zero valid inputs accepted by baseline were rejected by candidate).
- **`new_only_accepted`: `1`** (`adv_deep_proj_1500`: baseline failed with `RecursionError: maximum recursion depth exceeded`, while candidate succeeded iteratively in `14.17 ms`, `9,002` B).
- **`both_rejected_or_timeout`: `6`** (adversarial oversized/budget-exceeding cases; baseline timed out `3/3` times on `adv_open_lam_barrier_25` and allocated `~24–66 MB` / `23.9–25.8 s` on the 22-node diamonds before raising `ValueError`, whereas candidate rejected in `0.09–20.4 ms` and `4–219 KB` `tracemalloc` peak).

### 2.2 Real Saved Mathlib Proof DAGs (`n = 7` timing / `3` memory trials per arm)

| Case ID | Nodes | Fixture SHA-256 (12) | Output B / `fresh` | A Median / P95 (s) | B Median / P95 (s) | Speedup (`A/B`) | A Peak `tracemalloc` | B Peak `tracemalloc` | Parity |
|---|---:|---|---:|---:|---:|---:|---:|---:|---|
| `real_generic_rfl` | 5 | `f2d34df54f86` | `78` / `1` | `0.000150` / `0.000165` | `0.000198` / `0.000247` | `0.76×` (`+48 µs`) | `5,983` B | `6,144` B | byte-identical |
| `real_tensor_add` | 35 | `8edf1b93deb9` | `1,354` / `11` | `0.000601` / `0.000787` | `0.000654` / `0.000693` | `0.92×` (`+53 µs`) | `22,136` B | `21,789` B | byte-identical |
| `real_nat_card_fintype` | 9 | `619148a16024` | `231` / `2` | `0.000188` / `0.000190` | `0.000227` / `0.000233` | `0.83×` (`+39 µs`) | `8,164` B | `7,988` B | byte-identical |
| **`real_ring_poly`** | 499 | `29df09cf7c38` | `1,344,267` / `92` | `1.061551` / `5.984581` | **`0.363913` / `0.367246`** | **`2.92×`** | `8,200,299` B | `10,922,977` B | byte-identical |
| **`real_linarith_chain`** | 484 | `15635295e303` | `562,511` / `40` | `0.470184` / `0.510045` | **`0.163424` / `0.170788`** | **`2.88×`** | `3,530,369` B | `4,664,595` B | byte-identical |
| **`real_omega_add`** | 27 | `02db1f79abd6` | `2,036` / `4` | `0.001455` / `0.001817` | **`0.000849` / `0.000970`** | **`1.71×`** | `22,587` B | `21,635` B | byte-identical |

### 2.3 Synthetic Size / Sharing / Binder-Depth Strata

| Case ID | Nodes | Fixture SHA-256 (12) | Output B / `fresh` | A Median / P95 (s) | B Median / P95 (s) | Speedup (`A/B`) | A Peak `tracemalloc` | B Peak `tracemalloc` | Parity |
|---|---:|---|---:|---:|---:|---:|---:|---:|---|
| `syn_small_mixed` | 12 | `40f6d2c5c6f9` | `203` / `4` | `0.000244` / `0.000421` | `0.000300` / `0.000449` | `0.81×` (`+56 µs`) | `8,693` B | `8,403` B | byte-identical |
| **`syn_chain_app_500`** | 500 | `d803a363a1a5` | `10,466` / `0` | `0.275475` / `0.289436` | **`0.011368` / `0.011672`** | **`24.23×`** | `5,693,600` B | **`352,284` B** | byte-identical |
| `syn_closed_diamond_16` | 16 | `a8693d9a236f` | `344,051` / `0` | `0.399106` / `0.551679` | **`0.206925` / `0.209274`** | **`1.93×`** | `1,042,719` B | `1,043,880` B | byte-identical |
| **`syn_closed_diamond_60_shared`** | 60 | `2e5ebbce8d10` | `24,643` / `510` | `0.043990` / `0.044527` | **`0.010591` / `0.012327`** | **`4.15×`** | `102,543` B | `206,313` B | byte-identical |
| `syn_open_diamond_25_local_shared` | 29 | `3e764cf4db7a` | `1,718` / `25` | `0.003077` / `0.004097` | **`0.002067` / `0.002139`** | **`1.49×`** | `66,963` B | `52,129` B | byte-identical |
| `syn_binder_depth_100` | 102 | `7990ec7f7827` | `3,400` / `100` | `0.001669` / `0.002150` | `0.001849` / `0.001975` | `0.90×` (`+180 µs`) | `100,141` B | `57,918` B | byte-identical |
| `syn_binder_depth_500` | 502 | `69dba1c23e89` | `17,901` / `500` | `0.011604` / `0.012393` | `0.011143` / `0.011801` | `1.04×` | `1,320,100` B | **`283,004` B** | byte-identical |
| `syn_wide_app_500` | 3 | `16acf75a0985` | `4,511` / `0` | `0.003357` / `0.004780` | **`0.001742` / `0.002177`** | **`1.93×`** | `45,371` B | `64,168` B | byte-identical |

### 2.4 Bounded Adversarial Strata

| Case ID | Timeout | A Median / P95 (s) | B Median / P95 (s) | Speedup (`A/B`) | A Peak `tracemalloc` | B Peak `tracemalloc` | Outcome / Reason |
|---|---:|---:|---:|---:|---:|---:|---|
| `adv_binop_diamond_18_in_budget` | 35 s | `1.596935` / `1.770547` | **`0.820604` / `0.834632`** | **`1.95×`** | `4,140,191` B | `4,141,800` B | `both_ok_byte_identical` (`1,376,243` B) |
| **`adv_binop_diamond_22_10mb`** | 35 s | `25.832122` / `26.076333` | **`0.000685` / `0.000852`** | **`37,711×`** | timeout (`>35 s`)* | **`11,064` B** | Both `ValueError` (`10 MB` cap); A allocates full 21 MiB first |
| **`adv_open_selfapp_22_10mb`** | 35 s | `23.862779` / `24.178206` | **`0.000319` / `0.000327`** | **`74,805×`** | timeout (`>35 s`)* | **`9,583` B** | Both `ValueError` (`10 MB` cap); A allocates full ~24 MiB first |
| **`adv_open_lam_barrier_25`** | 15 s | **timeout (`3/3`)** | **`0.020403` / `0.023298`** | **∞ (A timeout)** | timeout (`3/3`) | **`219,095` B** | A timed out at `15 s`; B rejected (`50 KB` cap) |
| **`adv_deep_proj_1500`** | 15 s | `0.011671` (`RecursionError`) | **`0.014173` (`ok`)** | `new_only_accepted` | `1,082,760` B | `642,709` B | A failed `RecursionError`; B succeeded (`9,002` B) |
| `adv_huge_nat_50k_digits` | 15 s | `0.000147` / `0.000155` | `0.000144` / `0.000257` | `1.02×` | `4,465` B | `4,187` B | A hit Python 4300-digit `str()` guard; B bit-length cap (`1 KB`) |
| **`adv_huge_str_500kb`** | 15 s | `0.005418` / `0.006036` | **`0.000089` / `0.000095`** | **`60.88×`** | `1,001,838` B | **`4,179` B** | Both `ValueError` (`1 KB` cap); B rejects pre-`json.dumps` |
| **`adv_alias_level_diamond_20`** | 15 s | `1.546221` / `1.606527` | **`0.007708` / `0.007907`** | **`200.60×`** | `31,459,671` B | **`26,864` B** | A allocated 31.5 MB / 55 MB RSS; B level node cap (`4,096`) |

\* Under `tracemalloc` instrumentation, baseline `A` exceeded the `35 s` per-trial timeout on `adv_binop_diamond_22_10mb` and `adv_open_selfapp_22_10mb` (in the separate unbounded reproduction run, `binop22` under `tracemalloc` took `264.75 s` and peaked at `66,077,359` B / `148.57 MB` RSS).

---

## 3. End-to-End Kernel Certification Results (`3` Real Mathlib Theorems)

Each theorem ran `1` discarded warmup pair + `3` alternating uninstrumented timing trials (`A, B, B, A, A, B`) + `2` alternating memory trials in isolated subprocesses with cleared `_TRANSITIVE_DEPENDENCY_CACHE`.

| Theorem | A / B Succeeded | Emitted Lean Identical (`SHA-256`, Bytes) | Receipt Parity | A Median / P95 (s) | B Median / P95 (s) | A Peak `tracemalloc` | B Peak `tracemalloc` |
|---|---|---|---|---:|---:|---:|---:|
| `e2e_generic_rfl` | `True` / `True` | **`True`** (`536a0c5a096e`, `1,342` B) | **`True`** | `31.334` / `31.964` | `30.851` / `31.673` | `632,655` B | `633,507` B |
| `e2e_tensor_add` | `True` / `True` | **`True`** (`99a138ac2b03`, `8,428` B) | **`True`** | `33.065` / `33.559` | `31.985` / `32.099` | `1,390,701` B | `1,397,147` B |
| `e2e_ring_poly` | `True` / `True` | **`True`** (`dbae26af006b`, `1,348,181` B) | **`True`** | `55.213` / `56.468` | `54.972` / `56.971` | `76,180,097` B | `78,917,457` B |

End-to-end wall time is dominated by Lean kernel compilation (`~31–55 s`); the hardened renderer adds zero measurable end-to-end latency regression and preserves byte-identical generated Lean files and identical kernel receipts.

---

## 4. Regression Investigation & Trade-Offs (No Safety Weakening)

1. **Tiny-DAG timing micro-overhead (`+39 µs` to `+180 µs`)**:
   - Observed on `real_generic_rfl` (`+48 µs`), `real_tensor_add` (`+53 µs`), `real_nat_card_fintype` (`+39 µs`), `syn_small_mixed` (`+56 µs`), and `syn_binder_depth_100` (`+180 µs`).
   - Caused by Phase 1/2 linear pre-render validation (`reach_stack` + `min_node_bytes` + `leaf_cache`). Sub-millisecond and negligible relative to both larger proof DAGs (`1.7×–24.2×` faster) and end-to-end Lean replay (`~31–55 s`).
2. **Peak `tracemalloc` overhead on large valid real proofs (`+32%` to `+33%`)**:
   - On `real_ring_poly` (`1.34 MB` output): `8.20 MB -> 10.92 MB` (`+2.72 MB` `tracemalloc`, `+3.39 MB` RSS delta).
   - On `real_linarith_chain` (`562 KB` output): `3.53 MB -> 4.66 MB` (`+1.13 MB` `tracemalloc`, `+0.13 MB` RSS delta).
   - On `syn_closed_diamond_60_shared`: `102 KB -> 206 KB` (`+104 KB`, while wall time dropped `4.15×`).
   - Caused by the explicit iterative stack frames (`work_stack` + `(str, int)` `results` tuples) and pre-rendered `leaf_cache`. In exchange, wall time dropped **`2.88×–2.92×`** (and P95 on `real_ring_poly` dropped **`16.3×`**, `5.985 s -> 0.367 s`), deep chains (`syn_binder_depth_500`, `adv_deep_proj_1500`) dropped `1.7×–4.7×` in memory without `RecursionError`, and adversarial inputs dropped `240×–6,000×` in peak memory.
3. **Qualification of Claims, Boundaries & Remaining Gaps**:
   - **Lower-bound preflight (Phase 2) vs. runtime guard (Phase 3)**: Unshareable exponential DAGs (`adv_binop_diamond_22_10mb`, `adv_open_selfapp_22_10mb`) and oversized literals/levels (`adv_huge_nat_50k_digits`, `adv_huge_str_500kb`, `adv_alias_level_diamond_20`) are rejected in $O(V + E)$ Phase 2 preflight before rendering begins. When sharing is active and an `app` has $\ge 2$ arguments (`adv_open_lam_barrier_25`), Phase 2 remains conservative to prevent false rejections, and Phase 3's live `active_bytes` / `work_steps` runtime guard aborts the expansion (`20.4 ms`, `219 KB` peak vs. baseline `3/3` timeouts at `15 s`).
   - **Lean model vs. Python correspondence**: [MorphDAGBounds.lean](../src/lean/MorphDAGBounds.lean) (`20` audited theorems; `487/487` repo-wide in [AXIOM_AUDIT_20261219_dag_bounds.md](AXIOM_AUDIT_20261219_dag_bounds.md)) proves the saturating-bound equivalence and guard contract for the abstract postorder DAG model in Lean; correspondence with `src/morph/reverse/kernel_certificate.py` is established empirically by tests, not by a verified Python-to-Lean extractor.
   - **Sample-limited parity**: Byte-for-byte output, `fresh[0]`, and receipt parity are verified across the `15` mutually accepted renderer fixtures and `3` end-to-end Mathlib theorems in [results_20261219.json](../benchmarks/dag_hardening_ab/results_20261219.json), not universally over all possible Python inputs.
   - **External JSON deserialization gap**: Hardening applies after Python JSON deserialization inside `kernel_certificate.py`; raw JSON payload size from Lean subprocesses remains bounded by Lean-side `max_dag_nodes` / `value_depth` caps and subprocess timeouts.
   - **Timing instrumentation & timeouts**: Wall-time medians/P95s are measured without `tracemalloc`; peak memory (`tracemalloc` + `ru_maxrss`) is measured in separate identically alternating subprocesses. Baseline `A` hit `3/3` timing timeouts and `3/3` memory timeouts on `adv_open_lam_barrier_25` (`15 s` cap), plus `3/3` memory timeouts under `tracemalloc` on `adv_binop_diamond_22_10mb` and `adv_open_selfapp_22_10mb` (`35 s` cap); candidate `B` had `0` timeouts across all `22` renderer cases and `3` end-to-end theorems.
   - **Hardware/environment scope**: All measurements reflect `Apple M3 Ultra` (`macOS 27.2.1`, Python `3.15.2`, isolated Mathlib Lean `v4.35.0`).
