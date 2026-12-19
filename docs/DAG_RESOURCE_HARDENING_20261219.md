# Reverse Kernel Certificate DAG Resource Hardening (2026-12-19)

## 1. Independent Reproduction (Before Hardening)

Fixture (`binop22`, 22 nodes, `root = 21`):
- Node `0`: `{"k": "const", "n": "f", "ls": []}` (`_root_.f`, 8 bytes)
- Node `1`: `{"k": "const", "n": "a", "ls": []}` (`_root_.a`, 8 bytes)
- Nodes `2..21`: `{"k": "app", "fn": 0, "args": [i - 1, i - 1]}`

Root cause in pre-hardening `src/morph/reverse/kernel_certificate.py`:
1. `sizes[21] = 3,145,726 < minimum_expansion (5,000,000)`, so `effective_share_threshold` was set to `1_000_000_000`, disabling both global and local sharing.
2. `max_emitted_bytes` was enforced only **after** `render(root, ctx)` had already allocated the entire expanded string and all intermediate `rendered_args` / `join` strings.
3. Inside `render`, `visible_nodes(arg)` was recomputed from scratch on every recursive `app` call even when sharing was disabled.

Measured in isolated bounded subprocesses:

| Run | Condition | Rendered Bytes | Wall Time | `tracemalloc` Peak | Peak RSS (`ru_maxrss`) | Outcome |
|---|---|---:|---:|---:|---:|---|
| Before (uninstrumented) | `binop22`, `cap = 50,000,000` | `22,020,083` (21.000 MiB) | `25.222 s` | — | `142.52 MB` (`135.922 MiB`, +111.2 MB) | Rendered |
| Before (default cap) | `binop22`, `cap = 10,000,000` | `None` (allocated before reject) | `264.750 s` (with tracemalloc) | `66,077,359` B (`63.016 MiB`) | `148.57 MB` (`141.688 MiB`, +115.9 MB) | `ValueError` after full allocation |
| **After (default cap)** | `binop22`, `cap = 10,000,000` | `None` (pre-render reject) | **`0.003259 s`** | **`12,169` B (`0.012 MiB`)** | **`37.58 MB` (+32 KB)** | `ValueError` before allocation |
| **After (default cap)** | `selfapp22`, `cap = 10,000,000` | `None` (pre-render reject) | **`0.002773 s`** | **`10,944` B (`0.010 MiB`)** | **`31.54 MB` (+49 KB)** | `ValueError` before allocation |

## 2. Hardening Scope (`src/morph/reverse/kernel_certificate.py`)

- **Phase 1 — Single-pass $O(V + E)$ iterative DAG validation**:
  - Strict integer checks (`type(x) is int`, rejecting `bool`) on `root`, all child refs, `bvar.i`, `proj.i`, and `nat.v` (`>= 0`).
  - Postorder acyclicity (`0 <= ref < index`), required per-kind fields, `max_nodes` (default `200_000`), `max_edges` (default `1_000_000`), and `max_depth` (default `4_096`).
- **Phase 2 — $O(V + E)$ pre-render saturating UTF-8 byte lower-bound estimator**:
  - Computes `min_node_bytes` bottom-up over reachable nodes with saturating addition capped at `max_emitted_bytes + 1` (no exponential preflight states, no unbounded integer growth).
  - Accounts for UTF-8 byte widths (`∀`, `⦃`, `⦄`, Unicode `str` literals, Unicode `ctx` entries), universe levels, `globally_shared` bindings/references, and conservative `local_shared` bounds when sharing is active.
  - Rejects before any oversized allocation whenever `total_min_bytes > max_emitted_bytes`, while preserving zero false rejections on valid in-budget DAGs.
- **Phase 3 — Iterative bounded renderer & memoized `visible_nodes`**:
  - Replaces recursive `render` (and non-DAG `_render_kernel_expr`) with explicit stack machines (no Python `RecursionError`).
  - Memoizes `visible_nodes(start)` and skips it whenever local sharing cannot fire (`effective_share_threshold == 1_000_000_000`, `len(args) < 2`, or `sizes[index] < effective_share_threshold`).
  - Enforces live `active_bytes <= max_emitted_bytes` before every compound string join and `work_steps <= max_work` (default `2_000_000`), catching adversarial open-binder-barrier DAGs even when sharing is enabled.
  - Replaces $O(k^2)$ `sorted(globally_shared).index(index)` with $O(k)$ `enumerate`.
- **Bounded universe levels, literals, and total replay bundle**:
  - Iterative `_render_universe_level_bounded` with depth (`256`), node (`4_096`), and UTF-8 byte (`65_536`) caps, preventing `RecursionError` and aliased-dict exponential blowups.
  - Bit-length pre-check on `nat` literals before `str(value)`; codepoint-length pre-check on `str` literals before `json.dumps`.
  - Incremental `max_bundle_bytes` (default `20_000_000`) enforcement in `reconstruct_and_kernel_check` before concatenating replay/emitted Lean chunks.
- **Preserved semantics**: Exact byte-for-byte rendering and `fresh[0]` numbering order preserved for all accepted in-budget DAGs.

## 3. Formal Model Proof vs. Python Correspondence

- **Lean module**: `src/lean/MorphDAGBounds.lean` (registered in `lakefile.lean` and `scripts/audit_axioms.py`).
- **Proved in Lean (20 top-level theorems, zero `sorry`/`admit`/custom axioms)**:
  - `satTable_eq_min_exactTable`: for every well-formed postorder DAG and every `cap : Nat`, every entry in `satTable cap nodes` equals `min (cap + 1) ((exactTable nodes).getD i 0)`.
  - `satBound_le_cap_iff` & `satBound_bounded`: `satBound ≤ cap ↔ exactSize ≤ cap`, with all intermediate entries `≤ cap + 1`.
  - `guardedRender_preserves_accepted` & `guardedRender_rejects_oversized`: any sound lower bound preserves exact accepted output when `actualBytes ≤ cap` and rejects without invoking the renderer when `lowerBound > cap`.
  - Non-vacuity on `diamond22`: `diamond22_exact_bytes` proves `(exactTable diamond22).getD 21 0 = 22020083`, matching the Python reproduction to the exact byte, and `diamond22_guarded_rejects_at_10mb` proves rejection at `cap = 10_000_000`.
- **Trust boundary**: `MorphDAGBounds.lean` proves the mathematical properties of the saturating-bound algorithm and guard contract in Lean; correspondence between the Lean model and the Python implementation in `src/morph/reverse/kernel_certificate.py` is established empirically by unit and differential tests (`tests/test_kernel_certificate_dag_bounds.py`), not by a verified Python-to-Lean extractor.

## 4. Verification Receipts

- **Lean build**: `lake build Morphed` — exit code `0` (`68` jobs).
- **Axiom audit**: `python3 scripts/audit_axioms.py --markdown docs/AXIOM_AUDIT_20261219_dag_bounds.md` — **PASSED**, `487/487` declarations across `33` modules, transitive axioms $\subseteq \{\text{propext}, \text{Quot.sound}, \text{Classical.choice}\}$, zero `sorryAx`, zero forbidden constructs.
- **Targeted tests**: `PYTHONPATH=src python3 -m unittest tests/test_kernel_certificate_dag_bounds.py tests/test_reverse_kernel_certificate.py` — `30/30` passed (`1.380 s`).
- **Full deterministic regression suite**: `PYTHONPATH=src MORPH_LEAN_WORKSPACE=/private/tmp/morph-mathlib-isolated python3 -m unittest discover -s tests -p "test_*.py"` — **`434/434` passed**, `0` failed, `0` errors, `0` skipped (`2170.426 s`).

## 5. Remaining Gaps

1. **Python-to-Lean correspondence**: The Lean proof verifies the abstract postorder saturating-bound model, not the Python AST/bytecode of `kernel_certificate.py`.
2. **External JSON parsing**: Extremely large raw JSON payloads arriving from Lean subprocesses are still bounded by Lean-side `max_dag_nodes`/`value_depth` and subprocess timeouts before Python JSON deserialization; `kernel_certificate.py` hardens the post-deserialization DAG/Expr rendering and bundle assembly boundary.
3. **Conservative lower bound under active local sharing**: When `effective_share_threshold < 1_000_000_000` and an `app` has `>= 2` arguments, Phase 2 conservatively assumes repeated arguments might be locally shared (preventing false rejections), relying on Phase 3's live `active_bytes` and `work_steps` caps to abort adversarial binder-barrier DAGs before oversized allocation.
