# Round 8 M4 — Environment-Backed Mathlib Semantic Linker

**Obligation:** OB-R6-03 (live-resolution import-candidate coverage) — **discharged**
for exact-name and concept retrieval over the full indexed environment, with the
never-fabricate guarantee preserved.

**Commit:** see `git log` (Round 8 M4). **Date:** 2026-12-09.

---

## 1. Problem (Round 6 state)

`lean-mathlib` live theorem resolution tried a small domain-mapped candidate
import set (`ordered_field`, `int`, `matrix`, `sum`). A genuine Mathlib theorem
reachable only through an import outside that set — e.g.
`abs_real_inner_le_norm : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖`, declared in
`Mathlib.Analysis.InnerProductSpace.Basic` — failed honestly with
`UNKNOWN_THEOREM`. Correct, but coverage was narrow: the source model had to
know both the theorem *and* which legacy import domain reached it.

Reproduced at Round 8 M4 with `MORPH_NO_ENV_INDEX=1` (index disabled):

```
MODE=legacy status=OPEN
  DIAG UNKNOWN_THEOREM: Theorem `abs_real_inner_le_norm` is not present in
  the verified Lean/lean-mathlib environment.
```

## 2. Architecture

A **persistent, version-keyed theorem index** over the live Lean/Mathlib
environment sits in front of the legacy per-query elaboration scan.

```
src/morph/passes/env_index.py   — build/load/search over the indexed environment
src/morph/passes/linker.py      — index fast path + exact-module verification
src/morph/passes/theorem_registry.py — retrieval sources & honest descriptions
```

### 2.1 Index construction (`env_index.py`)

- Built **once per environment key** by a Lean program that imports the whole
  Mathlib workspace and folds every `.thmInfo` declaration into a TSV row:
  `name <TAB> module <TAB> relation <TAB> typeclasses <TAB> arity`.
  Every row is extracted from the live `Lean.Environment` — the index contains
  **no invented names**.
- `relation` is the head constant of the conclusion after peeling `.app`
  spines (`Eq` → `=`, `LE.le` → `≤`, …; unknown → `?`). Typeclasses are the
  instance binders' class names. `arity` counts explicit binders.
- **Unsafe names are skipped and counted**, not indexed: Lean `unsafe`
  declarations are excluded so the index never offers a name whose axiomatic
  content MORPH has not audited. The skipped count is recorded honestly
  (`rows_skipped_unsafe_name`), never silently dropped.
- Storage: gzip-compressed TSV under `.morph_cache/env_index/<key-digest>/`
  (gitignored). Load rebuilds the row dict with `sys.intern`ed strings.

### 2.2 Versioned invalidation

```
key = v{schema}|{profile}|{lean_toolchain}|{mathlib_commit}
```

Any toolchain or Mathlib commit change produces a different key and a
different cache directory — stale indexes can never be served for a new
environment, and no rebuild happens until one is actually requested
(`key_for`/`dir_for` are pure). `INDEX_SCHEMA_VERSION` was bumped **1 → 2**
during M4 development after a row-content defect was found (see §4).

### 2.3 Linker fast path (`linker.py`)

- `verify_declaration_exists(name, imports)`: after import validation, an
  exact index lookup elaborates the name **under its indexed declaring
  module** (tri-state result: elaborated signature / authoritative
  not-found / check failed with no negative caching). Degraded candidates
  (elaboration unavailable but name+module+arity indexed) are cached with an
  explicit empty signature — the Lean kernel remains the backstop.
- `search_candidates(query)`: index branch retrieves name-token hits across
  the **whole environment** (no import-set restriction), enriches a bounded
  candidate set (≤ 48 names grouped by module, ≤ 6 modules) in **one batched
  Lean call**, scores with the established `_score_candidate`, and caches.
  Empty index hits are **not** cached as negative results, because the index
  intentionally excludes unsafe names — the legacy scan can still find them.
- `get_index()` returns `None` (never raises) for the core profile, missing
  Mathlib, `MORPH_NO_ENV_INDEX=1`, or build failure; every caller falls back
  to the legacy path. **The index only ever widens resolution; it never fakes it.**

### 2.4 Registry retrieval sources (`theorem_registry.py`)

Every resolved entry records how it was obtained:

| `retrieval_source` | Meaning |
|---|---|
| `static` | registered at construction (e.g. `Morph.sq_nonneg`, core profile) |
| `env_index` | exact name in the persistent index, verified under its indexed declaring module |
| `live_lean` | legacy per-import-set elaboration |
| `concept_linker` | concept-query fallback through the index |

`describe_theorem(name)` emits an honest reverse description:

- known name → `EXACT THEOREM RETRIEVAL — <lean_name>` header, explicit
  “Retrieved from the pinned Lean/Mathlib environment; MORPH did not
  construct, re-prove, or modify this statement.”, module + retrieval
  source, type parameters, typeclass constraints, variables, assumptions,
  conclusion, and the **kernel axioms actually relied on** (via
  `Lean.collectAxioms`, complete regardless of value depth).
- unknown name → `UNKNOWN THEOREM — …; MORPH will not fabricate one.`
  and nothing else.

Statement-level retrieval is **never** presented as proof construction: the
retrieved theorem’s own proof remains in Mathlib, audited by its own axiom
footprint, which the description reports.

## 3. Measured costs (`benchmarks/results/round08/env_index_report.json`)

Pinned environment: `leanprover/lean4:v4.35.0-rc2`, Mathlib `06535612`.

| Quantity | Value |
|---|---|
| Constants scanned | 783,048 |
| Theorems indexed | **504,733** |
| Unsafe names skipped (counted) | **37,769** |
| Indexed + skipped = live `.thmInfo` total | 542,502 (exact match, verified at build) |
| Modules | 10,764 |
| TSV / gzip size | 60,921,863 B / 15,066,823 B |
| One-time build (import 5,358 ms + fold 71,132 ms) | **82,990 ms** |
| Index load from disk (median of 3 fresh loads) | **1,241 ms** |
| Exact-name lookup (median) | **0.0001 ms** (dict hit) |
| Full-index token search | **~80–83 ms** per query |
| Cold verification elaboration | 2,499 ms (rescue case; first in-process Lean call 72.3 s, dominated by environment startup) |
| Cached verification | 0.0 ms |
| `describe_theorem` (extraction + IR decoding) | 3,797 ms |

The one-time build cost is amortized by the process-wide and disk caches;
per-query overhead is milliseconds.

## 4. v1 → v2 schema defect and fix (honest record)

The first (v1) fold matched only **bare `.const` heads** when extracting the
conclusion relation and typeclasses. Applied heads — `Eq.{1} Nat … n m` is an
`.app` spine `app(app(app(const Eq) …) …)` — yielded `relation = "?"` and
**empty typeclass lists for most Mathlib theorems**. Root cause was isolated
with a minimal Lean probe (`headStr_peeled=app(app(app(const:Eq)))`;
name-literal patterns matched while spine heads did not). Fix: a
head-constant walker (`_morphHeadConst`) peels `.app` spines in both the
relation and typeclass extraction. Because indexed row *content* changed, the
schema version was bumped to 2 and the v1 cache deleted — silent reuse of
stale content is exactly what version-keyed invalidation exists to prevent.

Spot checks on the v2 index:

- `Matrix.det_mul` → relation `=`, typeclasses `(DecidableEq, Fintype, CommRing)`,
  arity 2, module `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`.
- `abs_real_inner_le_norm` → relation `≤`, typeclasses
  `(SeminormedAddCommGroup, InnerProductSpace)`, arity 2, module
  `Mathlib.Analysis.InnerProductSpace.Basic`.
- `Nat.add_comm` → relation `=`, no typeclasses, arity 2.

## 5. End-to-end evidence (OB-R6-03 closure)

Forward compile-and-verify, `lean-mathlib` profile (warm lake):

```python
def morph_r8_cs(x: InnerSpace, y: InnerSpace) -> Prop:
    h = by_theorem("abs_real_inner_le_norm", x, y,
                   proves=(abs(inner(x, y)) <= norm(x) * norm(y)))
    return abs(inner(x, y)) <= norm(x) * norm(y)
```

- **Index enabled:** `PROVED`; all five trust stages `True`; axiom audit
  clean (`propext, Classical.choice, Quot.sound`); emitted file imports
  `Mathlib.Analysis.InnerProductSpace.Basic` (the indexed declaring module,
  chosen by the linker — not by hand) and closes the goal with
  `exact abs_real_inner_le_norm x y`. Wall time 3.4 s.
- **Index disabled (`MORPH_NO_ENV_INDEX=1`):** `OPEN` with honest
  `UNKNOWN_THEOREM` — the legacy import-candidate coverage gap, now closed
  for this theorem.

Regression coverage: `tests/test_round8_mathlib_linker.py` (14 tests) —
index meta honesty, exact lookup, fabricated-name rejection at every
entry point, legacy-import rescue, Round-2 ranking compatibility
(`Matrix.det_mul` top-ranked, arity propagated), registry retrieval
sources, `describe_theorem` honesty markers, core-profile immobility,
`MORPH_NO_ENV_INDEX` toggle, key-versioned invalidation, metrics
instrumentation, and the end-to-end Cauchy–Schwarz proof above.

## 6. Guarantees and limits (explicit)

**Guarantees**

1. No fabricated names: every indexed row and every verified candidate comes
   from the live environment; unknown names yield `None`/`UNKNOWN THEOREM`.
2. Kernel backstop: index hits are elaborated in Lean before use; the index
   never bypasses elaboration or the kernel.
3. Version-keyed invalidation: toolchain/commit/schema changes force fresh
   state; `key_for`/`dir_for` are pure and side-effect free.
4. Honest counting: skipped unsafe names and malformed rows are recorded,
   never hidden; `None` from the index means “no certificate/index here”,
   never “the goal is false”.
5. Fallback integrity: with the index disabled or failed, behavior is
   exactly the Round 6/7 legacy path.

**Limits (unresolved by design)**

- The index covers `.thmInfo` declarations only. Definitions and axioms are
  not indexed (legacy live scan still serves them).
- Unsafe-named theorems (37,769) are excluded from index-based retrieval;
  they remain reachable through the legacy scan when an import set covers them.
- Retrieval is statement-level: MORPH describes a retrieved theorem’s
  statement and axiom footprint; it does not reconstruct or re-prove its proof.
- Search enrichment is bounded (≤ 48 names, ≤ 6 modules per query) to keep
  batched elaboration cheap; exotic rankings beyond the bound fall to the
  legacy path.
- Degraded candidates (name indexed, signature elaboration unavailable) are
  cached with empty signatures and structural descriptions — explicitly
  labeled “signature elaboration unavailable — structural description only”.
- `Type(F)`-style renderings of abstract binder types follow the established
  `SpaceType` IR convention (“F is a type”); cosmetic, pre-existing, and
  shared with all round-trip descriptions.

## 7. Reproduction

```bash
python3 benchmarks/scripts/index_env_report.py            # warm measurements
python3 benchmarks/scripts/index_env_report.py --rebuild  # cold build + measurements
python3 -m unittest tests.test_round8_mathlib_linker -v   # 14 regression tests
```

The legacy-gap contrast in §5 is the same compile with
`MORPH_NO_ENV_INDEX=1` set; `tests/test_round8_mathlib_linker.py` covers both
sides of the toggle.

Index artifacts live under `.morph_cache/env_index/` (gitignored; rebuilt on
demand, ~83 s cold). Raw measurement record:
`benchmarks/results/round08/env_index_report.json`.
