# Round 8 Results — Provenance Corrections

This file records explicit, auditable corrections to provenance metadata in
Round 8 result artifacts. **No raw experimental observation is altered.**

## 1. `env_index_report.json` — `compiler_commit` points at an orphaned commit

**Observation.** `benchmarks/results/round08/env_index_report.json` records
`"compiler_commit": "b80e34c0569d57682f19c8c5009786e9b281921c"`. That SHA is
**not an ancestor of any branch** on `main`: it is unreachable from the
current history (a dangling object retained in the repository object store).

**Explanation (verified from the object store, not reconstructed).**

- `b80e34c` was the first commit of the Round 8 M4 milestone: parent
  `e7d5fb3` (M3), subject "Round 8 M4: environment-backed Mathlib semantic
  linker — discharge OB-R6-03", author date 2026-12-09 03:20 +0900.
- The M4 commit was then **amended** into `b1321a8`, which has the identical
  parent `e7d5fb3` and identical subject and is the commit carried on `main`.
- `git diff b80e34c b1321a8` is confined to this one file
  (`benchmarks/results/round08/env_index_report.json`, 18 insertions / 18
  deletions): the report was regenerated between the two commits
  (`generated_at_utc` 18:13:51 → 18:21:39, measurement sample refresh).
  The index block itself — key `v2|lean-mathlib|leanprover/lean4:v4.35.0-rc2|06535612`,
  `built_at_utc` 2026-12-08T16:16:54+00:00, 783,048 constants scanned,
  504,733 theorems indexed, 37,769 unsafe names skipped, 10,764 modules,
  `tsv_sha256` `a880d9a0…35ed` — is **byte-identical** across both versions.

**Resolution.** The committed report keeps its original, truthful
`compiler_commit` value (it records the HEAD at generation time) and this
correction file documents the amendment. The measurements are unaffected by
the compiler SHA: they measure the Lean/Mathlib environment index, not the
Python compiler. The canonical M4 milestone commit on `main` is **`b1321a8`**.
No historical metadata was invented and no raw record was rewritten.

## 2. Round 7 manifest header (cross-reference)

The stale planning-era header fields of
`benchmarks/results/round07/manifest.json` (`status`, suite description, model
roles, raw-artifact paths, benchmark script, comparability text) were resolved
to as-built values in the Round 8 documentation-consolidation commit. The
resolution is recorded in the manifest's own `header_resolution_note` field;
`suite_v1_runs` and every raw experimental observation are unchanged.
