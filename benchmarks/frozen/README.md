# Suite A — Frozen Longitudinal Reference Benchmark

`reference_suite_v1.json` is the frozen Suite A definition (v1.0.0, frozen
2026-12-08): 40 general problems extracted verbatim from
`benchmarks/controlled_experiment.py::THEOREMS_40`, six arms (A–F), fixed
prompts, controls, repair protocol, and verification/certification criteria.

Freeze discipline:

1. Problems, prompts, controls, and criteria are immutable in v1.
2. Regenerate with `python3 benchmarks/scripts/freeze_reference_suite.py`
   only when the source theorem definitions change intentionally; a change
   produces a new suite version (v2), never an in-place edit.
3. Every run records: model tag + digest, compiler commit SHA, raw responses,
   kernel/certification receipts, token counts, timings.
4. Arms with `status: pending_implementation` are never run or reported with
   placeholder numbers.
5. Historical Round 2–6 results are NOT Suite v1 results (different sets,
   models, controls); see `docs/BENCHMARK_HISTORY.md`.
