# MORPH Round 5 — Frozen Round 4 Baseline & Independent Audit

**Frozen Timestamp**: 2026-12-07 UTC
**Checksum Manifest**: `research/state/ROUND4_BASELINE.json` (163 repository files, SHA-256 checksums recorded)
**Prior Baseline Preserved**: `research/state/ROUND3_BASELINE.json` (120 files)

## 1. Verified Toolchain & Environment Provenance

| Component | Exact Measured Value |
|-----------|----------------------|
| Core Lean 4 (`lean-core`) | `Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` |
| Mathlib Profile (`lean-mathlib`) | `leanprover/lean4:v4.35.0-rc2` reusing `/Users/ada/opt/finer/lean` (prebuilt Mathlib commit `06535612`) |
| Python Runtime | `Python 3.14.2` |
| Git Working Tree | Uncommitted repository root (`??` tracked via SHA-256 baseline manifests) |
| Hardware Telemetry (`astop`) | Apple Silicon host, ~41 GiB free RAM, standalone daemon healthy at `127.0.0.1:9723` |

## 2. Independent Verification of Round 1–4 Baseline Claims

| Claimed Round 4 Metric | Independently Verified Result |
|------------------------|-------------------------------|
| 11 Lean metatheory modules (`lake build Morphed`) | **CONFIRMED** (`24/24` Lake build jobs, 0 errors, 0 warnings) |
| 27 newly verified Round 4 declarations | **CONFIRMED** (`#print axioms` audit: zero `sorry`, zero `admit`, zero `sorryAx`, zero custom axioms) |
| 55 regression + Round 4 tests | **CONFIRMED** (`55/55 OK` in `85.5 s` via `unittest discover`) |
| 19 Round 4 reports (`docs/ROUND4_*.md`) | **CONFIRMED** (19/19 present and non-empty) |
| Round 4 controlled 7-arm experiment | **CONFIRMED** (`benchmarks/round4_experiment_results.json`, 280 trials across `qwen3.5:9b` & `llama3.1:8b`) |
| Round 4 deterministic causal ablations | **CONFIRMED** (`benchmarks/round4_ablation_results.json`) |

All Round 1–4 functionality is preserved intact as the foundation for Round 5's reverse compilation and bidirectional semantics architecture.
