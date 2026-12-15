# Changelog

All notable research and engineering milestones of MORPH are documented in this
file. Versioning tracks research milestones and does not imply production
readiness or complete mathematical coverage.

## [v0.8.0] — 2026-12-15 (Delta from `v0.7.0` / `2b07517`)

### Formal Theory & Lean 4 Verification (`19 → 23` Modules, `318` Verified Top-Level `theorem` Declarations)
- **Intrinsically typed dependent `Nat`/`Fin`/`Pi` core**: added
  `src/lean/MorphDependentCore.lean` (`64` theorems) and
  `src/lean/MorphDependent.lean` (`81` theorems) proving context-indexed
  renaming, simultaneous substitution, codomain transport, application
  coherence, and rescoring obstruction boundaries.
- **Canonical serialized wire preservation**: added
  `src/lean/MorphSerializedDependent.lean` (`9` theorems) and
  `src/lean/MorphSerializedWire.lean` (`14` theorems, including
  `certificate_source_semantics`), covering closed `Nat` literals (including
  Lean-elaborated nonzero `OfNat.ofNat.{0} Nat k (instOfNatNat k)`),
  `Nat.succ`, `Nat.add`, Lean-elaborated `HAdd.hAdd.{0,0,0}`, `Nat`-domain
  lambdas/applications, and `Fin.mk` zero witnesses with matching `Nat.succ_pos`
  evidence.
- **Repo-wide axiom audit**: `318 / 318` top-level `theorem` declarations (`0`
  `lemma` declarations) across `23` modules pass `scripts/audit_axioms.py`
  under Lean `v4.36.0` with transitive axioms
  `⊆ {propext, Classical.choice, Quot.sound}` and zero `sorry`/`admit`/custom
  axioms.

### Production Compiler, Reverse Pipeline & Trust Boundaries
- **Serialized wire production integration**: wired
  `src/morph/reverse/dependent_nat_bridge.py` (`certify_serialized_wire_in_lean`,
  `certify_raw_wire_json_in_lean`) directly into
  `MorphReverseCompiler.decompile_extracted` with an isolated
  `enable_serialized_wire_cert` toggle and fail-closed
  `serialized_wire_certificate` receipts.
- **Bounded DAG extraction & scope-safe sharing**: added
  `src/morph/reverse/kernel_certificate.py` (`reconstruct_and_kernel_check`,
  `_render_kernel_expr_dag`) and bounded `value_depth ∈ [1, 1024]`,
  `max_dag_nodes ∈ [1, 200_000]`, `node_limit`/`depth_limit` sentinels, and
  `max_emitted_bytes` fail-closed guards in `lean_environment.py` and
  `kernel_certificate.py`.
- **Algebraic/typeclass reverse decoding & hazard gating**: added typed reverse
  decoding for `LinearMap`, `TensorProduct`, `Nat.card`, and `Fintype.card`
  (`ast_nodes.py`, `types.py`, `expression_decoder.py`, `lean_emitter.py`) with
  fail-closed certification hazards retained until discharged by exact isolated
  kernel replay (replay explicitly separated from independent synthesis).
- **Generic frontend & spec improvements**: added unambiguous declared-scalar
  numeric product expansion (`_expand_numeric_products`) in `tex_frontend.py`,
  structured parser repair hints in `python_frontend.py`, and explicit grammar
  documentation (`Assume`, `Therefore`, Python syntax constraints) in
  `docs/MORPH_SOURCE_SPEC.md`.

### Benchmarks & Documentation Consolidation
- **Local-only frozen benchmark harness**: added `benchmarks/run_local.py`,
  `benchmarks/models.json`, and `tests/test_local_benchmark.py` enforcing
  loopback-only Ollama inference, full SHA-256 model digest checks, and frozen
  suite locks.
- **Consolidated public documentation**: synthesized
  [THEORETICAL_FOUNDATIONS.md](docs/THEORETICAL_FOUNDATIONS.md),
  [ARCHITECTURE.md](docs/ARCHITECTURE.md),
  [FORMAL_VERIFICATION.md](docs/FORMAL_VERIFICATION.md), and
  [BENCHMARKS.md](docs/BENCHMARKS.md), replacing sprawling per-round working
  notes while preserving historical results, causal ablations, and explicit
  limitations.

## [v0.7.0] — 2026-12-09 (Tag `7d8eb7c`; `origin/main` at `2b07517`)

- Added arithmetic certificate reconstruction (`MorphArithmetic.lean`),
  structured case-split and `Nat.rec` induction discourse decompilation,
  exact `2×2` matrix certificates (`MorphMatrixCert.lean`), environment-backed
  Mathlib semantic linking, TeX proof frontend (`tex_frontend.py`), and
  deterministic CI verification (`19` Lean modules).
- Commit `2b07517` added BSD-3-Clause community metadata (`SECURITY.md`,
  `CONTRIBUTING.md`, `CITATION.cff`).

## [v0.6.0] — 2026-12-07

- Added justification-preserving round-trip semantics (`MorphJustification.lean`),
  trust-boundary closure, and local-model self-hosting pilot.

## [v0.5.0] — 2026-12-06

- Added bidirectional reverse compilation (`MorphReverseSemantics.lean`,
  `MorphProofDecompilation.lean`, `MorphSemanticGeneration.lean`,
  `MorphExpositionCompression.lean`, `MorphBidirectional.lean`) and exposition
  generation (controlled discourse, LaTeX, Markdown).
