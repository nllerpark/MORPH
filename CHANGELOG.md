# Changelog

All notable research and engineering milestones of MORPH are documented in this
file. Versioning tracks research milestones and does not imply production
readiness or complete mathematical coverage.

## [Unreleased]

### Formal verification (`23 → 32` Lean modules, `318 → 467` audited top-level theorems)

- Proved base-sequent derivability conservativity (`MorphScopedLogic.lean`, `11` theorems),
  dependent Sigma/subtype section equivalences (`MorphDependentExtension.lean`, `13` theorems),
  closed `Nat` arithmetic wire completeness and roundtrips (`MorphNatWireRoundtrip.lean`, `13` theorems;
  `MorphSerializedWire.lean` extended to `17` theorems), and observational projection separation
  (`MorphIndependentAudit.lean`, `7` theorems).
- Added **`MorphExecutableRefinement.lean`** (`43` theorems) proving token-safe TeX `|e|` /
  `\lvert...\rvert` parsing & fail-closed ambiguity rejection, hygienic anonymous `Since`
  desugaring (`freshSinceName_not_mem`, `desugarSteps_preserves_proof_semantics`), executable
  Core IR soundness (`checkCoreTheorem_sound`), and non-tautological certificate boundary
  separations (`certificate_boundary_sound`, `drifted_statement_cert_not_sound`).
- Added **`MorphForwardWire.lean`** (`12` theorems) and **`MorphRawSourceParser.lean`** (`15`
  theorems: `certifyRawSource_sound`, `certifyRawSource_binds_parsed_source`,
  `certifyRawSource_preserves_parsed_statement`) for direct raw-source parsing, checking, and
  standalone Lean 4 emission inside Lean (`Int`/`Prop` fragment).
- Added **`MorphSymbolicRoundtrip.lean`** (`21` theorems) proving the universal symbolic
  roundtrip theorem `∀ w, CanonicalWireWF w → parseCanonicalSource (encodeCanonicalSource w) = some w`
  over a non-tautological structural well-formedness predicate (formally verified canonical
  codec, explicitly **not** wired into production `MorphCompiler`).
- Added **`MorphNatArithmetic.lean`** (`13` theorems) extending the certified raw-source
  fragment to `\mathbb{N}` arithmetic with exact Lean `Nat.sub` truncated subtraction
  (`natSub_truncates_when_le`, `natSub_add_cancel_of_ge`, `natSub_differs_from_intSub`,
  `certifyRawNatSource_sound`, and fail-closed rejection of unguarded `(a - b) + b = a`).
- Latest timestamped axiom audit: [docs/AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md](docs/AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md)
  (`467/467` declarations across `32` modules; transitive axioms `⊆ {propext, Quot.sound, Classical.choice}`;
  `0` `sorryAx`, `0` forbidden constructs; prior audits preserved untouched).

### Compiler, production checked boundary, and verification

- Wired [src/morph/passes/lean_translation_bridge.py](src/morph/passes/lean_translation_bridge.py)
  into `MorphCompiler.compile_and_verify`: for inputs in the certified `Int`/`Prop` and `Nat`
  (`\mathbb{N}`) raw-source fragments, Python passes unmodified raw `proof_source` directly to
  Lean (`MorphRawSourceParser` / `MorphNatArithmetic`), replaces Python emission with Lean's
  verified `emitted_lean4` (`translation_boundary = "verified_lean_executable"`), and independently
  kernel-verifies it. Out-of-fragment inputs fail closed and preserve existing functionality
  under `translation_boundary = "unverified_python_compiler_kernel_checked"`.
- Added TeX token-safe `|e|` absolute value, hygienic anonymous `Since` proof steps, relation/logical
  alias normalization, source-level diagnostic repair feedback (`src/morph/protocol.py`), and
  fail-closed benchmark validity contract gates (`src/morph/benchmark_contract.py`).
- Preserve terminal nested Python assumptions (`with assume(...) as h:` / `return h`) and
  opt-in structured Lean statement replay (`Filter.Tendsto` dual-filter retention).
- Full deterministic regression suite: **`422/422` passed** (`0` failed, `0` errors, `0` skipped)
  with `PYTHONPATH=src MORPH_LEAN_WORKSPACE=/private/tmp/morph-mathlib-isolated`.

### Benchmark evidence

- **Completed Round 7 (`T01`–`T40`) offline same-saved-response replay (`0` new LLM calls)**:
  independently audited (`verify_completed_replay.py --phase full` → `ok: true`, `634/634`
  MORPH observations, `0` regressions; `D_morph_tex` gains vs. `v0.8.0`: `qwen3.5:4b` `+6` first /
  `+7` stored-union, `llama3.1:8b` `+1`/`+1`, `qwen3.5:9b` `+4`/`+4`; `C_morph_python` and
  experimental `E_morph_discourse` `0` gains / `0` losses). Reconciled transient host-load timeout
  on `qwen3.5:4b | D_morph_tex | T32 | T0` via quarantine and recovered-load retry (`28.88s` within
  unchanged `45s` budget). See [docs/BENCHMARK_REPLAY_COMPLETION_20261218.md](docs/BENCHMARK_REPLAY_COMPLETION_20261218.md).
- **Completed sealed cumulative `+5` extension (`T41`–`T45` + `NEG_01`–`03`)** under the exact
  recovered Round 7 formal-TeX-statement protocol (`111/111` cells, independently audited:
  `0/3` false acceptances across all models/arms, `+1` Pass-1 same-response TeX gain on
  `qwen3.5:4b | T43`, `0` regressions, `1/276` compile timeout on degenerate truncated Lean 3
  output in `llama3.1:8b | T42 | A_direct_lean | pass1`). Separate NL-only diagnostic
  (`post_v080_calibrated_5_version_native`) kept strictly separate and never pooled.
- Retired the unrelated v6 run at `60/228` and changed-protocol `fair_3way_round7_v1` at `53/240`.
  Archived V4 target-supplied and V2 general-probe results remain preserved as historical records
  only. See [docs/BENCHMARKS.md](docs/BENCHMARKS.md) and [docs/RELEASE_NOTES.md](docs/RELEASE_NOTES.md).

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
