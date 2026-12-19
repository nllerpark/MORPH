# MORPH Pre-Release Notes (Post-`v0.8.0` Consolidation)

Baseline: `v0.8.0` (`a697d75be6132cb4affe691901c58d520e5d3acf`).

**Benchmark status (completed & independently audited):**
- **Round 7 (`T01`–`T40`, `n = 40`) offline same-saved-response replay (`0` new LLM calls)** is **complete and independently audited** (`verify_completed_replay.py --phase full` → `ok: true`, `634/634` MORPH observations, `0` regressions; transient host-load timeout on `qwen3.5:4b | D_morph_tex | T32 | T0` quarantined and reconciled via recovered-load retry within the unchanged `45s` budget). See [BENCHMARK_REPLAY_COMPLETION_20261218.md](BENCHMARK_REPLAY_COMPLETION_20261218.md).
- **Sealed cumulative `+5` extension (`T41`–`T45`, `n = 5` + `NEG_01`–`03`, `n = 3`)** under the exact recovered Round 7 formal-TeX-statement protocol is **complete and independently audited** (`111/111` cells, `0/3` false accepts across all models/arms, `+1` Pass-1 same-response TeX gain on `qwen3.5:4b | T43`, `0` regressions; `1/276` compile timeout on degenerate truncated Lean 3 output in `llama3.1:8b | T42 | A_direct_lean | pass1`). See [DESIGN_AND_MANIFEST.md](../benchmarks/cumulative_40_plus_5_design/DESIGN_AND_MANIFEST.md) and [independent_plus5_result_audit.json](../benchmarks/cumulative_40_plus_5_design/independent_plus5_result_audit.json).
- Separate NL-only diagnostics (`post_v080_calibrated_5_version_native`) are kept strictly separate and never pooled. Retired runs (`v6` at `60/228`, `fair_3way_round7_v1` at `53/240`) and archived target-supplied V4 / V2 probes remain preserved as historical diagnostics only.

## 1. Formal Verification & Metatheory (`23 → 32` Modules, `318 → 467` Audited Theorems)

- **Scoped implicational logic (`MorphScopedLogic.lean`, `11` theorems)**, **Dependent Sigma & subtype sections (`MorphDependentExtension.lean`, `13` theorems)**, **Arithmetic wire completeness & round trips (`MorphNatWireRoundtrip.lean`, `13` theorems; `MorphSerializedWire.lean`, `17` theorems)**, and **Independent observational audit (`MorphIndependentAudit.lean`, `7` theorems)**.
- **Executable fragment & certificate boundary (`MorphExecutableRefinement.lean`, `43` theorems)**: token-safe TeX `|e|` / `\lvert...\rvert` parsing & fail-closed ambiguity rejection, hygienic anonymous `Since` desugaring (`freshSinceName_not_mem`, `desugarSteps_preserves_proof_semantics`), executable Core IR soundness (`checkCoreTheorem_sound`), and non-tautological certificate boundary separations (`certificate_boundary_sound`, `drifted_statement_cert_not_sound`).
- **Direct raw-source checked production executables (`MorphForwardWire.lean`, `12` theorems; `MorphRawSourceParser.lean`, `15` theorems; `MorphNatArithmetic.lean`, `13` theorems)**:
  - `MorphRawSourceParser` (`certifyRawSource_sound`) and `MorphNatArithmetic` (`certifyRawNatSource_sound`, exact Lean `Nat.sub` truncated subtraction `natSub_truncates_when_le`, `natSub_add_cancel_of_ge`, `natSub_differs_from_intSub`) are invoked directly in production by `MorphCompiler.compile_and_verify` on unmodified raw source strings.
- **Universal symbolic roundtrip (`MorphSymbolicRoundtrip.lean`, `21` theorems)**:
  - Proves `∀ w, CanonicalWireWF w → parseCanonicalSource (encodeCanonicalSource w) = some w` over a non-tautological structural well-formedness predicate with constructive non-vacuity witnesses. **Explicitly NOT wired into production `MorphCompiler`** (distinct from the production raw-source parsers above).
- **Latest timestamped axiom audit**: [AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md](AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md) passes **`467 / 467`** declarations across `32` modules under Lean `v4.36.0` (`0` `sorryAx`, `0` forbidden constructs; prior ledgers preserved untouched).

## 2. Compiler, Production Checked Boundary & Regression Suite

- **Production checked raw-source boundary**: `src/morph/passes/lean_translation_bridge.py` passes unmodified raw `proof_source` directly to Lean (`MorphRawSourceParser` for `Int`/`Prop`, `MorphNatArithmetic` for `\mathbb{N}` TeX) for the certified fragment (`translation_boundary = "verified_lean_executable"`), replacing Python lowering/emission before independent Lean 4 kernel verification. Outside the certified fragment, the bridge fails closed under `unverified_python_compiler_kernel_checked`.
- **Frontend & protocol hardening**: TeX `|e|`, anonymous `Since`, relation/logical alias normalization, Python terminal `with assume`/`if` telescopes, opt-in structured Lean statement replay (`Filter.Tendsto` dual-filter retention), source-level repair feedback (`src/morph/protocol.py`), and fail-closed benchmark contract (`src/morph/benchmark_contract.py`).
- **Full deterministic regression suite**: **`422 / 422` passed** (`0` failed, `0` errors, `0` skipped) with `PYTHONPATH=src MORPH_LEAN_WORKSPACE=/private/tmp/morph-mathlib-isolated` (saved log `.morph_cache/formal_closure_20261219/full_regression_422.log`, `sha256: e4e11cb4...`; prior `420/420` log preserved untouched).

## 3. Archived V2 Benchmark Results & Disclosed Failures

This section preserves the V2 candidate snapshot
`0a0caeea439da469cdc4feda09aaa1f859814af68c6687405f0ce7b7a5025070`
from [its results](../benchmarks/expanded_local_v2/results.json). Its scores and
test totals are historical evidence, not a completed evaluation of the latest
working tree or the original `40`-problem continuity replay.

- **Deterministic coverage (`240`-case general mathematics suite, `benchmarks/expanded_local_v2/`)**:
  - `240 / 240` native Lean/Mathlib references verified (`120` proved, `120` refuted, clean axioms).
  - `369 / 369` full unit/integration tests pass against pinned Mathlib `56a00585`.
  - `4 / 4` held-out wire valid cases accepted; `0 / 3` mutated wire false acceptances.
  - `56 / 62` supplied frontend probes accepted identically in both `a697d75` and candidate (`0` false acceptances, `0` gains/regressions).
- **Single-pass local LLM probe (`48` stratified cases × `3` local Ollama models = `288` requests, zero postselection)**:
  - **False-proposition safety**: **`0 / 72` false acceptances** in Direct Lean, Old MORPH (`a697d75`), and V2 candidate MORPH.
  - **Positive-proposition acceptance**: **Direct Lean `10 / 72` (`13.9%`)** (`qwen3.5:9b` `9/24`, `qwen3.5:4b` `1/24`, `llama3.1:8b` `0/24`) vs. **Old MORPH `0 / 72`** and **V2 candidate MORPH `0 / 72`** on identical MORPH responses (`0` gains, `0` regressions).
  - **Disclosed failure modes**: MORPH single-pass failures on general Mathlib domains were dominated by unsupported/unparsed syntax (`38` `OPEN`), model abstention (`19`), and theorem-name/formatting mismatches (`10` `wrong_theorem_name`, `5` `empty_or_malformed`). Direct Lean failed primarily on protocol formatting (`55` `native_body_outside_protocol`).
  - **Self-hosted Discourse round trip**: `6 / 7` passed; the Python existential proof lifted its witness into a helper theorem and failed reverse Discourse replay (`UNRESOLVED_INFERENCE` / `sorryAx` gate), preserved as a disclosed failure.

## 4. Open Limitations

- Universal canonical JSON parser/serializer correspondence and round-trip completeness for the full `Fin`/`Pi` wire fragment remain open.
- `MorphScopedLogic`, `MorphDependentExtension`, and `MorphIndependentAudit` are handwritten Lean bootstrap models; general Python/TeX/Discourse frontend-to-model refinement remains open.
- No independent proof synthesis claim is made; kernel replay is strictly separated from synthesis.
