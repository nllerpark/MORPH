# MORPH Substantive Independent Documentation Audit (2026-12-19)

This document records the independent verification of MORPH's synchronized
documentation (`README.md`, `CHANGELOG.md`, `docs/FORMAL_VERIFICATION.md`,
`docs/FORMAL_PROOF_AND_GAP_LEDGER.md`, `docs/SUPPORTED_FRAGMENT.md`,
`docs/RELEASE_NOTES.md`, `docs/reproducibility.md`, `docs/BENCHMARKS.md`)
against actual source code, Lean 4 build outputs, axiom audits, deterministic
regression logs, and archived benchmark receipts.

---

## 1. Verified Source, Build, Axiom Audit, and Regression Receipts

| Evidence Item | Artifact / Command | Independently Verified Result |
|---|---|---|
| **Lean 4 formal library build** | `lake build Morphed` (`lean-toolchain`: `leanprover/lean4:v4.36.0`) | Exit `0`, `66 jobs`, `0` errors, `0` warnings; `32` modules in `src/lean/*.lean` match `lakefile.lean` `roots`. |
| **Per-declaration axiom audit** | `python3 scripts/audit_axioms.py --markdown docs/AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md` | Exit `0`, **`467/467`** top-level `theorem` declarations (`0` `lemma`, `0` `sorryAx`, `0` custom axioms, `0` `unsafe`/`implemented_by`; axioms `⊆ {propext, Quot.sound, Classical.choice}`). Prior ledgers (`AXIOM_AUDIT.md`, `AXIOM_AUDIT_20261219.md`, `AXIOM_AUDIT_20261219_raw_source.md`) preserved untouched. |
| **Full deterministic regression suite** | `PYTHONPATH=src MORPH_LEAN_WORKSPACE=/private/tmp/morph-mathlib-isolated python3 -m unittest discover -s tests -p 'test_*.py' -v` | Exit `0`, **`422` passed, `0` failed, `0` errors, `0` skipped** (`2362.87s`). Saved log `.morph_cache/formal_closure_20261219/full_regression_422.log` (`sha256: e4e11cb4a66c9ea531cd9bfac8d4033c185703a5ce5fd60f079978dbde8758a1`). Prior `420/420` log (`sha256: d8a6be5b...`) preserved untouched. |
| **Exhaustive 467-declaration Mathematical Foundations** | [MATHEMATICAL_FOUNDATIONS.md](MATHEMATICAL_FOUNDATIONS.md) | `467/467` declarations across all `32` modules grouped into 7 theory areas with exact implementation correspondence and explicit PRISM/MDL theory vs. implemented mechanism separation. |
| **Version metadata consistency** | `CHANGELOG.md` (`## [Unreleased]` over baseline `v0.8.0` / `a697d75`), `src/morph/__init__.py` | No premature version bump; baseline consistently cited as `v0.8.0` (`a697d75`). |

---

## 2. Formal Theorem & Production Wiring Audit (No Conflation)

### 2.1 Canonical Roundtrip Theorem vs. Production Raw-Source Parsers
- **Exact hypotheses of `Morph.SymbolicRoundtrip.parseCanonicalSource_encodeCanonicalSource`**:
  - Quantifies universally over `w : DecodedForwardWire` satisfying the purely structural, non-tautological predicate `CanonicalWireWF w`:
    1. `w.frontend ∈ {"python", "tex", "discourse"}`,
    2. `IdentWF w.name` (non-empty, starts with ASCII alpha/`_`, continues with ASCII alnum/`_`),
    3. every binder `(nm, ty)` has `IdentWF nm ∧ (ty = "Int" ∨ ty = "Prop")`,
    4. every assumption `(nm, p)` has `IdentWF nm ∧ PropWF p`,
    5. every step satisfies `StepWF st` (`RuleWF` + valid identifiers + `PropWF`),
    6. `PropWF w.goal`.
  - Proves `parseCanonicalSource (encodeCanonicalSource w) = some w` via compositional suffix lemmas and `String.toList_ofList`.
- **Production wiring audit (`src/morph/`)**:
  - **`MorphSymbolicRoundtrip` is NOT imported or invoked anywhere in `src/morph/`**. It is a formally verified canonical codec and is explicitly distinguished from production parsers in `README.md`, `CHANGELOG.md`, `docs/FORMAL_VERIFICATION.md`, `docs/FORMAL_PROOF_AND_GAP_LEDGER.md`, `docs/SUPPORTED_FRAGMENT.md`, and `docs/RELEASE_NOTES.md`.
  - **Actually wired in production `src/morph/`**:
    - `MorphRawSourceParser` (`certifyRawSourceToJson`, backed by `certifyRawSource_sound`) via `src/morph/passes/lean_translation_bridge.py` for certified `Int`/`Prop` raw sources.
    - `MorphNatArithmetic` (`certifyRawNatSourceToJson`, backed by `certifyRawNatSource_sound`) via `src/morph/passes/lean_translation_bridge.py` for certified `\mathbb{N}` TeX raw sources.
    - `MorphSerializedWire` (`certifyClosedWireWithBinding`, backed by `certificate_source_semantics`) via `src/morph/reverse/dependent_nat_bridge.py` for closed `Nat`/`Fin`/`Pi` reverse wire certs.
    - `MorphRuntime` imported by emitted `lean-core` proofs.

### 2.2 `Nat` Truncated Subtraction Scope & IPC Trust Boundary
- **Verified `Nat` scope (`MorphNatArithmetic.lean`)**: TeX `\mathbb{N}` theorems only; rules limited to `exactHyp`, `truncSubZero` (`a ≤ b → a - b = 0`), `subAddCancel` (`b ≤ a → (a - b) + b = a`), `addComm`, and `leTrans`. Explicitly rejects negative literals, unary negation, `abs`, nonlinear polynomials, induction, and unguarded `(a - b) + b = a` (proved false at `a = 3, b = 5`).
- **IPC trust boundary**: `lean_translation_bridge.py` invokes `lake env lean --stdin` via subprocess, passing JSON-quoted `(frontend, proof_source)` and parsing the single-line JSON response `{ok, emitted_lean4, ...}` before passing `emitted_lean4` to `verify_lean_code` (independent Lean 4 kernel + `#print axioms` audit). Subprocess IPC transport, JSON response parsing, and the Lean 4 kernel + pinned Mathlib environment remain external to Lean's internal proof boundary.

---

## 3. Benchmark Count Reconciliation, Timeouts, and Assistance Asymmetry

1. **Round 7 (`T01`–`T40`, `n = 40`) offline same-saved-response replay (`0` new LLM calls)**:
   - Verified against [BENCHMARK_REPLAY_COMPLETION_20261218.md](BENCHMARK_REPLAY_COMPLETION_20261218.md) and `independent_full_result_audit.json` (`ok: true`, `634/634` observations, `579` unique cache entries, `0` regressions).
   - **Timeout reconciliation**: Initial fail-closed timeout on `qwen3.5:4b | D_morph_tex | T32 | T0` at `616/634` during severe host saturation (`loadavg` `76.88 → 98.59`) was quarantined outside active cache; isolated single-case `T32` replay under recovered load (`loadavg` `9.15 → 8.14`) succeeded cleanly in `28.88s` within the unchanged `45s` budget, and the completed `634/634` replay passed independent audit (`ok: true`).
   - All per-model × per-arm counts (`A_direct_lean`, `C_morph_python`, `D_morph_tex`, experimental `E_morph_discourse`) verified against raw files; `Stored Union` explicitly labeled as **not** fresh `pass@2`.
2. **Sealed cumulative `+5` extension (`T41`–`T45`, `n = 5`; `NEG_01`–`03`, `n = 3`)**:
   - Verified against `sealed_plus5_eval_results.json` (`sha256: f67fc1f4...`) and `independent_plus5_result_audit.json` (`sha256: 81f199fa...`): `111/111` cells, `231` unique cached requests, `6/6` standalone Lean replays verified, `0/3` negative-control false accepts across all models/arms, `+1` Pass-1 same-response TeX gain (`qwen3.5:4b | T43`), `0` regressions.
   - **Timeout reconciliation**: `1/276` compile timeout on `llama3.1:8b | T42 | A_direct_lean | pass1` caused by degenerate truncated Lean 3 output (`import mathlib`, `begin`, repeated `rw` loop); `pass2` completed without timeout and failed cleanly.
3. **Assistance asymmetry & framing hygiene**:
   - Retrieval-assisted Lean (`B_assisted_lean`) is excluded from official `README.md` tables and headlines and retained only in internal archived benchmark records.
   - Discourse is explicitly labeled **experimental at the language/structural design level** across `README.md`, `CHANGELOG.md`, `docs/SUPPORTED_FRAGMENT.md`, and `docs/FORMAL_PROOF_AND_GAP_LEDGER.md`.
   - Separate NL-only diagnostics (`post_v080_calibrated_5_version_native`) and retired runs (`v6`, `fair_3way_round7_v1`, V4 target-supplied) are never pooled with formal-statement `40+5`.

---

## 4. Remaining Gaps (Explicitly Preserved)

1. No universal symbolic roundtrip proof for arbitrary human surface whitespace/precedence variations in `MorphRawSourceParser.parseRawSource` or `MorphNatArithmetic.parseRawNatTex` (only for the unwired canonical codec `MorphSymbolicRoundtrip`).
2. No mechanized Python-to-Lean refinement proof for out-of-fragment fallback paths (`unverified_python_compiler_kernel_checked`: `Real`, `Rat`, nonlinear `^`, `\frac`, `induction`, `case_split`, separate `statement_source`, `Mat2`).
3. Subprocess IPC transport to `lake env lean --stdin` and external kernel/Mathlib execution remain part of the runtime trust boundary.
4. Experimental Discourse remains a bounded controlled fragment; `Σ`/subtypes, general matrices/tensors beyond `2×2`, topology, and `List`/pairs remain outside executable forward support.
