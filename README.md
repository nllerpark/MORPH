# MORPH

MORPH is a research compiler and deterministic decompiler for mathematical
statements and proof sketches. Authors write proofs in a restricted Python proof
DSL, a mathematical TeX subset, or an **experimental** controlled mathematical
discourse syntax, and MORPH compiles them into Lean 4 for independent kernel
verification — or decompiles verified Lean 4 declarations back into structured
exposition with optional isolated kernel replay.

> **Scope & Trust Boundary**: MORPH is research software with intentionally
> bounded supported fragments. A `"supported"` label means a proposition's types
> and syntax fall inside the documented frontend grammar — it does **not**
> guarantee proof success or universal correctness. Unsupported constructs fail
> closed. The **Discourse** frontend is **experimental at the language and
> structural design level** (a small controlled fragment backed by Lambek/DRS
> models, not mature or unrestricted natural language). See
> [docs/SUPPORTED_FRAGMENT.md](docs/SUPPORTED_FRAGMENT.md).

---

## What Changed in This Update (Since `v0.8.0` / `a697d75`)

- **Formal metatheory & checked production raw-source boundary (`23 → 33` Lean modules, `318 → 487` audited top-level `theorem` declarations)**:
  - Added `MorphScopedLogic.lean` (`11` theorems), `MorphDependentExtension.lean` (`13` theorems), `MorphNatWireRoundtrip.lean` (`13` theorems), `MorphIndependentAudit.lean` (`7` theorems), `MorphExecutableRefinement.lean` (`43` theorems), `MorphForwardWire.lean` (`12` theorems), `MorphRawSourceParser.lean` (`15` theorems), **`MorphSymbolicRoundtrip.lean`** (`21` theorems: universal symbolic `∀ w, CanonicalWireWF w → parseCanonicalSource (encodeCanonicalSource w) = some w`, compositional suffix lemmas, acceptance soundness, constructive non-vacuity), **`MorphNatArithmetic.lean`** (`13` theorems: certified `Nat` arithmetic with exact Lean truncated subtraction `natSub_truncates_when_le`, `natSub_add_cancel_of_ge`, `natSub_differs_from_intSub`, `certifyRawNatSource_sound`, and fail-closed rejection of unguarded `(a - b) + b = a`), and **`MorphDAGBounds.lean`** (`20` theorems: abstract postorder saturating-bound equivalence `satTable_eq_min_exactTable`, `guardedRender_preserves_accepted`, `guardedRender_rejects_oversized`, and `diamond22_exact_bytes = 22020083`), and extended `MorphSerializedWire.lean` (`certificate_source_semantics`).
  - Wired **`src/morph/passes/lean_translation_bridge.py`** directly into `MorphCompiler.compile_and_verify`: for inputs in the certified `Int`/`Prop` and `Nat` (`\mathbb{N}`) executable fragments, Python passes the **exact unmodified raw `proof_source` string** directly to Lean (`MorphRawSourceParser` / `MorphNatArithmetic`, eliminating unverified Python source-to-JSON serialization and `emit_lean` from the trust boundary), runs Lean's total raw parser, checker, and emitter (`translation_boundary = "verified_lean_executable"`), and independently kernel-verifies the emitted Lean 4 theorem. Outside the certified fragment, the bridge fails closed and falls back under the explicit label `unverified_python_compiler_kernel_checked`.
  - Zero `lemma`, zero `sorry`, zero `admit`, zero custom `axiom`, zero `unsafe`/`implemented_by` ([docs/AXIOM_AUDIT_20261219_dag_bounds.md](docs/AXIOM_AUDIT_20261219_dag_bounds.md), `487/487` passed).
- **Reverse kernel certificate DAG resource hardening (`src/morph/reverse/kernel_certificate.py`)**:
  - Pre-render $O(V + E)$ saturating UTF-8 byte lower bounds (Phase 2), iterative stack rendering with live byte/work guards (Phase 3), bounded universe levels/literals/replay bundles, and `434/434` deterministic tests (`0` failed, `0` skipped with `MORPH_LEAN_WORKSPACE`). Controlled A/B comparison against `90855e16` ([docs/DAG_HARDENING_BENCHMARK_20261219.md](docs/DAG_HARDENING_BENCHMARK_20261219.md), [docs/DAG_RESOURCE_HARDENING_20261219.md](docs/DAG_RESOURCE_HARDENING_20261219.md)) shows byte-identical parity on the `15` mutually accepted renderer fixtures and `3` end-to-end Mathlib theorems, `2.9×` faster rendering on `real_ring_poly`/`real_linarith_chain` (trading `+1.1–2.7 MB` peak `tracemalloc` on large proofs and `+39–180 µs` on tiny DAGs), and `37,711×` faster pre-render rejection on the reproduced 22-node 21 MiB diamond (`25.83 s → 0.69 ms`, `11.1 KB` peak). `MorphDAGBounds.lean` proves the formal saturating-bound model; Python correspondence is empirically tested, and raw JSON deserialization before `kernel_certificate.py` remains governed by Lean-side extraction caps.
- **Frontend & compiler extensions (`src/morph/`)**:
  - **TeX frontend** (`src/morph/frontends/tex_frontend.py`): general token-safe absolute value syntax (`|e|`), general anonymous `Since` proof steps with hygienic deterministic fresh names, token-aware relation/logical alias normalization (`\ge`, `\le`, `\to`), and fail-closed rejection of ambiguous bars.
  - **Python frontend** (`src/morph/frontends/python_frontend.py`): scoped assumption telescopes (`with assume(...) as h:`) and direct term returns (`return h`), with stricter rejection of unsupported AST constructs.
  - **Discourse frontend** (`src/morph/frontends/discourse_frontend.py`, *experimental*): scoped assumption handling and structural parse checks within its bounded controlled fragment.
  - **Backend, verifier, and repair protocol** (`lean_emitter.py`, `verifier.py`, `protocol.py`, `benchmark_contract.py`): bounded Lean verification timeouts (`45s` default), exact statement-preservation checks, source-level diagnostic feedback (`format_source_repair_feedback`, filtering non-actionable Lean warnings without target-Lean/oracle leakage), and fail-closed benchmark validity gates.
  - **Reverse & wire certification** (`src/morph/reverse/`): closed `Nat`/`Fin`/`Pi` serialized wire certification invoked in Lean (`MorphSerializedWire.certifyClosedWireWithBinding`) and opt-in structured statement replay with explicit hazard flags for unsupported constructs.
- **Verified cumulative 45-problem evaluation**: completed offline same-saved-response replay on the archived `40`-problem Round 7 suite (`T01`–`T40`) with `0` regressions and `+1` to `+7` TeX compiler gains by model, plus a sealed `+5` cumulative extension (`T41`–`T45` + `3` negative controls) under the identical recovered formal-TeX-statement protocol (`0/3` false acceptances across all models and arms).

---

## Theoretical Architecture & Motivations

MORPH is designed around separating **surface mathematical representation** from
**independent kernel verification**:

1. **Compositional IR & Multi-Frontend Compilation**: Python, TeX, and
   experimental Discourse frontends lower into a shared typed intermediate
   representation (`ast_nodes.py`) before emitting Lean 4 (`lean_emitter.py`).
   The compiler never trusts surface syntax or model outputs; Lean 4's kernel
   remains the sole proof authority.
2. **Attribute-Grammar / Scheduling & Scoped Logic**: Proof steps form a
   dependency-checked DAG with lexical hypothesis scopes (`MorphMetatheory.lean`,
   `MorphScheduling.lean`, `MorphScopedLogic.lean`). Independent steps are
   invariant under admissible topological schedules in the formal model.
3. **Lambek Calculus & Discourse Representation Structures (Experimental)**:
   `MorphLambek.lean` and `MorphDiscourse.lean` study compositional parsing and
   anaphoric scope discipline for controlled mathematical prose. This layer is
   explicitly **experimental** and models a restricted structural grammar, not
   general natural language.
4. **Bidirectional Roundtrip, Compression & Exact Wire Certificates**:
   Reverse decompilation (`src/morph/reverse/`) decodes verified Lean
   declarations back into structured exposition (`MorphReverseSemantics.lean`,
   `MorphBidirectional.lean`, `MorphExpositionCompression.lean`). For closed
   `Nat`/`Fin`/`Pi` terms, production reverse compilation invokes Lean's
   `MorphSerializedWire.certifyClosedWireWithBinding` (`MorphDependentCore.lean`,
   `MorphSerializedWire.lean`, `MorphNatWireRoundtrip.lean`).

See [docs/MATHEMATICAL_FOUNDATIONS.md](docs/MATHEMATICAL_FOUNDATIONS.md)
(exhaustive `467`-declaration index grouped by theory & implementation
correspondence, explicitly separating PRISM/MDL theoretical bounds from
implemented runtime mechanisms), [docs/THEORETICAL_FOUNDATIONS.md](docs/THEORETICAL_FOUNDATIONS.md),
and [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md).

---

## Expected Benefits vs. Actually Proved Guarantees

| Layer | Expected Benefit / Design Motivation | What Is Actually Proved or Enforced Today | Open Limits / Not Claimed |
|---|---|---|---|
| **Lean 4 Kernel Authority** | Zero unsound proof acceptance regardless of frontend or LLM errors | Every accepted proof passes `lake env lean` + exact statement comparison + axiom audit (`⊆ {propext, Classical.choice, Quot.sound}`). | Depends on the Lean 4 kernel and pinned Mathlib environment. |
| **Formal Metatheory & Checked Lean Executables (`src/lean/`, `32` modules, `467` theorems)** | Soundness of typing, scoped blocks, scheduling, raw-source parsing, symbolic encode/parse roundtrip, `Nat` truncated subtraction, and certificate boundary | Verified Lean theorems include `morphed_type_soundness`, `statement_preservation`, `global_scheduling_invariance`, `base_sequent_derivability_iff`, `conservative_roundtrip`, `sigma_sections_equivalence`, `certificate_source_semantics`, `certifyClosedNat_complete`, `parseTexExpr_abs_diff_sound`, `freshSinceName_not_mem`, `desugarSteps_preserves_proof_semantics`, `checkCoreTheorem_sound`, `certificate_boundary_sound`, `drifted_statement_cert_not_sound`, `certifyForwardWire_sound`, `certifyRawSource_sound`, **`parseCanonicalSource_encodeCanonicalSource`**, and **`certifyRawNatSource_sound`**. Production `MorphCompiler` directly invokes `MorphRawSourceParser` (`Int`/`Prop`) and `MorphNatArithmetic` (`Nat` TeX `\mathbb{N}`: `exactHyp`, `truncSubZero`, `subAddCancel`, `addComm`, `leTrans`) for the certified fragment (`verified_lean_executable`), and `MorphSerializedWire` for closed `Nat`/`Fin`/`Pi` reverse certs. | **`MorphSymbolicRoundtrip` (`parseCanonicalSource ∘ encodeCanonicalSource = some` over `CanonicalWireWF`) is a formally verified canonical codec and is NOT wired into production `MorphCompiler`** — do not conflate it with the production raw-source parsers (`MorphRawSourceParser`, `MorphNatArithmetic`). Outside the certified forward `Int`/`Prop`/`Nat` raw-source fragment and closed reverse `Nat`/`Fin`/`Pi` wire fragment, there is **no mechanized refinement proof** from Python to Lean; fallback paths are labeled `unverified_python_compiler_kernel_checked` and checked by Lean's kernel plus `422/422` deterministic tests (`0` failed, `0` skipped with `MORPH_LEAN_WORKSPACE`). Subprocess IPC transport to `lake env lean --stdin` and JSON output parsing remain in the runtime trust boundary. |
| **Multi-Frontend Compilation (Python / TeX / Discourse)** | Lower syntax friction than raw Lean 4 for local models and human proof sketches | Empirically higher acceptance than unassisted Direct Lean on Round 7 TeX (`T01`–`T40` replay) and `+5` (`T41`–`T45`), with `0/3` negative-control false accepts. | Model- and frontend-dependent; Python and experimental Discourse still fail frequently on syntax/scope errors, and hard multi-step logic (`T44`) remains unsolved (`0/3` all arms). |
| **Reverse Decompilation & Wire Certs** | Audit Lean declarations in human-readable form without silent semantic drift | `unsupported_never_approximated` (formal model); production fail-closed hazard flags for unsupported constructs; Lean-checked wire cert for closed `Nat`/`Fin`/`Pi`. | `Σ`/subtypes, general matrices/tensors, topology (`Set`/`Filter.Tendsto`), and general `List`/pair projections are outside executable forward support and flagged as hazards until kernel-replayed. |

Full theorem inventory, call-path map, and open gaps: [docs/FORMAL_VERIFICATION.md](docs/FORMAL_VERIFICATION.md), [docs/FORMAL_PROOF_AND_GAP_LEDGER.md](docs/FORMAL_PROOF_AND_GAP_LEDGER.md), and [docs/AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md](docs/AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md).

---

## Quick Start & Runnable Examples

Requirements: Lean 4 (`lean-toolchain`: `leanprover/lean4:v4.36.0`) and Python
3.11+. Core compilation, formal builds, and deterministic tests require no
network access or LLM service.

```sh
# 1. Build the Lean 4 formal library (33 modules, 487 audited theorems)
lake build Morphed

# 2. Verify repo-wide axiom & forbidden-construct hygiene
python3 scripts/audit_axioms.py

# 3. Run the deterministic unit, integration & differential suite (434 tests)
PYTHONPATH=src python3 -m unittest discover -s tests -p 'test_*.py'
```

### Example 1: Scoped Logic in Python → Lean 4 Kernel

Save as `scoped_imp.py`:

```python
def scoped_imp(p: Prop, q: Prop) -> Prop:
    with assume(p) as hp:
        with assume(q) as hq:
            return hp
```

```sh
python3 -m src.morph.cli verify --frontend python --profile lean-core scoped_imp.py
```

Emitted Lean 4 (`PROVED`, axioms `[]`):

```lean
theorem scoped_imp (p : Prop) (q : Prop) (hp : p) (hq : q) : p := by
  exact hp
```

### Example 2: Mathematical TeX with Anonymous `Since` Steps → Lean 4 Kernel

Save as `int_chain.tex`:

```tex
\begin{theorem}[int_chain]
\forall a, b, c \in \mathbb{Z}, 2*a \le b + 1 \to b \le 2*c - 3 \to a \le c - 1
\end{theorem}
\begin{proof}
Have h1: 2*a <= b + 1.
Since h1, 2*a <= b + 1.
Have h2: b <= 2*c - 3.
Since h2, b <= 2*c - 3.
Have h3: a <= c - 1.
QED.
\end{proof}
```

```sh
python3 -m src.morph.cli verify --frontend tex --profile lean-mathlib int_chain.tex
```

In `v0.8.0`, the anonymous `Since h1, ...` steps failed with `UNRECOGNIZED_DISCOURSE`; in the current compiler, they desugar hygienically to fresh step names and verify cleanly in Lean 4 (`PROVED`, exact statement match, clean axioms).

---

## Verified Benchmark Results: Compiler-Induced Proving Capability & Cumulative `+5` Extension

> **Lead Result — Compiler-Induced Proving Capability on Identical Saved Responses (Round 7 `T01`–`T40`, `0` New LLM Calls)**:
> Evaluating `v0.8.0` (`ee71e5f9…`) vs. the current frozen compiler (`aa684811…`)
> on the **exact same archived LLM outputs** isolates pure compiler-induced
> proving capability without prompt or sampling variance:
> - **`D_morph_tex` (`0` regressions across all 9 model × arm cells)**:
>   - `qwen3.5:4b`: **`11/40 → 17/40`** first-pass (`+6`), **`18/40 → 25/40`** stored-union (`+7`) vs. Direct Lean `A` `3/40` (`2` both / `23` MORPH-only / `1` Direct-only).
>   - `llama3.1:8b`: **`14/40 → 15/40`** first-pass (`+1`), **`15/40 → 16/40`** stored-union (`+1`) vs. Direct Lean `A` `1/40` (`1` both / `15` MORPH-only / `0` Direct-only).
>   - `qwen3.5:9b`: **`30/40 → 34/40`** first-pass (`+4`), **`31/40 → 35/40`** stored-union (`+4`) vs. Direct Lean `A` `11/40` (`9` both / `26` MORPH-only / `2` Direct-only).
> - `C_morph_python` and experimental `E_morph_discourse` had `0` gains and `0` losses on identical saved responses.
>
> **Protocol Separation & Honesty Notice**:
> - **Part A (`T01`–`T40`, `n = 40`)** is offline **same-saved-response compiler replay** (`0` new LLM calls), **not** independent fresh 45-problem inference.
> - **Part B (`T41`–`T45`, `n = 5` positive + `NEG_01`–`03`, `n = 3` negative)** is a sealed fresh local-LLM evaluation under the exact recovered Round 7 formal-TeX-statement protocol (`temperature=0.1`, `seed=42`, `num_predict=384`, `1` repair pass, `45s` Lean timeout).
> - **Part C (`C41`–`C45`, NL-only)** is a separate natural-language-only diagnostic, never pooled with formal-statement `40+5`.
> - **Direct Lean only**: Official tables compare MORPH Python (`C`), TeX (`D` / `D_v2`), and experimental Discourse (`E`) against **unassisted Direct Lean (`A_direct_lean`)** only. Retrieval-assisted Lean records are excluded from official tables and headlines and retained only in internal benchmark archives.
> - **No pooled headline**: All counts are reported per model × per arm, with first-pass and retry/union results separated.
> - **Pinned environment**: Local Ollama models on `127.0.0.1` (`qwen3.5:4b` `7f3251fa…`, `llama3.1:8b` `46e0c10c…`, `qwen3.5:9b` `d63f830f…`), Lean `v4.35.0`, Mathlib `56a00585…`.

### Part A: Archived Round 7 (`T01`–`T40`, `n = 40`) — Offline Same-Saved-Response Replay (`0` New LLM Calls)

Independently audited (`benchmarks/continuity_repair/verify_completed_replay.py --phase full` → `ok: true`, `634` MORPH observations, `579` unique cache entries, `0` regressions). See [docs/BENCHMARK_REPLAY_COMPLETION_20261218.md](docs/BENCHMARK_REPLAY_COMPLETION_20261218.md).

*`Stored Union` aggregates existing archived turns (`T0 ∪ T1`) and is explicitly **not** fresh `pass@2`.*

| Model | Arm | First Pass (`turn=0`) `v0.8.0` → `current` | Stored Union (`T0 ∪ T1`, not `pass@2`) `v0.8.0` → `current` | `v0.8.0 → current` Gains / Losses (Union) | Paired vs. Direct Lean `A` (Current Union: both / MORPH-only / Direct-only) |
|---|---|---:|---:|---|---|
| **`qwen3.5:4b`** | Direct Lean (`A`) | `3/40` | `3/40` | *(baseline)* | — |
| | MORPH Python (`C`) | `1/40` → `1/40` | `6/40` → `6/40` | `0` / `0` | `0` / `6` / `3` |
| | MORPH TeX (`D`) | `11/40` → **`17/40`** | `18/40` → **`25/40`** | **`+7`** (`T08,T12,T13,T24,T32,T34,T39`) / `0` | `2` / `23` / `1` |
| | MORPH Discourse (`E`, *exp.*) | `1/40` → `1/40` | `3/40` → `3/40` | `0` / `0` | `0` / `3` / `3` |
| **`llama3.1:8b`** | Direct Lean (`A`) | `1/40` | `1/40` | *(baseline)* | — |
| | MORPH Python (`C`) | `4/40` → `4/40` | `7/40` → `7/40` | `0` / `0` | `0` / `7` / `1` |
| | MORPH TeX (`D`) | `14/40` → **`15/40`** | `15/40` → **`16/40`** | **`+1`** (`T30`) / `0` | `1` / `15` / `0` |
| | MORPH Discourse (`E`, *exp.*) | `5/40` → `5/40` | `9/40` → `9/40` | `0` / `0` | `1` / `8` / `0` |
| **`qwen3.5:9b`** | Direct Lean (`A`) | `6/40` | `11/40` | *(baseline)* | — |
| | MORPH Python (`C`) | `6/40` → `6/40` | `12/40` → `12/40` | `0` / `0` | `1` / `11` / `10` |
| | MORPH TeX (`D`) | `30/40` → **`34/40`** | `31/40` → **`35/40`** | **`+4`** (`T30,T31,T32,T34`) / `0` | `9` / `26` / `2` |
| | MORPH Discourse (`E`, *exp.*) | `9/40` → `9/40` | `20/40` → `20/40` | `0` / `0` | `6` / `14` / `5` |

- First-pass (`turn=0`) `v0.8.0 → current` TeX gains: `qwen3.5:4b` **`+6`** (`T13, T21, T23, T24, T32, T39`), `llama3.1:8b` **`+1`** (`T30`), `qwen3.5:9b` **`+4`** (`T30, T31, T32, T34`); `0` losses across all `9` model × arm cells.
- On identical saved responses, `C_morph_python` and experimental `E_morph_discourse` had `0` gains and `0` losses.
- **Transient timeout reconciliation**: An initial fail-closed timeout occurred at `616/634` on `qwen3.5:4b | D_morph_tex | T32 | T0` during host saturation (`loadavg` `76.88 → 98.59`); the timed-out entry was quarantined outside active cache, `T32` succeeded cleanly on isolated retry under recovered load (`28.88s` within unchanged `45s` budget), and the completed `634/634` replay passed `verify_completed_replay.py --phase full` (`ok: true`, exit `0`). See [docs/BENCHMARK_REPLAY_COMPLETION_20261218.md](docs/BENCHMARK_REPLAY_COMPLETION_20261218.md#4-transient-timeout-disclosure-and-recovery-audit-trail).

### Part B: Sealed Cumulative `+5` Extension (`T41`–`T45`, `n = 5`; `NEG_01`–`03`, `n = 3` Separate)

Fresh local-LLM evaluation under the exact recovered Round 7 formal-TeX-statement protocol (`lock.json` `sha256: ee36e25a…`, `results` `sha256: f67fc1f4…`, independent audit `sha256: 81f199fa…`). Pass-1 evaluates `v0.8.0` and `current` on identical raw LLM responses; Final adds `1` independent version-specific repair pass. See [benchmarks/cumulative_40_plus_5_design/DESIGN_AND_MANIFEST.md](benchmarks/cumulative_40_plus_5_design/DESIGN_AND_MANIFEST.md) and [independent_plus5_result_audit.json](benchmarks/cumulative_40_plus_5_design/independent_plus5_result_audit.json).

| Model | Arm | Pass-1 (Same Response) `v0.8.0` → `current` | Final (Indep. Repair) `v0.8.0` → `current` | Accepted IDs (Current Final) | `v0.8.0 → current` Gains / Losses | Negative Controls False Accepts (`n = 3`) |
|---|---|---:|---:|---|---|---:|
| **`qwen3.5:4b`** | Direct Lean (`A`) | `0/5` | `0/5` | — | *(baseline)* | `0/3` |
| | MORPH Python (`C`) | `0/5` → `0/5` | `1/5` → `1/5` | `T42` | `0` / `0` | `0/3` → `0/3` |
| | MORPH TeX (`D_v2`) | `1/5` → **`2/5`** | `1/5` → **`2/5`** | `T42, T43` | **`+1`** (`T43`) / `0` | `0/3` → `0/3` |
| | MORPH Discourse (`E`, *exp.*) | `0/5` → `0/5` | `0/5` → `0/5` | — | `0` / `0` | `0/3` → `0/3` |
| **`llama3.1:8b`** | Direct Lean (`A`) | `0/5` | `0/5` | — | *(baseline)* | `0/3` |
| | MORPH Python (`C`) | `0/5` → `0/5` | `0/5` → `0/5` | — | `0` / `0` | `0/3` → `0/3` |
| | MORPH TeX (`D_v2`) | `1/5` → `1/5` | `1/5` → `1/5` | `T45` | `0` / `0` | `0/3` → `0/3` |
| | MORPH Discourse (`E`, *exp.*) | `0/5` → `0/5` | `0/5` → `0/5` | — | `0` / `0` | `0/3` → `0/3` |
| **`qwen3.5:9b`** | Direct Lean (`A`) | `0/5` | `0/5` | — | *(baseline)* | `0/3` |
| | MORPH Python (`C`) | `0/5` → `0/5` | `2/5` → `2/5` | `T42, T43` | `0` / `0` | `0/3` → `0/3` |
| | MORPH TeX (`D_v2`) | `3/5` → `3/5` | `3/5` → `3/5` | `T42, T43, T45` | `0` / `0` | `0/3` → `0/3` |
| | MORPH Discourse (`E`, *exp.*) | `1/5` → `1/5` | `1/5` → `1/5` | `T45` | `0` / `0` | `0/3` → `0/3` |

- **Negative controls (`NEG_01`–`03`, `n = 3`)**: **`0/3` false acceptances** across every model, every arm, and both `v0.8.0` and `current`.
- **Single observed `v0.8.0 → current` gain (`+1` Pass-1 same-response, `0` regressions)**: `qwen3.5:4b | D_morph_tex_v2 | T43` (anonymous `Since` steps rejected by `v0.8.0` with `UNRECOGNIZED_DISCOURSE`, accepted by `current` on Pass 1).
- **Hard-case disclosures**:
  - `T41` (`2ab ≤ a² + b² + |a - b|`): `0/3` on Direct Lean and all MORPH arms. `v0.8.0` fails at parse (`TEX_EXPR_ERROR` on `|a - b|`, which requires `\operatorname{abs}(a - b)` in `v0.8.0`); `current` parses `|a - b|` natively in TeX and reaches Lean verification (`LEAN_VERIFICATION_ERROR`), but no model closed the proof without hints.
  - `T44` (5-variable disjunction elimination + implication composition): `0/3` across Direct Lean and all MORPH arms.
  - One 45s compile timeout occurred on `llama3.1:8b | T42 | Direct Lean | pass1` due to degenerate truncated Lean 3 output (`import mathlib`, `begin`, repeated `rw` loop); `pass2` completed without timeout and failed cleanly.

### Part C: Separate NL-Only Diagnostic (Never Pooled With Formal-Statement `40+5`)

A separate diagnostic ([benchmarks/post_v080_calibrated_5_version_native/](benchmarks/post_v080_calibrated_5_version_native/)) evaluated the same 5 mathematical propositions (`C41`–`C45`, plus `3` negative controls) from **natural-language descriptions only** (no formal TeX statement in any arm):
- Direct Lean (`A`, after auditing ```` ```lean4 ```` fence extraction in [saved_results_audit.json](benchmarks/cumulative_40_plus_5_design/saved_results_audit.json)): `qwen3.5:4b` `1/5`, `llama3.1:8b` `0/5`, `qwen3.5:9b` `1/5` (`0/3` neg false accepts).
- MORPH TeX version-native prompt: `v0.8.0` `1/5` / `0/5` / `0/5`; `current` `1/5` / `1/5` / `0/5` (`0/3` neg false accepts).
- This confirms that end-to-end formalization from pure natural language remains substantially harder for 4B–9B local models than proof authoring from a given formal statement.

---

## Supported Fragment & Explicit Limits

> `"supported"` means syntax and types lie in the documented frontend grammar —
> not guaranteed proof success. See [docs/SUPPORTED_FRAGMENT.md](docs/SUPPORTED_FRAGMENT.md)
> and [docs/MORPH_SOURCE_SPEC.md](docs/MORPH_SOURCE_SPEC.md) for exact grammars and
> negative controls.

| Math Domain | Python Frontend | TeX Frontend | Discourse Frontend *(Experimental)* | Reverse Replay / Wire | Lean Formal Model |
|---|---|---|---|---|---|
| **Propositional / scoped logic** | Supported (`with assume`/`if` telescopes, `return h`) | Supported subset (ambiguous TeX fails closed) | Experimental controlled subset (`Assume`/`Goal`/`Therefore`) | Opt-in structured statement replay & discourse decompilation | `MorphScopedLogic`, `MorphIndependentAudit` |
| **Arithmetic (`Nat` / `Int` / `Rat`)** | Supported (`ring`, `omega`, `linarith`, `field_simp`) | Supported (`Have h: ...`, anonymous/named `Since`, `QED.`) | Experimental controlled subset | Closed `Nat` wire cert (`MorphSerializedWire`, `MorphNatWireRoundtrip`) | `MorphArithmetic`, `MorphSerializedWire`, `MorphNatWireRoundtrip` |
| **Algebra / ordered rings (`ℤ`, `ℝ`)** | Supported (`ring`, `nlinarith`, `positivity`) | Supported (`\|e\|` token-safe abs, unambiguous products) | Experimental controlled subset | Reverse decompilation + kernel replay (hazards until replayed) | `MorphRuntime`, `MorphMetatheory`, `MorphJustification` |
| **Dependent types (`Nat`/`Fin`/`Pi`, `Σ`, subtype)** | **Unsupported** | **Unsupported** | **Unsupported** | Closed `Nat`/`Fin`/`Pi` wire cert; opt-in structured replay for `Σ`/subtype | `MorphDependentCore`, `MorphDependentExtension` (formal model only for `Σ`/subtype) |
| **Linear algebra (`Matrix`, `LinearMap`, tensors)** | **Unsupported** (except `2×2` `MorphMatrixCert` core) | **Unsupported** | **Unsupported** | Typed reverse decoding + opt-in replay (hazards until replayed) | `MorphMatrixCert` (`2×2` exact certs only) |
| **Topology (`Set`, `IsOpen`, `IsClosed`, `Filter.Tendsto`) & `List`/pairs** | **Unsupported** | **Unsupported** | **Unsupported** | Opt-in structured replay only (flagged outside semantic model) | **Unsupported** |

---

## Documentation Index

- **Benchmarks & Audit Trails**:
  - [Round 7 Replay Completion Report (2026-12-18)](docs/BENCHMARK_REPLAY_COMPLETION_20261218.md) — `T01`–`T40` offline same-saved-response replay & independent audit.
  - [Cumulative 40+5 Design & Manifest](benchmarks/cumulative_40_plus_5_design/DESIGN_AND_MANIFEST.md) and [Independent +5 Result Audit](benchmarks/cumulative_40_plus_5_design/independent_plus5_result_audit.json).
  - [Benchmark Continuity Audit](docs/BENCHMARK_CONTINUITY_AUDIT.md), [Benchmark Validity Contract](docs/BENCHMARK_VALIDITY_CONTRACT.md), and [Benchmarks & Historical Ablations](docs/BENCHMARKS.md).
- **Language & Trust Boundary**:
  - [Supported Fragment & Trust Boundary](docs/SUPPORTED_FRAGMENT.md) and [Source Language Specification](docs/MORPH_SOURCE_SPEC.md).
- **Theory, Architecture & Formal Proofs**:
  - [Mathematical Foundations & Exhaustive 467-Declaration Index](docs/MATHEMATICAL_FOUNDATIONS.md), [Theoretical Foundations](docs/THEORETICAL_FOUNDATIONS.md), and [Architecture](docs/ARCHITECTURE.md).
  - [Formal Verification & Theorem Inventory](docs/FORMAL_VERIFICATION.md), [Proof & Gap Ledger](docs/FORMAL_PROOF_AND_GAP_LEDGER.md), [Documentation Audit (2026-12-19)](docs/DOCUMENTATION_AUDIT_20261219.md), and [Axiom Audit (2026-12-19 Symbolic Roundtrip & Nat)](docs/AXIOM_AUDIT_20261219_symbolic_roundtrip_nat.md).
- **Getting Started & Releases**:
  - [Installation](docs/installation.md), [Quick Start](docs/quickstart.md), [Reproducibility](docs/reproducibility.md), [Release Notes](docs/RELEASE_NOTES.md), and [Changelog](CHANGELOG.md).

---

## Evaluation & Tooling Disclosure

- **Kernel-checked authority**: External AI coding tools were used during
  software engineering, formal proof authoring, and documentation drafting. They
  are never proof authorities: every accepted Lean declaration is independently
  verified by the Lean 4 kernel (`scripts/audit_axioms.py`, `467/467` top-level
  `theorem` declarations, axioms `⊆ {propext, Classical.choice, Quot.sound}`).
- **Local-only evaluation**: All model-assisted benchmark runs use locally
  installed Ollama models on loopback (`127.0.0.1`) with pinned SHA-256 digests,
  frozen manifests, and fail-closed verification gates. Offline compiler replay
  is strictly separated from fresh end-to-end generation.
