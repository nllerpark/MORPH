# MORPH Benchmark History (Rounds 1–7)

**Status**: historical record recovered from the actual experimental artifacts
(Round 7). Numeric tables live in the auto-generated `docs/SMALL_MODEL_RESULTS.md`;
this document records what each round asked, which models were subjects, what
the arms actually did, and what changed between rounds. Raw artifacts are indexed
machine-readably by `benchmarks/results/round*/manifest.json`.

**Comparability rule**: numbers from different rounds are comparable only within
an arm comparison in the *same* round (same model, same problem set, same
controls). Cross-round longitudinal comparison requires the frozen suite
(`benchmarks/frozen/reference_suite_v1.json`) and is valid only when model,
quantization, set, and controls are identical.

---

## Round 1

No model-inference benchmarks. Compiler construction, Lean metatheory, and the
frozen baseline. Recorded here only so the history is complete.

## Round 2 — first blind MORPH-vs-direct experiment

- **Artifact**: `benchmarks/llm_blind_benchmark.py` → `benchmarks/llm_blind_results.json`.
- **Subject**: `llama3.1:8b` (only model used).
- **Set**: 8 elementary problems (blind set).
- **Controls**: temperature 0.1, `num_predict=512`, max 2 repair turns,
  **no seed pinning** (sampling not fully deterministic — disclosed).
- **Arms**: MORPH-mediated compilation vs direct Lean (Mathlib workspace).
- **Outcome**: MORPH verified 4/8 after repair (1/8 first pass), all 4
  statement-preserving; direct Lean 0/8. MORPH runtime 37.1 s vs 126.6 s direct.
- **Limitations**: N=8; no seed; no statement-certificate machinery yet for the
  direct arm.

## Round 3 — first paired, seed-controlled experiment

- **Artifact**: `benchmarks/controlled_experiment.py` → `benchmarks/controlled_experiment_results.json`.
- **Subjects**: `llama3.1:8b`, `qwen3.5:9b`.
- **Set**: `THEOREMS_40` — 40 general theorems (families: polynomial identities,
  real/integer/rational arithmetic, quantifiers, logic, exact certificates);
  15 carry historical `held_out` labels.
- **Controls**: temperature 0.1, seed 42, `num_predict=384`, max 1 repair.
- **Arms**: A direct Lean; B MORPH Python (full Round 3 spec); C assisted Lean
  (per-problem retrieval hint, no hidden reference proofs).
- **Outcome** (see generated tables): MORPH beat direct on both models
  (qwen 26/40 vs 5/40, McNemar p = 4.9e-5; llama 14/40 vs 1/40, p = 0.000977);
  assisted Lean was worst on qwen (3/40). Verified MORPH theorems: 100%
  statement-certified.
- **Significance**: first evidence that the compiler, not the model, carries the
  verification burden.

## Round 4 — fresh held-out set, 7 arms, certification-necessity diagnostic

- **Artifacts**: `benchmarks/round4_experiment.py` → `round4_experiment_results.json`;
  deterministic ablation `round4_ablation_results.json`; report
  `docs/ROUND4_EXPERIMENTAL_RESULTS.md`.
- **Subjects**: `qwen3.5:9b` (`think:false`), `llama3.1:8b`.
- **Set**: H01–H20, 20 **fresh** held-out theorems (distinct from Round 3's 40;
  zero reference proofs exposed; randomized evaluation order).
- **Controls**: temperature 0.1, seed 42, `num_predict=320`, max 1 repair.
- **Arms**: A direct; B assisted (+ per-theorem Mathlib tactic hint oracle);
  C MORPH R3 full-spec Python; D MORPH R4 compact Python (PRISM-compressed);
  E MORPH R4 controlled discourse (Lambek+DRT); F MORPH R4 unoptimized Python;
  G MORPH **uncertified** (diagnostic: statement preservation + certificate
  validation disabled).
- **Outcome**: best certified arm = E discourse (qwen 12/20, −66.1% input tokens
  vs C). Arm G quantified the silent-drift mode: 4/8 of its "passing" proofs
  (50%) proved a drifted statement — the empirical justification for mandatory
  certification. Arm D vs C: prompt compression alone reduced Python accuracy
  (examples matter); grammar alignment mattered more than token count.
- **Status of H01–H20**: historically **consumed** — they informed Round 4
  development decisions and cannot be reused as an independent Suite C set.

## Round 5 — deterministic benchmark + separated narrative baseline

- **Artifacts**: `benchmarks/round5_benchmark.py` → `round5_benchmark_results.json`;
  ablation `round5_ablation_results.json`; report `docs/ROUND5_EXPERIMENTAL_RESULTS.md`.
- **Arms A–E**: deterministic reverse/exposition pipeline, **zero LLM**
  (104 declarations across 4 tiers; 102 clean-axiom; 93/102 fully decoded;
  8/10 targeted round-trips verified).
- **Arm F** (optional, strictly separated): `qwen3.5:9b` free-form LaTeX
  narrative explanation of 12 verified declarations (temp 0.1, seed 42,
  `num_predict=240`, timeout 45 s). **0/12 certified**; omitted classical-axiom
  warnings on 3/12.
- **Significance**: LLM narrative exposition ≠ certified derivation; the two are
  reported under separate labels and never mixed.

## Round 6 — local-model self-hosting pilot

- **Artifacts**: `benchmarks/round6_local_model_pilot.py` →
  `round6_local_model_pilot_results.json`; raw model outputs + Lean error logs
  (52 files) `benchmarks/round6_pilot_artifacts/`; report
  `docs/ROUND6_LOCAL_MODEL_EXPERIMENT.md`; separate frozen round-trip check
  `round6_roundtrip_verification.py` → `round6_roundtrip_results.json` (10/10,
  `all_verified: true`).
- **Subject**: `qwen4:35b-a3b-nvfp4` (Ollama, `mlx` runner). Effective context
  **131,072** measured via `/api/ps` at run time (the advertised larger window
  was not assumed); ~52.7 GB VRAM resident; no other large model loaded.
- **Set**: 10-problem pilot subset of `THEOREMS_40`
  (T01, T05, T08, T12, T14, T19, T25, T30, T35, T39).
- **Controls**: temperature 0.1, seed 42, `num_predict=384`, max 1 repair,
  `think:false` (retry once without the knob if the renderer rejects it),
  request timeout 120 s, compile timeout 45 s. No hidden reference proofs.
- **Leak guard**: every generated prompt asserted free of `FORBIDDEN_PROMPT_LEAKS`
  (Mathlib, tactic names, `:= by`, `#print axioms`, `MorphRuntime`). The full
  Round 3 spec **fails** this guard (an architecture-level "Mathlib" mention
  added during Round 5 consolidation), so the pilot used the Round 4 compact
  Python spec and compact discourse spec — both leak-clean.
- **Telemetry**: `astop` job `MORPH_R6_PILOT`; wall-clock values include
  contention from an unrelated concurrent GPU job (79–88% busy) — disclosed;
  correctness metrics unaffected. Driver max RSS ≈ 84 MB; per-Lean-subprocess
  memory not measured (disclosed limitation).

### Round 6 arm definitions (exact, from the pilot script)

**Arm A — Direct Lean.**
- System: *"Write a complete, verified Lean 4 theorem and proof. Do NOT use
  `sorry`, `admit`, or custom `axiom` declarations. Output ONLY a ```lean ... ```
  code block."*
- User: *"Prove in Lean 4 ({title}):\n$${tex_statement}$$"*
- Transformation: none (raw Lean). Extraction: first ```lean block.
- Verification: `lake env lean --stdin` in the Mathlib workspace (45 s timeout)
  with `#print axioms <name>` appended; clean iff an axiom report was found, no
  forbidden source tokens (`sorry`/`admit`/custom `axiom`), and axioms ⊆
  {`propext`, `Classical.choice`, `Quot.sound`}.
- Repair budget: 1. Feedback: assistant raw output + *"Lean 4 rejected your
  proof ({category}):\n{error}\nReturn ONLY the fixed ```lean ... ``` block."*
- Certification: **no statement certificate is possible** (the model states its
  own theorem), so `certified_statement` is False by construction — disclosed,
  not hidden.
- Result: 2/10 first pass, 5/10 verified; failures: syntax ×3, `axiom_or_sorry`
  ×2 (two attempts degenerated to `sorry`/axiom usage — caught, never counted).

**Arm B — MORPH Python (compact spec).**
- System: *"You are a mathematician writing proofs in MORPH's Python subset.
  Follow the specification strictly. Output ONLY a ```python ... ``` code
  block."* + `COMPACT_MORPH_SPEC` (832 chars, PRISM-compressed, leak-clean:
  types Nat/Int/Rat/Real/Complex/Bool/Prop/Set[T]/Mat2[T]; proof API
  `assume`/`have`/`certify`/`case_split`/`induction`; rules: no imports, no
  floats, no loops, no extra assumptions, no sorry).
- User: *"Prove the following theorem in MORPH Python ({title}):\n$${tex}$$\n
  Define `def {id}_thm(...) -> Prop:` matching the exact statement."*
- Transformation: `MorphCompiler(profile="lean-mathlib").compile_and_verify(
  proof_source=<python>, proof_frontend="python", statement_source=<tex>,
  statement_frontend="tex", verify=True)` — MORPH forward lowering to Lean,
  then kernel.
- Verification/certification: PROVED + `trust_stages.semantically_certified` +
  independent kernel-checked statement equivalence between the frozen TeX
  statement and the generated Lean statement (`statement_check.equivalence_certified`).
- Failure taxonomy: `syntax_error` / `statement_mismatch` / `missing_obligation`
  / `tactic_or_type_failure` (from MORPH diagnostic codes).
- Repair budget: 1. Feedback: MORPH's own translated diagnostics
  (`format_human_explanation` with `local_repair_requests`, raw Lean messages
  stripped): *"Fix ONLY the reported issue and return ONLY a ```python ... ```
  code block."*
- Result: 2/10 first pass, 6/10 verified, 6/6 verified theorems
  statement-certified; 2 statement-drift attempts caught live (T19, T25).

**Arm C — MORPH controlled discourse (Lambek+DRT).**
- System: *"You are a mathematician writing controlled mathematical discourse."*
  + `COMPACT_DISCOURSE_SPEC` (exact line grammar: `Theorem`/`Let`/`Assume`/
  `Goal`/`Therefore`/`Since`/`Certify`/`QED`; no Lean syntax, no sorry).
- User: *"Prove the following theorem in controlled mathematical discourse
  ({title}):\n$${tex}$$\nUse the exact line grammar from the spec. Never add
  extra assumptions."*
- Transformation/verification/repair: identical to Arm B with
  `proof_frontend="discourse"` and ```discourse blocks.
- Result: 4/10 first pass (best of any arm), 5/10 verified, 5/5 certified.

**Arm D — deterministic reverse interpretation (zero LLM).**
- Input: every kernel-verified Lean source produced by arms A/B/C (27
  declarations). No model inference.
- Transformation: `MorphReverseCompiler.decompile_lean_file(level="exposition",
  roundtrip=False)` — extraction, proof-term decompilation, semantic decoding,
  discourse generation, independent re-parse De Bruijn statement-hash check,
  PRISM exposition audit. **No** forward recompilation.
- Reported: clean axioms, opaque terms, derivation certification, justification
  completeness, status lattice values.
- Result: 27/27 clean axioms, 0 opaque terms; 22 `EXPOSITION_SEMANTICALLY_CERTIFIED`,
  2 `CONTROLLED_DISCOURSE_GENERATED`, 1 `PARTIAL_EXPOSITION`; 13
  `derivation_certified`; 10/27 complete explicit justifications — the rest
  recorded honest `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` notes (obligation
  OB-R6-01: ring-family certificates lacked discourse syntax).

**Arm E — deterministic true round-trip (zero LLM).**
- Input: the 6 arm-B kernel-verified theorems.
- Transformation: `decompile_lean_file(level="exposition", roundtrip=True)` —
  steps of Arm D **plus** step 7: the generated controlled discourse is
  recompiled through the forward MORPH pipeline and re-verified by the Lean
  kernel. `ROUND_TRIP_VERIFIED` requires PROVED + semantic certification on the
  recompilation.
- Result: 6/6 `ROUND_TRIP_VERIFIED`; 4/6 with full explicit justification
  chains; 2/6 (T01/T05 ring identities) passed as kernel-checked **alternative
  derivations** with the OB-R6-01 obligation recorded — statement
  re-establishment and derivation fidelity reported independently.

### Round 6 interpretation (bounded)

At N=10 the direct-vs-MORPH raw gap narrowed relative to the 8B–9B rounds and
confidence intervals overlap; **no statistical superiority claim is made**.
Integrity catches (statement drift, `sorry`/axiom attempts) worked as designed.
The subject model is no longer installed, so these numbers are historical and
unreproducible on this machine without a re-pull.

## Round 7 — permanent benchmark policy + infrastructure (in progress)

- **2026-12-08**: Permanent Small-Model Benchmark Policy adopted. Benchmark
  infrastructure established: `benchmarks/models.json` (digest-level provenance),
  `benchmarks/protocol.md` (binding protocol), `benchmarks/frozen/reference_suite_v1.json`
  (Suite A v1: 40 problems, 6 arms, exact prompts/controls/criteria),
  `benchmarks/results/round02..round07/manifest.json` (artifact indices),
  `benchmarks/scripts/report_benchmarks.py` (generated numbers/charts/README
  section + drift detection: 42/42 historical claims reproduce from raw rows),
  `docs/{MODEL_PROVENANCE,BENCHMARK_HISTORY,BENCHMARK_METHODOLOGY,SMALL_MODEL_RESULTS}.md`.
- **Model state re-inspected 2026-12-08**: `qwen4:35b-a3b-nvfp4` uninstalled;
  resident subject candidate `qwen4:35b-a3b-mlx-bf16` (56.8B reported, BF16,
  configured window 1,048,576 — effective context to be re-measured at run
  time); reference models `llama3.1:8b` and `qwen3.5:9b` installed; **no 1B–2B
  general-purpose model** (restoration requires an explicit tag choice + pull);
  `qwen3.5:4b` available for the 3B–4B range.
- **Suite-v1 status**: frozen; **no model-inference run executed yet**. Arms
  D (TeX frontend) and F (combined) are pending the Round 7 M5 TeX proof
  frontend and are reported as blockers, not passes.
- Round 7 compiler milestones (M1–M6: arithmetic certificate reconstruction,
  structured case analysis/induction, non-scalar certification, Mathlib semantic
  linker, TeX parity + parser certificate, metatheory/benchmarks) proceed
  separately; their results feed Suite B, and a **fresh** held-out set must be
  constructed before any Suite C claim.

## Comparability ledger

| Comparison | Valid? | Why |
|---|---|---|
| Within-round arm comparisons (Rounds 2–6) | Yes | Same model, set, controls per round |
| Round 3 vs Round 4 | No | Different problem sets (40 vs fresh 20) and budgets (384 vs 320) |
| Round 6 vs Rounds 3–5 | No | Different model + quantization + set (10-problem subset) |
| Round 6 vs Round 7 large-model runs | No | NVFP4 vs BF16; Round 6 model uninstalled |
| Suite-v1 runs across compiler versions | Yes (by construction) | Frozen problems/prompts/controls/criteria; model digests + commit SHA recorded per run |
| Round 4 H01–H20 reused later | No | Historically consumed; Suite C requires a fresh frozen set |
