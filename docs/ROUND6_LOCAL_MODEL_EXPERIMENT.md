# MORPH Round 6 — Local-Model Self-Hosting Experiment (Pilot)

**Epistemic Status**: `EMPIRICAL PILOT` — N=10 pilot-scale measurement on the
actually running local model. Raw results:
`benchmarks/round6_local_model_pilot_results.json`; raw model outputs and Lean
error logs: `benchmarks/round6_pilot_artifacts/` (52 files). No number in this
document is extrapolated beyond the pilot.

---

## 1. Question (mission §8)

Can MORPH be effectively **used** by the currently running local model — and does
MORPH-mediated compilation outperform direct Lean generation for that model?

## 2. Model Identity & Environment (measured, not assumed)

| Item | Measured value |
|---|---|
| Model | `qwen4:35b-a3b-nvfp4` (Ollama, `mlx` runner) |
| **Effective context length** | **131,072 tokens** (inspected via `/api/ps` at run time — *not* the reported one-million-token window; all prompts stayed ≤ ~2.5K tokens, a deliberately conservative budget) |
| VRAM resident during run | ~52.7 GB (single resident model; **no additional large model was loaded concurrently**) |
| Platform | macOS 27.2.1 arm64, Python 3.15.2, Lean 4.36.0 |
| astop telemetry | daemon-supervised job `MORPH_R6_PILOT` (exact PID pinned); samples recorded per arm; an unrelated concurrent job (`arcana-architecture-tests`) shared the GPU (79–88% busy) — **wall-clock values include this contention; correctness metrics do not** |
| Driver memory | max RSS ≈ 84 MB (`ru_maxrss`); per-Lean-subprocess memory not measured (disclosed limitation) |

## 3. Controls

- **N=10** structurally diverse theorems from the Round 3 general set
  (`T01, T05, T08, T12, T14, T19, T25, T30, T35, T39`; families: polynomial
  identities, real inequalities, rational field arithmetic, integer arithmetic,
  quantified propositions, propositional logic, exact certificates; **3 held out**:
  `T05, T12, T39`). No remote benchmark repositories; no benchmark-specific
  proof generation.
- temperature 0.1, seed 42, `num_predict=384`, `max_repairs=1` (identical to
  Rounds 3–4 controls).
- **The model received no hidden reference proofs.** Arm A/B/C prompts contain
  only the theorem statement and (for B/C) the MORPH source spec. Repair turns
  fed back only MORPH's own translated diagnostics.
- **Leak guard**: every generated prompt was asserted free of Lean syntax,
  tactic names, and Mathlib names. Disclosure: the *full* Round 3 spec
  (`MORPH_SOURCE_SPEC.md`) currently fails its own leak guard (an
  architecture-level "Mathlib" mention was added in the Round 5 consolidation),
  so the pilot used the Round 4 **compact** Python spec (832 chars,
  PRISM-compressed, leak-clean) and the compact discourse spec — the established
  Round 4 Arm D/E protocol.
- Arms D and E are **deterministic (zero LLM)**: they interpret kernel-verified
  Lean through the reverse compiler only.

## 4. Measured Results

### Generation arms (kernel-adjudicated)

| Arm | First pass | Verified | Wilson 95% CI | Tokens (in+out) | Repairs | Inference | Compile | Failure categories |
|---|---|---|---|---|---|---|---|---|
| **A** Direct Lean | 2/10 | **5/10 (50.0%)** | [23.7, 76.3] | 5,573 | 10 | 48.9 s | 70.0 s | syntax_error ×3, **axiom_or_sorry ×2** |
| **B** MORPH Python (compact spec) | 2/10 | **6/10 (60.0%)** | [31.3, 83.2] | 13,936 | 8 | 41.2 s | **10.8 s** | syntax_error ×2, **statement_mismatch ×2** |
| **C** MORPH Discourse (Lambek+DRT) | **4/10** | 5/10 (50.0%) | [23.7, 76.3] | 10,074 | 10 | 64.9 s | 23.0 s | tactic_or_type_failure ×4, syntax_error ×1 |

**Semantic certification (B/C)**: every verified theorem carried an
independently kernel-checked statement certificate — **B: 6/6 (100%)**,
**C: 5/5 (100%)** `certified_statement=True`.

**Integrity catches observed live**:
- Arm A attempts `T25`/`T35` degenerated to `sorry`/axiom usage — caught by the
  forbidden-axiom audit (`axiom_or_sorry`), never counted as success.
- Arm B attempts `T19`/`T25` drifted from the target statement — caught by the
  statement-preservation certificate (`statement_mismatch`), the exact silent-drift
  mode Round 4 Arm G demonstrated (4/8 uncertified slips).

### Arm D — deterministic reverse interpretation (zero LLM)

All 27 declarations extracted from kernel-verified arm sources:
**27/27 clean axioms**, 0 opaque terms; 22 reached
`EXPOSITION_SEMANTICALLY_CERTIFIED`, 2 `CONTROLLED_DISCOURSE_GENERATED`,
1 `PARTIAL_EXPOSITION`; 13 `derivation_certified`; 10/27 carried
**complete explicit justifications** (the rest recorded honest derivation notes —
ring-family certificates, obligation OB-R6-01). No model-generated proof was
ever presented as more than it is.

### Arm E — deterministic true round-trip of arm-B theorems

**6/6 `ROUND_TRIP_VERIFIED`** (`T01, T05, T08, T14, T35, T39`):
`Lean → Semantic IR → controlled discourse → forward MORPH → Lean kernel`
re-established every arm-B proposition. 4/6 with full explicit justification
chains (T08 AM-GM via `By theorem sq_nonneg`, T14 field cancellation via
`Since hb`, T35/T39 via `Certify`); 2/6 (T01/T05, ring identities) passed as
kernel-checked **alternative derivations** with
`DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` recorded (OB-R6-01) — statement
re-establishment and derivation fidelity reported independently.

### Totals

Pilot wall time 335.5 s end-to-end (all arms, all theorems, all verification).

## 5. Interpretation (bounded by pilot scale)

1. **Self-hosting is viable at pilot scale**: the local model wrote valid MORPH
   Python and controlled discourse **from spec alone** (zero Lean training in the
   prompts), achieving 60%/50% kernel-verified rates with 100% statement
   certification, and its verified output round-trips bidirectionally at 6/6.
2. **Honest disclosure — the raw-verification gap narrowed**: `qwen4:35b`
   reaches 50% direct Lean on this elementary fragment set, versus 12.5–30%
   for the 8B–9B models in Rounds 3–4. N=10 CIs overlap heavily
   ([23.7, 76.3] vs [31.3, 83.2]); **no statistical claim of MORPH superiority
   on raw pass rate is made at this scale**. MORPH's measured advantages here are
   the properties direct Lean cannot provide: certified statement preservation
   (6/6), drift catches (2), sorry catches (2), 6.5× faster compilation
   (10.8 s vs 70.0 s), and the E-direction capability (6/6 round-trip).
3. **Failure taxonomy is stable**: discourse failures concentrate in
   tactic-level obligations (4/5) — the source DSL keeps statement-level errors
   out (only 1 syntax error), consistent with Rounds 3–4.
4. **Context-budget discipline**: the reported 1M-token window was treated as
   unsupported; the inspected effective configuration (131,072) and ≤ ~2.5K-token
   prompts leave a large safety margin.

## 6. What this pilot does NOT establish

- No significance claims (N=10; held-out subset n=3).
- No human-comprehension claims (OB-R5-05 open).
- No full bidirectional *development loop* (iterative reverse-feedback-driven
  revision beyond the recorded repair turns) — arm E measures one-pass
  round-trip certification, not multi-round collaborative development.
- Arms D/E inherit the reverse compiler's fragment boundaries (OB-R5-01/03/04);
  opaque terms were honestly zero on this fragment but not guaranteed in general.
- Scale-up (N≥40, multi-model, held-out splits) is deferred to a future round
  per the mission's "small pilots before expanding" instruction.