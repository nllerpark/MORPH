# MORPH Development Model Provenance

**Status**: binding record per the Round 7 author addendum (Local LLM Development
Provenance). Machine-readable source of truth: `benchmarks/development_models.json`.

MORPH's development process is itself a research artifact. This record documents
which language models *developed* MORPH in each round — distinct from the small
models that MORPH *evaluates* (`docs/MODEL_PROVENANCE.md`).

## 1. The two model roles, kept strictly separate

| Role | Models | Relationship to benchmarks |
|---|---|---|
| **Development agent models** | AGY-assisted sessions (Rounds 1–5), locally hosted Qwen (Round 6 onward) | Produce the compiler. **Never** a substitute for the small-model reference suite. |
| **Benchmark inference models** | `llama3.1:8b`, `qwen3.5:9b`, `qwen3.5:4b` (reference suite) | Evaluated by MORPH. The 35B-class development model may appear only as a labeled *supplementary* subject, never replacing the reference suite. |

## 2. Research hypothesis (and its explicit limits)

The hypothesis under investigation is that **local language models can participate
in developing reusable mathematical compiler infrastructure that subsequently
improves the formal mathematical capabilities of local language models, without
changing those models' weights**.

This is **not** a claim of autonomous recursive self-improvement. In every round:

- **Human mathematical direction is explicit**: the author sets the round
  objectives, obligations, and acceptance criteria; development models implement
  and test under that direction.
- **Independent Lean verification is explicit**: every mathematical claim is
  checked by the Lean 4 kernel (`#print axioms` audits, regression suite, kernel
  verification of generated proofs). No development model's self-assessment is
  accepted as evidence.

## 3. Per-round development records

### Rounds 1–5 — AGY-assisted development (pre-local)

- **Development model**: AGY-assisted sessions, per the author's Round 7 addendum.
  These were **not** locally hosted Qwen sessions, and the repository does not
  independently record the exact model identity, digest, quantization, or backend
  for those sessions. **No retroactive claim is made** that Rounds 1–5 were
  developed exclusively with local models.
- **Consolidated history**: Rounds 1–5 were consolidated into a single commit
  `6f40590` ("Consolidate MORPH Rounds 1–5: certified bidirectional mathematical
  compilation"); the individual per-round development commits were not preserved
  separately.
- **Compiler improvements (consolidated)**: bidirectional Python/TeX/discourse →
  Lean 4 compilation with a shared scoped typed proof IR; certified semantic
  certification of statements; reverse compilation from verified Lean
  declarations to human-readable exposition; Round 3 controlled multi-model
  experiments; Round 4 certified tree transformations, attribute grammar, and
  Lambek/DRT discourse layer; Round 5 dependent-type and deeper-tactic work
  (see `PROGRESS.md`).
- **Verification status at consolidation**: recorded in `PROOF_LEDGER.md`,
  `docs/RELEASE_VERIFICATION.md`, and the Round 4/5 verdict documents.

### Round 6 — first locally hosted Qwen development

- **Development model**: locally hosted `qwen4:35b-a3b-nvfp4` (Ollama, `mlx`
  runner; NVFP4 quantization; effective context measured at 131,072 during Round
  6; the tag suggests 35B-total/3B-active but the active count was not
  independently measured). This same tag was also the Round 6 pilot's
  supplementary benchmark subject; that dual role is disclosed, and its pilot
  results are labeled supplementary, never reference-suite results.
  The tag is **no longer installed**; Round 6 numbers are historical.
- **Commits**: `f0ee844` (M1: justification-preserving round-trip, closes
  OB-R5-02), `cee7cc2` (M2: MorphJustification metatheory — kernel-checked SOS
  chain soundness), `debb9cd` (docs: baseline audit, trust-boundary map,
  obligations, counterexamples), `83e0674` (M3: local-model pilot results,
  verification record, final verdict).
- **Compiler improvements**: justification-preserving round-trip
  (Lean → discourse → Lean with kernel-verified justification chains),
  MorphJustification metatheory with kernel-checked sum-of-squares chain
  soundness, local-model pilot harness.
- **Verification status**: 17 Lean metatheory modules, 36 Lean build jobs,
  89/89 regression tests, 10/10 kernel-verified round trips, zero unauthorized
  axioms (as reported for the `83e0674` baseline; raw records preserved under
  `benchmarks/results/round06/` and `research/`).

### Round 7 — locally hosted Qwen development (completed — frozen baseline)

- **Development model**: locally hosted `qwen4:35b-a3b-mlx-bf16`, the resident
  development instance serving the active agent session.
  - Manifest digest `sha256:f422421aa3b815e142b27ff46c8645093f197b3299d8c02d7260b3738da8b35c`;
    config digest `sha256:4f0ea8aabd8f412bb6077c3115b5f46e2e195b25b6047f7ed2327b1611792ad4`.
  - Architecture `qwen4_moe`; 56.8B total parameters per `ollama show` (the tag
    says 35b-a3b; **active count not independently measured**); BF16 precision;
    113 GB on disk; resident ~144 GB at 100% GPU under the `mlx` runner;
    configured context window 1,048,576 (`ollama ps`; effective context must be
    re-inspected at experiment runtime per the Round 6 lesson).
  - Inference: **local** (Ollama on this host), not cloud.
- **Agent interface**: agentic coding CLI session (shell, file editing, Lean
  toolchain, `astop` observation layer per `AGENTS.md`).
- **Hardware**: Apple M3 Ultra, 274,877,906,944 bytes (256 GiB) unified memory,
  macOS 27.2.1 arm64 (measured 2026-12-08; see `benchmarks/models.json` host
  block).
- **Commits**: `1527c98` (M0: permanent small-model benchmark policy and
  infrastructure), `cdd3647` (M0b: frozen statement reference, baseline runner,
  preflight), `90f5979` (M0c: harness fixes, qwen3.5 load-blocker record,
  crashed-pilot evidence), `ce61932` (M0d: qwen3.5 same-tag re-pull provenance,
  chain launcher), `5093f7e` (development-model provenance records), `14c4a76`
  (execution-state snapshot), `5a06b51` (frozen pilot 120/120, gate passed),
  `1cb5dcf` (tables/charts regenerated), `869ec68` (frozen full suite
  480/480 cells, gate derived PASSED). The compiler milestones originally
  planned as Round 7 M1–M5 (arithmetic certificate reconstruction, structured
  case analysis/induction, non-scalar certification, Mathlib semantic linker,
  TeX frontend parity) were executed in **Round 8** on top of the frozen
  compiler baseline `1527c98` — see the Round 8 record below.
- **Compiler improvements so far**: benchmark policy suites (A frozen / B
  expanding / C held-out), frozen reference suite v1 + independent statement
  reference, fail-fast baseline harness with independent statement-equivalence
  checking and axiom audits, model-provenance repair infrastructure.
- **Verification status**: **completed** — frozen pilot **120/120 cells**
  (gate passed, `5a06b51`); frozen full suite **480/480 cells** (40 problems ×
  3 reference models × arms A/B/C/E at compiler `1527c98`; gate derived
  **PASSED**, `869ec68`); reports and SVG charts regenerated from
  machine-readable records. Raw results preserved under
  `benchmarks/results/round07/`. Arms D/F were not run (pending implementation
  per the frozen protocol — never silently excluded). The post-hoc oracle-union
  analysis (B∪E = 32/40 for `qwen3.5:9b`) is labeled a descriptive
  post-hoc union, not a routing result.

### Round 8 — locally hosted Qwen development (current)

- **Development model**: same resident locally hosted instance as Round 7 —
  `qwen4:35b-a3b-mlx-bf16` (Ollama, `mlx` runner; BF16; manifest digest
  `sha256:f422421a…8b35c`; config digest `sha256:4f0ea8aa…92ad4`; M3 Ultra
  256 GiB). Development and benchmark roles remain strictly separate: the
  development model is never a benchmark subject.
- **Commits**: `f1a7be3` (M1: arithmetic certificate reconstruction — OB-R6-01
  discharged), `d86605d` (M2: structured case analysis & induction — OB-R6-02
  discharged), `e7d5fb3` (M3: certified exact 2×2 matrix fragment — OB-R4-02
  advanced), `b1321a8` (M4: environment-backed Mathlib semantic linker —
  OB-R6-03 discharged; supersedes orphaned pre-amendment commit `b80e34c`,
  see `benchmarks/results/round08/CORRECTIONS.md`), `8036ec8` (benchmark
  reporting erratum; published to public `main` as `f9b580a`), `d3f024e`
  (publication record), `8b9a1a3` (author & citation metadata correction),
  `ed0795a` (M5a: TeX proof-environment frontend), `8b5f597` (translator
  test-collection fix; suite collection 240 → 243), plus the Round 8
  documentation-consolidation commit (README §3/§4, theorem inventory,
  foundations, ledger, manifest resolution).
- **Compiler improvements**: arithmetic certificate reconstruction (ring
  normal-form chains; integer difference certificates; `MorphArithmetic.lean`
  J4/J5); structured case analysis & genuine `Nat.rec` induction with
  capture-avoiding named substitution; certified exact 2×2 matrix semantics
  (`MorphMatrixCert.lean`); environment-backed Mathlib semantic linker
  (version-keyed 504,733-theorem index); TeX proof-environment frontend (54
  tests); benchmark-reporting erratum (valid Wilson intervals; explicit
  failure on invalid CIs; verified complementarity analysis); author metadata
  correction.
- **Verification status**: `lake build Morphed` **19 modules / 40 jobs**, 0
  errors/warnings; full regression suite **243/243 OK**; report consistency
  check **42/42**; obligations discharged OB-R6-01 / OB-R6-02 / OB-R6-03;
  OB-R4-02 advanced (exact 2×2 matrix instance). Consolidated `v0.7.0`
  candidate prepared — **unpublished pending explicit author authorization**.

## 4. Prompts, receipts, and what is not preserved

- **Execution receipts preserved**: `astop` job logs
  (`benchmarks/results/round07/baseline/chain_job.log`, `pilot_job.log`,
  `repull_job.log`), raw model responses, kernel logs, gate records, and
  provenance JSON under `benchmarks/results/`.
- **Round direction documents**: the Round 7 benchmark policy and round
  instructions are author-supplied; the benchmark policy is preserved in the
  repository (`benchmarks/README.md`, `benchmarks/protocol.md`).
- **Sanitized development prompts**: per-round development prompts are *not*
  preserved as repository artifacts for Rounds 1–6. Round 7 onward, sanitized
  development prompts and execution receipts will be preserved where available.
- **Never committed**: model weights, credentials, or unrelated private
  research.

## 5. Maintenance rule

Every future commit that changes compiler behavior must update
`benchmarks/development_models.json` with the development model identity,
commits, and verification status, keeping this document and the machine-readable
record in sync.
