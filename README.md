# MORPH

**Bidirectional Certified Mathematical Language Infrastructure**

A mathematically grounded, model-independent infrastructure for compiling human mathematical representations (Python, TeX, and controlled mathematical discourse) into formally verifiable Lean 4 proofs and deterministically decompiling verified Lean 4 declarations into human-readable mathematical exposition (controlled discourse, LaTeX, and Markdown).

**Author**: Park Junhu  
**Development Status**: Private research milestone `v0.6.0` (Rounds 1–6 consolidated; active research software, not production-ready; licensing undecided).

---

## 1. Research Motivation

Formal proof assistants such as Lean 4 and Mathlib provide machine-checked certainty, yet create a steep bidirectional language barrier:

- **Forward barrier**: Ordinary local LLMs and human mathematicians are fluent in mathematical notation, Python, and TeX, but struggle with Lean 4 syntax, Mathlib declaration names, typeclass synthesis, coercions, and tactic choreography.
- **Reverse barrier**: Once a theorem is formalized and verified in Lean 4, mathematicians who do not read Lean cannot easily inspect its assumptions, dependencies, axioms, or reconstructed proof without learning proof-assistant syntax.

MORPH addresses both directions through a shared, certified semantic intermediate representation:

- **Forward compilation** transfers target-language administrative complexity (`adminCost`) into deterministic compiler passes while leaving mathematical proof verification entirely to Lean 4's kernel.
- **Reverse compilation** extracts actual elaborated `Lean.Expr` types, compiled proof terms, dependencies, and axioms directly from `Lean.Environment` — with **zero LLM inference** — to generate traceable mathematical discourse and TeX exposition.

MORPH does **not** replace the Lean 4 compiler or kernel, is **not** a general-purpose automatic theorem prover, and does **not** claim unrestricted mathematical translation.

---

## 2. Bidirectional Architecture

```mermaid
flowchart TB
    H["Human Mathematics<br/>(Python / TeX / Controlled Discourse)"]
    L["Mathematical Linguistics<br/>(Lambek Calculus · Montague Semantics · DRT)"]
    S["Common Mathematical Semantics<br/>(Shared AST · De Bruijn Transducers · Attribute Constraints)"]
    IR["Scoped Typed Proof IR<br/>(SSA Values · Lexical Case/Induction Scopes · Obligations)"]
    T["Certified Transformations<br/>(Translation Certificates · DAG Sharing · Context-Pressure Scheduling · Exposition Compression)"]
    LN["Lean 4 / Mathlib<br/>(Lean.Environment · ConstantInfo · Lean.Expr)"]
    K["Existing Lean 4 Compiler & Kernel<br/>(Elaboration · Type Checking · Axiom Audit)"]

    H <--> L
    L <--> S
    S <--> IR
    IR <--> T
    T <--> LN
    LN <--> K
```

- **Shared semantic core**: Forward and reverse pipelines share `src/morph/ast_nodes.py`, `src/morph/types.py`, `src/morph/ir.py`, `src/morph/semantics/tree_transducer.py`, and `src/morph/linguistics/`.
- **Single source of truth**: Every forward-compiled theorem is checked by the existing Lean 4 kernel (`#print axioms` clean); every reverse-compiled exposition extracts actual elaborated `Lean.Expr` trees from `Lean.Environment` rather than relying on fragile regex parsing of pretty-printed Lean strings.

---

## 3. Mathematical Foundations

MORPH's metatheory is formalized across **17 machine-checked Lean 4 modules** (36 Lake build jobs, 0 errors/warnings, zero `sorry`/`admit`/`sorryAx`/custom axioms):

- **Justification-preserving round-trip (Round 6)**: `MorphJustification.lean` — emitted SOS-chain soundness (J1), kernel-discharged chain premises (J2), and the kernel-checked counterexample proving the structural fragment gate necessary (J3)
- **Curry–Howard & Curry–Howard–Lambek correspondence**: `MorphLambek.lean`, `MorphProofDecompilation.lean`
- **Noncommutative Lambek calculus & Montague compositional semantics**: `MorphLambek.lean`, `MorphSemanticGeneration.lean`
- **Discourse Representation Theory (`D = (U, C, H, B, E, O)`) & scope discharge**: `MorphDiscourse.lean`
- **Attribute grammars & partial-vs-totalized operation soundness**: `MorphDiscourse.lean`
- **Binding-aware De Bruijn tree transformations**: `MorphDiscourse.lean`
- **Certified translation validation (non-circular independent semantics)**: `MorphCertValidator.lean`
- **Scoped proof dependency scheduling invariance**: `MorphScheduling.lean`
- **Information sufficiency (PRISM specialization), compression bounds & MDL**: `MorphInformation.lean`, `MorphBidirectional.lean`
- **Vector proof representation complexity `(mathCost, adminCost)` & DAG sharing**: `MorphRepComplexity.lean`, `MorphExpositionCompression.lean`
- **Certified bidirectional representation & information-loss impossibility**: `MorphReverseSemantics.lean`, `MorphBidirectional.lean`

See [docs/THEOREM_INVENTORY.md](docs/THEOREM_INVENTORY.md) and [docs/MATHEMATICAL_FOUNDATIONS.md](docs/MATHEMATICAL_FOUNDATIONS.md) for exact statements, axioms, and the explicit boundary between abstract Lean models and the executable Python compiler.

---

## 4. Implemented Capabilities

### Forward Compilation (`Python / TeX / Controlled Discourse → Lean 4`)
- Three frontends (Python proof subset, TeX theorem statements, and Lambek+DRT controlled mathematical discourse) lowering to a single SSA-style scoped Typed Proof IR.
- Live environment-backed Mathlib theorem linker (`lean-core` and `lean-mathlib` dual profiles).
- Certified translation validation emitting kernel-checked `_cert_valid` + `_sem_equiv` proofs (`MorphCertValidator.lean`) and independent `P_oracle ↔ Q_emitted` Lean theorems.
- Attribute grammar checking partial division (`DIVISION_NONZERO_OBLIGATION`), `Nat` subtraction hazards, matrix/operator domains, and quantifier scope ambiguity (`QUANTIFIER_SCOPE_AMBIGUITY`).
- Scoped common subproof DAG sharing and context-pressure-aware scheduling.

### Reverse Compilation & Exposition (`Lean 4 / Mathlib → Discourse / TeX / Markdown`, Zero LLM)
- Direct `Lean.Environment` / `ConstantInfo` / `Lean.Expr` / `Lean.collectAxioms` extraction for human-written `.lean` files, compiled Mathlib `.olean` modules, and project modules.
- Partial reverse mathematical semantics (`D_Lean`) preserving typeclass assumptions (`Semiring`, `LinearOrder`, `FiniteDimensional`, etc.), semantic hazards (`NAT_TRUNCATED_SUBTRACTION`, `LEAN_TOTALIZED_FIELD_DIVISION`, `CLASSICAL_CHOICE_AXIOM`), and explicit opaque terms (never silently approximated).
- Curry–Howard proof-term decompiler (`And`, `Or.elim`, `Exists.intro` witnesses, `Classical.byCases`, `Nat.rec`, `Eq.refl`/`Eq.trans`) + mathematical tactic-certificate reconstruction explicitly tagged with `ReconstructionKind`.
- **Explicit-justification round-trip chains (Round 6)**: reconstructed SOS/AM-GM and field-cancellation certificates are emitted as kernel-checkable controlled discourse (`By theorem sq_nonneg(a - b) / Have / Since …`); unjustified closings are never emitted — incomplete derivations produce explicit notes and recorded ledger obligations.
- Six exposition levels: Level 1 (`statement`), Level 2 (`dependency`), Level 3 (`structured-proof`), Level 4 (`exposition`, compressed), Level 5 (`audit`), and Level 6 (`document`, project-level dependency-ordered exposition).
- Traceable provenance manifests (`% MORPH_SYNC_MANIFEST`) and stale-document change classification (`morph sync`, `morph audit-exposition`).

---

## 5. Toolchain Requirements & Installation

- **Python**: Python 3.11+ (tested on Python `3.14.2`, standard library only — zero external Python packages required for deterministic operation).
- **Lean 4**: Installed via `elan` / `lake` (standalone `lean-core` tested on Lean `v4.36.0`).
- **Mathlib (optional, for `lean-mathlib` profile)**: Prebuilt local Mathlib workspace (tested on Lean `v4.35.0-rc2` with prebuilt Mathlib commit `06535612`, configured via `MORPH_MATHLIB_DIR` or automatic workspace discovery without rebuilding Mathlib).
- **LaTeX (optional, for compiling generated `.tex` to PDF)**: `pdflatex` / `xelatex` (TeX Live).
- **Ollama (optional, strictly for LLM benchmarks)**: Local Ollama server (`127.0.0.1:11434`). Deterministic forward and reverse compilation requires **zero** LLM inference.

```bash
# Build all 17 Lean 4 metatheory modules
lake build Morphed

# Verify the complete Round 1–6 test suite (89 tests)
python3 -m unittest discover -s tests -p 'test_*.py' -v

# Check CLI help
./morph --help
```

See [docs/installation.md](docs/installation.md) and [docs/quickstart.md](docs/quickstart.md) for detailed configuration.

---

## 6. Quick-Start Examples

All runnable examples live under [examples/](examples/) and are verified against the live CLI.

### Forward Compilation (Python → Verified Lean 4)
```bash
./morph verify examples/forward/am_gm_python.py --statement examples/forward/am_gm.tex
```

### Forward Compilation (Controlled Mathematical Discourse → Verified Lean 4)
```bash
./morph verify examples/forward/anaphora_chain.morph
```

### Reverse Compilation (External Human-Written Lean 4 → Mathematical LaTeX, Zero LLM)
```bash
./morph decompile examples/reverse/human_proofs.lean --theorem human_exists_witness --level exposition --format tex
```

### Reverse Compilation Directly from Prebuilt Mathlib
```bash
./morph decompile --profile lean-mathlib --module Mathlib.Algebra.Order.Ring.Basic --theorem sq_nonneg --level audit --format tex
```

### Bidirectional Round-Trip Verification (`Lean → Discourse → Forward MORPH → Lean Kernel`)
```bash
./morph roundtrip examples/bidirectional/linear_chain.lean --theorem chain_bound
```

### Level 6 Project-Level Mathematical Document & Synchronization
```bash
./morph document --file examples/project_exposition/mini_project.lean --root-theorem shifted_transitivity --format tex --out /tmp/mini_project.tex
./morph audit-exposition examples/project_exposition/mini_project_generated.tex
./morph sync examples/project_exposition/mini_project_generated.tex --file examples/project_exposition/mini_project.lean
```

---

## 7. Verification & Trust Model

MORPH enforces strict multi-stage verification and never conflates source verification with exposition correctness:

- **Forward 5-stage trust boundary**: `source_validated` → `ir_validated` → `target_elaborated` → `kernel_verified` (clean axioms, no `sorryAx`) → `semantically_certified` (statement preservation + independent elaborated-type audit + translation certificate).
- **Reverse 12-state status lattice**: Distinguishes `LEAN_KERNEL_VERIFIED`, `STATEMENT_EXTRACTED`, `STATEMENT_SEMANTICALLY_CERTIFIED`, `PROOF_TERM_EXTRACTED`, `DERIVATION_RECONSTRUCTED`, `DERIVATION_CERTIFIED`, `CONTROLLED_DISCOURSE_GENERATED`, `EXPOSITION_SEMANTICALLY_CERTIFIED`, `ROUND_TRIP_VERIFIED`, `PARTIAL_EXPOSITION`, `OPAQUE_THEOREM_REFERENCE`, and `UNSUPPORTED`.
- **Remaining Trusted Computing Base (TCB)**: Lean 4's kernel, character-level surface lexing/parsing (`ast.parse`, TeX tokenizer, discourse tokenizer), and Python orchestration outside `MorphCertValidator.lean`'s mechanized scalar fragment. See [docs/verification_model.md](docs/verification_model.md).

---

## 8. Experimental Results Summary

All raw experimental logs and reproduction scripts are preserved under [benchmarks/](benchmarks/). Full methodology, confidence intervals, resource differences, and caveats are documented in [docs/experimental_results.md](docs/experimental_results.md).

### Forward Compilation (Controlled Local-LLM Experiments)
- **Round 3 (40 theorems, 15 held-out, blind MORPH vs Direct Lean vs Assisted Lean)**:
  - `qwen3.5:9b` (`think: false`): Direct Lean `5/40` (`4/15` held-out), **MORPH Blind `26/40`** (`7/15` held-out, 100% certified), Assisted Lean `3/40` (`0/15` held-out); McNemar MORPH vs Direct $p = 4.9\times 10^{-5}$.
  - `llama3.1:8b`: Direct Lean `1/40` (`1/15` held-out), **MORPH Blind `14/40`** (`2/15` held-out, 100% certified), Assisted Lean `6/40` (`2/15` held-out); McNemar MORPH vs Direct $p = 0.000977$.
- **Round 4 (20 fresh held-out theorems, 7 arms)**:
  - `qwen3.5:9b`: Blind Direct Lean `6/20`, **MORPH R4 Discourse (Lambek+DRT) `12/20`** (`12/12` certified, **-66.1% input tokens** vs R3 full spec), MORPH R3 Full-Spec Python `9/20`, Compact Python `6/20` (**-51.1% input tokens**, illustrating a prompt-compression vs example tradeoff). Assisted Lean with explicit per-theorem tactic hints scored `15/20` (`0/20` certified — unequal oracle resource). Disabling certification (`Arm G`) allowed **4/8 (50%)** passing proofs to silently drift from the target statement.

### Round 6 Verification & Local-Model Self-Hosting Pilot
- **True round-trip re-run: 10/10 verified** against the actual Lean 4 kernel (OB-R5-02 discharged; `elem_07_am_gm_2` and `elem_11_rat_div_cancel` now carry explicit justification chains) — `benchmarks/round6_roundtrip_results.json`.
- **Local-model pilot (`qwen4:35b-a3b-nvfp4`, N=10, zero Lean training in prompts)**: Direct Lean 5/10 (50%); MORPH Python 6/10 (60%, 100% statement-certified); MORPH Discourse 5/10 (50%, 100% certified, best first-pass); deterministic reverse interpretation 27/27 clean-axiom extractions; true round-trip of compiled output **6/6**. Live integrity catches: 2 statement-drift and 2 `sorry` attempts detected, never counted as success. Effective context inspected at 131,072 tokens (the reported 1M window was not assumed) — `docs/ROUND6_LOCAL_MODEL_EXPERIMENT.md`.
- **Honest disclosure**: at pilot scale (N=10) the direct-Lean vs MORPH raw-verification gap narrowed versus 8B–9B models and confidence intervals overlap; no statistical superiority claim is made.

### Reverse Compilation (Round 5 Deterministic Benchmark, Zero LLM)
- **104 diverse verified declarations** across 4 tiers (30 external elementary Lean, 30 Mathlib undergrad, 20 Mathlib advanced Hilbert/norms/PSD/topology, 24 structured + MORPH metatheory):
  - **102/104** extracted cleanly (`102/102` clean axioms and proof terms; 2 Mathlib names absent from imported submodule and honestly reported as `missing`).
  - **93/102 (91.2%)** fully decoded statements into shared Semantic IR; **9/102 (8.8%)** unmodeled constants honestly preserved as `PARTIAL_EXPOSITION` opaque terms.
  - **8/10** targeted declarations passed full Lean-kernel round-trip verification (`ROUND_TRIP_VERIFIED`); remaining **2/10** reached `EXPOSITION_SEMANTICALLY_CERTIFIED`.
  - **Exposition compression (Level 4 vs Level 3)**: derivation steps `341 → 189` (**-44.57%**), TeX size `156.6 KB → 125.3 KB` (**-20.00%**), PRISM deterministic sufficiency score `0.9979` before and after compression.
  - **Adversarial mutation detection**: **19/19 (100%)** reverse-compilation mutation categories detected (in addition to Round 3's **12/12** forward mutation suite).
  - **Separated optional LLM explanation baseline (`qwen3.5:9b`, 12 decls)**: `0/12` certified, omitted classical-axiom warnings on `3/12` declarations (`4,447` tokens).
  - **Human-subject evaluation**: None has been conducted; structural and PRISM metrics do **not** establish measured human comprehension.

---

## 9. Supported Fragments & Current Limitations

- **Supported**: Scalar arithmetic (`Nat`, `Int`, `Rat`, `Real`, `Complex`), exact rational/integer certificates, polynomial identities, linear/quadratic inequalities, first-order logic & quantifiers, scoped case analysis, structural induction on `Nat`, sets, matrices (`Mat2`, `Matrix`), Hilbert/normed spaces (`norm`, `inner`, `PosSemidef`, `IsSymmetric`), continuity/limits, and Curry–Howard proof terms (`And`, `Or`, `Exists`, `Classical.byCases`, `Nat.rec`, `Eq`).
- **Not supported / open limitations**:
  - Unrestricted informal textbook English/LaTeX prose outside MORPH's controlled lexicon.
  - Arbitrary dependent type families and unmodeled Mathlib constants (explicitly marked `opaque` / `PARTIAL_EXPOSITION`).
  - Exact recovery of authorial comments, variable style, or erased tactic history (proved impossible in general by `Morph.Bidirectional.forward_non_injective_info_loss`).
  - Intrinsic mathematical proof discovery (`mathCost`), which is conserved by `Morph.Complexity.complexity_transfer_lower_bound`.

See [docs/limitations.md](docs/limitations.md) and [OPEN_OBLIGATIONS.md](OPEN_OBLIGATIONS.md).

---

## 10. Repository Organization

```text
MORPH/
├── README.md                    # Project overview & quick start
├── CHANGELOG.md                 # Round 1–5 development history (v0.5.0)
├── CONTRIBUTING.md              # Contribution & verification standards
├── SECURITY.md                  # Soundness & private research security policy
├── CITATION.cff                 # Citation metadata
├── PROGRESS.md                  # Chronological round-by-round progress log
├── OPEN_OBLIGATIONS.md          # Open formal & engineering obligations
├── PROOF_LEDGER.md              # Verified theorem & benchmark ledger
├── lakefile.lean                # Lean 4 package configuration (17 modules)
├── morph                        # Executable CLI entry point
├── src/
│   ├── lean/                    # 17 machine-checked Lean 4 metatheory modules
│   └── morph/                   # Forward compiler, linguistics, semantics, information, reverse compiler & exposition
├── examples/                    # Runnable verified Examples A–F
├── tests/                       # 89 regression, linguistic, reverse & adversarial tests
├── benchmarks/                  # Controlled experiments, ablations, raw JSON & generated artifacts
├── docs/                        # Consolidated documentation index + Round 1–6 research reports
└── research/state/              # Frozen baselines (Rounds 1, 3, 4) & release verification manifest
```

Full navigation guide: [docs/DOCUMENTATION_INDEX.md](docs/DOCUMENTATION_INDEX.md).

---

## 11. Author & Licensing

- **Author**: Park Junhu
- **Visibility & License**: This repository is currently **private** unpublished research software. No open-source license has been selected yet; all rights remain reserved pending an explicit licensing decision by the author.
