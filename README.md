# MORPH

# MORPH: Toward an LLVM for Mathematics

**Compiling Mathematics Instead of Training Models.**  
**Developed with Local LLMs. Empowering Small LLMs. Verified by Lean.**

MORPH is an independent mathematical compiler research project: a mathematically
grounded, model-independent infrastructure for compiling human mathematical
representations (Python, TeX, and controlled mathematical discourse) into
formally verifiable Lean 4 proofs and deterministically decompiling verified
Lean 4 declarations into human-readable mathematical exposition (controlled
discourse, LaTeX, and Markdown).

**Focus**

- Mathematical compiler theory
- Mathematical linguistics and information theory
- Certified semantic transformations
- Deterministic bidirectional compilation
- Model-independent mathematical infrastructure
- Local LLM-assisted compiler development
- Reproducible small-model benchmark results

**Author**: Park Junhu  
**License**: BSD 3-Clause (see [LICENSE](LICENSE))  
**Development Status**: Public research preview `v0.6.0` published; consolidated `v0.7.0` candidate in preparation (Rounds 1–8; Round 7 frozen small-model baseline completed at `869ec68`; active research software, not production-ready).

---

## Developed with Local LLMs. Empowering Small LLMs. Verified by Lean.

MORPH is developed by **locally hosted language models** under explicit human
mathematical direction, and every mathematical claim it produces is checked by
the **Lean 4 kernel** — not by the development model's self-assessment.

The development models (AGY-assisted sessions for Rounds 1–5; locally hosted
Qwen from Round 6 onward) are **separate from the benchmark subjects**. The
central experimental question is not whether a large model can write Lean, but
whether **small, general-purpose, off-the-shelf local models without MORPH-specific fine-tuning** (`llama3.1:8b`,
`qwen3.5:9b`, `qwen3.5:4b`) can perform substantially more formal mathematics
when equipped with MORPH's reusable compiler infrastructure — **without any
weight updates**. Large models may appear only as labeled supplementary
subjects, never as replacements for the small-model reference suite.

This is explicitly **not** a claim of autonomous recursive self-improvement:
human mathematical direction and independent Lean verification remain the
governing controls in every round.

Full records: `docs/DEVELOPMENT_MODEL_PROVENANCE.md` (development models),
`docs/MODEL_PROVENANCE.md` + `benchmarks/models.json` (benchmark models).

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

MORPH's metatheory is formalized across **19 machine-checked Lean 4 modules**
(40 Lake build jobs, 0 errors/warnings, zero `sorry`/`admit`/`sorryAx`/custom
axioms). The library contains **338 machine-counted top-level declarations** —
142 of them `theorem`/`lemma` declarations, of which roughly 90 (a documented
classification, not a machine count) are substantive metatheorems once
auxiliary definitions and routine lemmas are set aside. The framework is
organized by mathematical domain below; exact statements, assumptions, axiom
dependencies, and the explicit boundary between abstract Lean models and the
executable Python compiler are cataloged in
[docs/THEOREM_INVENTORY.md](docs/THEOREM_INVENTORY.md) and
[docs/MATHEMATICAL_FOUNDATIONS.md](docs/MATHEMATICAL_FOUNDATIONS.md).

### 3.1 Mathematical Logic and Proof Theory

Curry–Howard and Curry–Howard–Lambek correspondence (`MorphLambek.lean`,
`MorphProofDecompilation.lean`), natural-deduction and sequent structure for
scoped proof blocks, classical case analysis and structural induction as
first-class IR constructs, scope preservation and branch discharge
(`MorphMetatheory.lean`: `scoped_case_split_sound`, `scope_weakening`), and
justification-preserving proof transformations (`MorphJustification.lean`:
J1–J3).

### 3.2 Type Theory and Categorical Semantics

Propositions-as-types for the Typed Proof IR; full Progress & Type
Preservation for the morphed core (`MorphMetatheory.lean`:
`morphed_type_soundness` — every well-typed `Morphed.Expr` evaluates to a
concrete value); binding and substitution preservation via De Bruijn tree
transducers and capture-avoiding named substitution (`MorphDiscourse.lean`);
Lambek residuation with explicit adjunction bijections
(`MorphLambek.lean`: `left_residuation`, `right_residuation`); and functorial
compilation laws. Cartesian-closed and locally-closed categorical
interpretations are documented correspondence sketches, not fully formalized
results; no general dependent-type soundness is claimed — only the restricted
fragments above are mechanized.

### 3.3 Mathematical Linguistics

The noncommutative Lambek calculus with CKY chart parsing, Montague
compositional semantics, Discourse Representation Theory
`D = (U, C, H, B, E, O)` with scope discharge
(`discharged_hyp_inaccessible`), attribute grammars for partial-vs-totalized
operations (`attr_div_sound`), and capture-avoiding De Bruijn substitutions
form one integrated mathematical language compiler. Grammaticality is
deliberately kept distinct from provability — the separation is a
kernel-verified theorem, not a remark (`grammatical_not_logically_valid`).

### 3.4 Information Theory and Mathematical Information Sufficiency

PRISM specialization (`prism_det_exposition_sufficiency`), deterministic
semantic information preservation, constructive zero-distortion compression
bounds (`zero_distortion_cardinality_bound`), amortized MDL dominance
(`mdl_amortized_dominance`) with a kernel-checked overhead counterexample
(`mdl_overhead_counterexample`), and the strict separation of statistical
sufficiency from logical validity (`sufficiency_not_logical_validity`,
`statistical_sufficiency_not_proof_validity`). Every result carries its
precise hypotheses; statistical sufficiency is never presented as logical
correctness.

### 3.5 Proof Representation Complexity

The vector representation cost `C(π) = (mathCost(π), adminCost(π))`
(`MorphRepComplexity.lean`): representation-dependent administrative
complexity, certified representation transfer
(`certified_representation_transfer`), complexity transfer and separation
(`admin_transfer_and_separation`, `complexity_transfer_lower_bound`), and
context-pressure scheduling reduction. These are formal results within the
cost model's scope; they are not extrapolated into unrestricted claims about
the computational complexity of mathematical discovery.

### 3.6 Graph Theory and Proof Scheduling

Scoped dependency DAGs with explicit, implicit, and metavariable dependencies
(`MorphScheduling.lean`): acyclicity, linear extensions,
adjacent-transposition connectivity (`connected_by_independent_swaps`),
antichain width bounds, scope-respecting subproof sharing, peak-live-context
analysis, and scheduling invariance (`global_scheduling_invariance`,
`scoped_block_scheduling_invariance`). Optimal minimum-register DAG pebbling
is NP-hard (open obligation OB-R4-04): MORPH uses a monotone
admissibility-preserving greedy scheduler and claims no optimal scheduling.

### 3.7 Certified Translation and Independent Semantics

Representation-boundary integrity, compositional semantic preservation, and
certified translation validation with independently defined source and target
denotations (`MorphCertValidator.lean`: `SemanticallyEquivalent`,
`validateStmtCert_sound` and companions — semantic equivalence is a direct
bi-implication under the independent denotation, never defined in terms of
validation itself). The mechanized validator fragment is scalar `Nat`/`Int`/
`Rat` arithmetic with first-order logic, quantifiers, and binder-capture
freedom; an independently certified exact 2×2 matrix fragment
(`MorphMatrixCert.lean`, section 4 family 11) extends certified semantics
beyond scalars. Parser and orchestration trust boundaries remain explicit
(section 8).

### 3.8 Bidirectional Mathematical Compilation

`MorphReverseSemantics.lean` and `MorphBidirectional.lean`: reverse statement
soundness (Theorem A), proof-term decompilation soundness (Theorem B),
non-circular semantic discourse generation (Theorem C), forward-reverse
semantic stability (Theorem D), reverse-forward verification (Theorem E),
semantic quotient retraction (`quotient_roundtrip_id`), and the
non-injectivity information-loss impossibility
(`forward_non_injective_info_loss`). Which properties are established for the
formal models and which are enforced in the executable pipeline is
distinguished declaration by declaration in the theorem inventory.

### 3.9 Algebraic Certificate Reconstruction

`MorphJustification.lean` (J1–J3) and `MorphArithmetic.lean` (J4–J5): emitted
SOS-chain soundness, kernel-discharged chain premises, and the kernel-checked
counterexample proving the structural fragment gate necessary; ring
normal-form chain soundness (J4, axiom-free) and the integer difference
certificate family (J5, `[propext, Quot.sound]`). Reconstructed derivations
are always labeled `CERTIFIED_ALTERNATIVE_DERIVATION` — a kernel-verified
alternative derivation is never misrepresented as recovery of the original
tactic execution history.

### 3.10 Mathematical Exposition and Compression

Proof DAG sharing (`dag_sharing_sound`), sound unused-step elimination
(Theorem F1 `elimUnused_sound`), equality-chain fusion (Theorem F2
`eqChain_compression_sound`), exposition information sufficiency,
mathematical traceability, dependency-ordered document generation, and the
formalized separation between shortest and clearest representations
(`shortest_not_clearest_tradeoff`).

---

## 4. Original Mathematical Contributions

MORPH's contributions are constructions, definitions, propositions, and
algorithms built on established mathematical theories (type theory, Lambek
calculus, Montague semantics, DRT, information theory, proof complexity,
graph algorithms). This section lists the substantive result families as
project constructions with precise scope — not claims of literature-wide
priority. Exact statements, assumptions, axiom dependencies, executable
correspondences, and development provenance are inventoried in
[docs/THEOREM_INVENTORY.md](docs/THEOREM_INVENTORY.md).

1. **Representation-Boundary Integrity** — formal separation of the
   representation layer from mathematical content
   (`RepresentationBoundary.lean`, `SemanticIntegrity.lean`), with
   boundary-discipline lemmas mirroring the executable security scanner.
2. **Certified Translation Validation** — a non-circular validator
   (`MorphCertValidator.lean`) whose semantic equivalence is an independent
   bi-implication under separately defined source/target denotations,
   executed per compiled theorem by the Lean kernel (emitted `decide`
   obligations and `_sem_equiv` theorems).
3. **Scoped Proof Scheduling Calculus** — an admissibility calculus over
   scoped dependency DAGs with proved scheduling invariance under adjacent
   transpositions (`MorphScheduling.lean`).
4. **Lambek–Montague–DRT Mathematical Language Architecture** — an integrated
   mathematical language compiler combining noncommutative Lambek parsing,
   Montague compositionality, DRT scope/discharge, and attribute-grammar
   partial-operation checks (`MorphLambek.lean`, `MorphDiscourse.lean`).
5. **Information-Theoretic Foundations of Mathematical Exposition** — PRISM
   specialization, zero-distortion bounds, and amortized MDL dominance with
   explicit hypotheses (`MorphInformation.lean`, `MorphBidirectional.lean`).
6. **Proof Representation Complexity and Complexity Transfer** — the vector
   cost model `C(π) = (mathCost, adminCost)`, certified transfer, and the
   complexity separation lower bound (`MorphRepComplexity.lean`).
7. **Certified Bidirectional Compilation** — Theorems A–E plus semantic
   quotient retraction, establishing sound reverse semantics and stability of
   the forward-reverse composition (`MorphReverseSemantics.lean`,
   `MorphBidirectional.lean`).
8. **Justification-Preserving Round-Trip Theory** — J1–J3: emitted-chain
   soundness, kernel-discharged premises, and the necessity of the structural
   fragment gate (`MorphJustification.lean`).
9. **Arithmetic Certificate Reconstruction** — J4 ring normal-form chains
   (axiom-free) and J5 integer difference certificates, reconstructing
   hypothesis-free `ring`/`omega` reasoning as certified alternative
   derivations (`MorphArithmetic.lean`;
   [docs/ROUND8_CERTIFICATE_RECONSTRUCTION.md](docs/ROUND8_CERTIFICATE_RECONSTRUCTION.md)).
10. **Exposition Compression Theory** — sound unused-step elimination,
    equality-chain fusion, and the formalized shortest-vs-clearest separation
    (`MorphExpositionCompression.lean`).
11. **Independently Certified Non-Scalar Matrix Semantics** — an exact 2×2
    matrix fragment with its own denotation, name-erased certificates,
    binder-capture rejection, two-environment recursive soundness, and a
    faithful bridge to `Morph.Mat2` (`MorphMatrixCert.lean`;
    [docs/ROUND8_NONSCALAR_CERTIFICATION.md](docs/ROUND8_NONSCALAR_CERTIFICATION.md)).
12. **Additional Verified Contributions** — the environment-backed Mathlib
    semantic linker (persistent version-keyed index over 504,733 theorems,
    exact retrieval explicitly distinguished from proof construction, Round 8
    M4); scope-preserving structured case/induction discourse with
    kernel-verified branch composition (Round 8 M2); and the TeX
    proof-environment frontend lowering into the shared Typed Proof IR with
    offset-preserving diagnostic and span remapping (Round 8 M5a).

### 4.1 Formalized Negative Results and Mathematical Limitations

Eight negative results are kernel-verified theorems, not informal remarks.
They are part of the mathematical contribution because they delimit exactly
what MORPH's certification machinery can and cannot do:

| # | Theorem | Module | What it rules out |
|---|---------|--------|-------------------|
| 1 | `grammatical_not_logically_valid` | `MorphLambek` | grammaticality implying provability |
| 2 | `sufficiency_not_logical_validity` | `MorphInformation` | information sufficiency implying logical validity |
| 3 | `statistical_sufficiency_not_proof_validity` | `MorphBidirectional` | statistical sufficiency as a proof-validity criterion |
| 4 | `loose_fragment_not_inferential` (J3) | `MorphJustification` | substring-style AM-GM fragment gates (counterexample x=5, y=z=1) |
| 5 | `mdl_overhead_counterexample` | `MorphInformation` | naive MDL dominance under encoding overhead (witness ⟨700, 100, 150, 5⟩) |
| 6 | `shortest_not_clearest_tradeoff` | `MorphExpositionCompression` | the shortest representation being the clearest one |
| 7 | `forward_non_injective_info_loss` | `MorphBidirectional` | complete recovery of surface history under non-injective elaboration |
| 8 | `unsupported_never_approximated` | `MorphReverseSemantics` | silent approximation of unsupported opaque expressions |

Three further limitations are documented but not formalized: NP-hardness of
optimal minimum-register DAG pebbling (OB-R4-04), undecidability of general
logical equivalence in `morph sync` (OB-R5-06), and specification
underdetermination ([docs/SPECIFICATION_UNDERDETERMINATION.md](docs/SPECIFICATION_UNDERDETERMINATION.md), S5).
Exact scope: [OPEN_OBLIGATIONS.md](OPEN_OBLIGATIONS.md).

---

## 5. Implemented Capabilities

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

## 6. Toolchain Requirements & Installation

- **Python**: Python 3.11+ (tested on Python `3.14.2`, standard library only — zero external Python packages required for deterministic operation).
- **Lean 4**: Installed via `elan` / `lake` (standalone `lean-core` tested on Lean `v4.36.0`).
- **Mathlib (optional, for `lean-mathlib` profile)**: Prebuilt local Mathlib workspace (tested on Lean `v4.35.0-rc2` with prebuilt Mathlib commit `06535612`, configured via `MORPH_MATHLIB_DIR` or automatic workspace discovery without rebuilding Mathlib).
- **LaTeX (optional, for compiling generated `.tex` to PDF)**: `pdflatex` / `xelatex` (TeX Live).
- **Ollama (optional, strictly for LLM benchmarks)**: Local Ollama server (`127.0.0.1:11434`). Deterministic forward and reverse compilation requires **zero** LLM inference.

```bash
# Build all 19 Lean 4 metatheory modules
lake build Morphed

# Verify the complete Round 1–8 test suite (243 tests)
python3 -m unittest discover -s tests -p 'test_*.py' -v

# Check CLI help
./morph --help
```

See [docs/installation.md](docs/installation.md) and [docs/quickstart.md](docs/quickstart.md) for detailed configuration.

---

## 7. Quick-Start Examples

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

## 8. Verification & Trust Model

MORPH enforces strict multi-stage verification and never conflates source verification with exposition correctness:

- **Forward 5-stage trust boundary**: `source_validated` → `ir_validated` → `target_elaborated` → `kernel_verified` (clean axioms, no `sorryAx`) → `semantically_certified` (statement preservation + independent elaborated-type audit + translation certificate).
- **Reverse 12-state status lattice**: Distinguishes `LEAN_KERNEL_VERIFIED`, `STATEMENT_EXTRACTED`, `STATEMENT_SEMANTICALLY_CERTIFIED`, `PROOF_TERM_EXTRACTED`, `DERIVATION_RECONSTRUCTED`, `DERIVATION_CERTIFIED`, `CONTROLLED_DISCOURSE_GENERATED`, `EXPOSITION_SEMANTICALLY_CERTIFIED`, `ROUND_TRIP_VERIFIED`, `PARTIAL_EXPOSITION`, `OPAQUE_THEOREM_REFERENCE`, and `UNSUPPORTED`.
- **Remaining Trusted Computing Base (TCB)**: Lean 4's kernel, character-level surface lexing/parsing (`ast.parse`, TeX tokenizer, discourse tokenizer), and Python orchestration outside `MorphCertValidator.lean`'s mechanized scalar fragment. See [docs/verification_model.md](docs/verification_model.md).

### Public Verification (CI)

Deterministic GitHub Actions verification — **no LLM server is required at any step**:

- **Lean core verification** (`.github/workflows/lean-core-verification.yml`; push/PR to `main`): pinned toolchain (`lean-toolchain` → `leanprover/lean4:v4.36.0`, resolved by elan; no third-party Lean actions, no unverified action inputs) with warning/error enforcement, per-declaration transitive axiom audit (all 142 top-level theorem/lemma declarations; allowlist `propext` / `Quot.sound` / `Classical.choice`; `sorryAx` and unauthorized axioms rejected), the complete Python regression suite (Mathlib-dependent tests self-skip when no local Mathlib workspace is present), benchmark report consistency checks, and deterministic forward / discourse / TeX-proof / reverse / round-trip demonstrations.
- **Mathlib profile** (`.github/workflows/mathlib-profile.yml`; manual `workflow_dispatch` only): experimental reproduction of the `lean-mathlib` profile against a consumer workspace pinned to Mathlib `v4.35.0-rc2` (full rev `065356127b1dc0016f66b7283ce0ce2c4055aa55`) with toolchain `leanprover/lean4:v4.35.0-rc2`. **Status: experimental — not yet executed on GitHub**; the local equivalent configuration (prebuilt workspace via `MORPH_MATHLIB_DIR`) is verified.
- Per-declaration axiom table: [docs/AXIOM_AUDIT.md](docs/AXIOM_AUDIT.md) (regenerate: `python3 benchmarks/scripts/audit_axioms.py --markdown docs/AXIOM_AUDIT.md --json benchmarks/results/axiom_audit_latest.json`).

Badges activate when the workflows first run on the default branch (i.e., upon publication of the consolidated release):

![Lean core verification](https://github.com/nllerpark/MORPH/actions/workflows/lean-core-verification.yml/badge.svg)

![Mathlib profile (experimental)](https://github.com/nllerpark/MORPH/actions/workflows/mathlib-profile.yml/badge.svg)

---

## 9. Experimental Results Summary

Canonical headline benchmark numbers are **auto-generated** from machine-readable records — never hand-maintained. See the generated section below and [docs/SMALL_MODEL_RESULTS.md](docs/SMALL_MODEL_RESULTS.md). Protocol: [benchmarks/protocol.md](benchmarks/protocol.md); benchmark history: [docs/BENCHMARK_HISTORY.md](docs/BENCHMARK_HISTORY.md); model provenance: [docs/MODEL_PROVENANCE.md](docs/MODEL_PROVENANCE.md). Detailed per-round reports (methodology, confidence intervals, McNemar tests, resource caveats): [docs/ROUND4_EXPERIMENTAL_RESULTS.md](docs/ROUND4_EXPERIMENTAL_RESULTS.md), [docs/ROUND5_EXPERIMENTAL_RESULTS.md](docs/ROUND5_EXPERIMENTAL_RESULTS.md), [docs/ROUND6_LOCAL_MODEL_EXPERIMENT.md](docs/ROUND6_LOCAL_MODEL_EXPERIMENT.md), [docs/experimental_results.md](docs/experimental_results.md). All raw artifacts preserved under [benchmarks/](benchmarks/).

<!-- BEGIN AUTO-GENERATED: SMALL MODEL BENCHMARKS (scripts/report_benchmarks.py) -->
## Small Language Models, Formal Mathematics

*Generated section - regenerate with `python3 benchmarks/scripts/report_benchmarks.py`. Historical results are separated from longitudinal suite-v1 results below.*

### Reference models (permanent, per policy)

| Model | Size | Quantization | Status |
|---|---|---|---|
| `llama3.1:8b` | 8.0B | Q4_K_M | installed |
| `qwen3.5:9b` | 9.7B | NVFP4 (MLX safetensors export; supersedes Q4_K_M GGUF) | installed |
| `qwen3.5:4b` | not measured | NVFP4 (config file_type=nvfp4; MLX safetensors export; supersedes Q4_K_M GGUF) | installed |

No 1B–2B general-purpose model is installed; restoration requires an explicit tag choice (see `docs/MODEL_PROVENANCE.md`). Large models (e.g. `qwen4:35b-a3b-mlx-bf16`, `gemma4:26b`) are supplementary only and never replace the reference suite.

### Historical small-model results (Rounds 2–6; historical, not longitudinal)

- **Round 2 (llama3.1:8b, N=8, no seed)**: MORPH 4/8 verified after repair (1/8 first pass); Direct Lean 0/8.
- **Round 3 (llama3.1:8b, N=40)**: Direct 1/40; MORPH Python 14/40 (first pass 9); Assisted 6/40.
- **Round 3 (qwen3.5:9b, N=40)**: Direct 5/40; MORPH Python 26/40 (first pass 22); Assisted 3/40.
- **Round 4 (llama3.1:8b, N=20 fresh held-out)**: Direct 2/20; MORPH Discourse 3/20; uncertified diagnostic arm G 3/20 with **0 statement slips** (certification necessity).
- **Round 4 (qwen3.5:9b, N=20 fresh held-out)**: Direct 6/20; MORPH Discourse 12/20; uncertified diagnostic arm G 8/20 with **4 statement slips** (certification necessity).
- **Round 5 (deterministic, zero LLM)**: 102/104 clean axioms; round-trip 8/10. Arm F narrative baseline (qwen3.5:9b, N=12): **0/12 certified**.
- **Round 6 (qwen4:35b-a3b-nvfp4 — no longer installed, N=10)**: Direct 5/10; MORPH Python 6/10 (certified 6/6 verified); MORPH Discourse 5/10 (first pass 4); deterministic arms D 27/27 clean, E 6/6 round-trip.

Cross-round numbers are **not** comparable: different problem sets, models, quantizations, and budgets (see `docs/BENCHMARK_HISTORY.md`). Arm G (Round 4) and Arm F (Round 5) record unfavorable/diagnostic results deliberately.

### Frozen longitudinal suite v1 (Round 7+)


- **baseline_pilot** (stage pilot, gate PASSED, 120 cells, compiler 1527c98): llama3.1:8b: A 0/10, B 1/10, C 3/10, E 2/10 · qwen3.5:9b: A 3/10, B 4/10, C 2/10, E 4/10 · qwen3.5:4b: A 0/10, B 0/10, C 2/10, E 0/10
- **baseline_full** (stage full, gate PASSED (derived from raw rows), 480 cells, compiler 1527c98): llama3.1:8b: A 1/40, B 5/40, C 7/40, E 9/40 · qwen3.5:9b: A 12/40, B 20/40, C 12/40, E 20/40 · qwen3.5:4b: A 1/40, B 0/40, C 6/40, E 3/40

> **Correction (2026-12-09):** previously displayed `[0–0]` 95% confidence intervals were invalid — a reporting-path defect, now fixed. Raw observations and success counts are unchanged; intervals are recomputed from the original data, and a missing or invalid interval now aborts report generation. A new post-hoc complementarity analysis (oracle union — not a demonstrated routing rate) is included in `docs/SMALL_MODEL_RESULTS.md`.

### Post-milestone longitudinal rerun (Round 8)

- **post_milestone_full** (stage full, 480 cells, compiler `3092b44`; frozen-rerun kernel-verified per 40): llama3.1:8b: A 1-1, B 5-5, C 7-7, E 9-9 - qwen3.5:9b: A 12-10, B 20-20, C 12-8, E 20-21 - qwen3.5:4b: A 1-1, B 0-0, C 6-6, E 3-3

> Longitudinal comparison on the frozen development suite (not held-out). Arms D/F remain pending; no placeholder numbers. Paired deltas, McNemar tests, and full tables: [`docs/SMALL_MODEL_RESULTS.md`](docs/SMALL_MODEL_RESULTS.md) section 5.

Charts, full tables, denominators, and reproduction commands: [`docs/SMALL_MODEL_RESULTS.md`](docs/SMALL_MODEL_RESULTS.md) (auto-generated). Methodology: [`benchmarks/protocol.md`](benchmarks/protocol.md). Provenance: [`docs/MODEL_PROVENANCE.md`](docs/MODEL_PROVENANCE.md). History: [`docs/BENCHMARK_HISTORY.md`](docs/BENCHMARK_HISTORY.md).

```bash
python3 benchmarks/scripts/report_benchmarks.py          # regenerate all numbers/charts
python3 benchmarks/scripts/report_benchmarks.py --check  # drift detection
```
<!-- END AUTO-GENERATED: SMALL MODEL BENCHMARKS -->

---

## 10. Supported Fragments & Current Limitations

- **Supported**: Scalar arithmetic (`Nat`, `Int`, `Rat`, `Real`, `Complex`), exact rational/integer certificates, polynomial identities, linear/quadratic inequalities, first-order logic & quantifiers, scoped case analysis, structural induction on `Nat`, sets, matrices (`Mat2`, `Matrix`), Hilbert/normed spaces (`norm`, `inner`, `PosSemidef`, `IsSymmetric`), continuity/limits, and Curry–Howard proof terms (`And`, `Or`, `Exists`, `Classical.byCases`, `Nat.rec`, `Eq`).
- **Not supported / open limitations**:
  - Unrestricted informal textbook English/LaTeX prose outside MORPH's controlled lexicon.
  - Arbitrary dependent type families and unmodeled Mathlib constants (explicitly marked `opaque` / `PARTIAL_EXPOSITION`).
  - Exact recovery of authorial comments, variable style, or erased tactic history (proved impossible in general by `Morph.Bidirectional.forward_non_injective_info_loss`).
  - Intrinsic mathematical proof discovery (`mathCost`), which is conserved by `Morph.Complexity.complexity_transfer_lower_bound`.

See [docs/limitations.md](docs/limitations.md) and [OPEN_OBLIGATIONS.md](OPEN_OBLIGATIONS.md).

---

## 11. Repository Organization

```text
MORPH/
├── README.md                    # Project overview & quick start
├── CHANGELOG.md                 # Round 1–8 development history (v0.6.0 published)
├── CONTRIBUTING.md              # Contribution & verification standards
├── SECURITY.md                  # Soundness & private research security policy
├── CITATION.cff                 # Citation metadata
├── PROGRESS.md                  # Chronological round-by-round progress log
├── OPEN_OBLIGATIONS.md          # Open formal & engineering obligations
├── PROOF_LEDGER.md              # Verified theorem & benchmark ledger
├── lakefile.lean                # Lean 4 package configuration (19 modules)
├── lean-toolchain               # Pinned Lean toolchain (leanprover/lean4:v4.36.0)
├── morph                        # Executable CLI entry point
├── .github/workflows/           # Public deterministic CI (Lean core verification; experimental Mathlib profile)
├── src/
│   ├── lean/                    # 19 machine-checked Lean 4 metatheory modules
│   └── morph/                   # Forward compiler, linguistics, semantics, information, reverse compiler & exposition
├── examples/                    # Runnable verified Examples A–F
├── tests/                       # 243 regression, linguistic, reverse & adversarial tests
├── benchmarks/                  # Controlled experiments, ablations, raw JSON & generated artifacts
├── docs/                        # Consolidated documentation index + Round 1–8 research reports
└── research/state/              # Frozen baselines (Rounds 1, 3, 4) & release verification manifest
```

Full navigation guide: [docs/DOCUMENTATION_INDEX.md](docs/DOCUMENTATION_INDEX.md).

---

## 12. Author & Licensing

- **Author**: Park Junhu
- **Visibility**: This repository is published as a **public** research preview.
- **License**: Released under the **BSD 3-Clause License** (see [LICENSE](LICENSE)). © 2026 Park Junhu. All rights not expressly granted are reserved.
- **License Rationale**: [docs/LICENSE_RATIONALE.md](docs/LICENSE_RATIONALE.md) — why BSD suits mathematical software: freedom of application, composition, and extension, with attribution preserved.

### Citation

Canonical bibliographic naming (explicit authorial decision): bibliographic surname **Junhu**, given name **Park**; full name **Park Junhu**. Machine-readable metadata: [CITATION.cff](CITATION.cff).

- **APA**: Junhu, P. (2026). *MORPH: Bidirectional Certified Mathematical Language Infrastructure* (Version 0.6.0) [Computer software]. https://github.com/nllerpark/MORPH
- **BibTeX**: `author = {Junhu, Park}`
- **Author–year**: Junhu (2026)
- **Mathematical bibliography**: P. Junhu
