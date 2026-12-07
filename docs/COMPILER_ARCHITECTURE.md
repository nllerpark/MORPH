# MORPH Compiler Architecture & Usage Guide

## 1. LLVM/MLIR-Style Pipeline Architecture

```
  Python (.py)         TeX (.tex)         Controlled Discourse (.morph)
       │                   │                           │
       ▼                   ▼                           ▼
  python_frontend     tex_frontend             discourse_frontend
       └───────────────────┴───────────────────────────┘
                           │
                           ▼
               Unified Mathematical AST (`ast_nodes.py`, `types.py`)
                           │
                           ▼
             Lowering + Canonical Normalization (`passes/lowering.py`, `ir.py`)
                           │
                           ▼
         Typed Proof IR (MLIR-style SSA values `%h : Proof[P]` + lexical regions)
                           │
        ┌──────────────────┼──────────────────┐
        ▼                  ▼                  ▼
  Statement Check    Type Checker &      Scoped Dependency
  (alpha-canonical   Division Obligation Analysis & Kahn
   AST + SIL hash)   & Goal Classifier   Topological Scheduler
        └──────────────────┴──────────────────┘
                           │
                           ▼
             Environment Theorem Registry (`passes/theorem_registry.py`)
                           │
                           ▼
           Scope-Aware Lean 4 Backend + SourceMap (`backend/lean_emitter.py`)
                           │
                           ▼
     Actual Lean 4 Compiler (`lake env lean`) + `#print axioms` Audit (`backend/verifier.py`)
                           │
                           ▼
         Source-Mapped Mathematical Diagnostics & Bounded Local Repair (`pipeline.py`)
```

### Module Inventory

| Layer | Module | Responsibility |
|---|---|---|
| Core types & diagnostics | `src/morph/types.py`, `src/morph/diagnostics.py` | Mathematical type hierarchy, lossless widening rules, `ProofStatus` lattice, `SourceSpan`, `SourceMap`, `AxiomAudit`. |
| Unified AST | `src/morph/ast_nodes.py` | Expressions, propositions, binders, assumptions, proof steps, alpha-canonical normalization. |
| Typed Proof IR | `src/morph/ir.py` | Immutable SSA proof nodes, lexical regions (`CaseSplitNode`, `InductionNode`), obligations, metavariables, MLIR-style textual IR (`morph.v1`). |
| Frontends | `src/morph/frontends/{python,tex,discourse}_frontend.py` | Safe AST-only Python parser, strict disambiguating TeX parser, controlled mathematical discourse parser. |
| Passes | `src/morph/passes/{lowering,typecheck,dependency,statement_check,theorem_registry}.py` | Lowering, bidirectional typing, division-obligation detection, goal classification, scoped dependency graph & scheduling, statement preservation, verified environment theorem resolution. |
| Lean Backend | `src/morph/backend/{lean_emitter,verifier}.py` | Goal-class-guided Lean 4 codegen, line-level `SourceMap`, real `lake env lean` execution, diagnostic translation, `#print axioms` & forbidden-token audit. |
| Orchestration & LLM Protocol | `src/morph/pipeline.py`, `src/morph/protocol.py`, `src/morph/cli.py` | End-to-end compilation, bounded local IR node repair, model-independent JSON submission/repair protocol, CLI. |
| Lean Libraries | `src/lean/{Morphed,SemanticIntegrity,RepresentationBoundary,MorphRuntime,MorphMetatheory}.lean` | Preserved SIL/Morphed core, zero-axiom runtime (`MorphRuntime`), and machine-checked metatheory (`MorphMetatheory`). |

---

## 2. Future MLIR Dialect Integration

`ProofIR` is intentionally structured around MLIR concepts:
- Named SSA proof values (`%h1 : Proof[...]`)
- Region-bearing control-flow ops (`morph.case_split` with `^pos`/`^neg` blocks, `morph.induction` with `^zero`/`^succ` blocks)
- Explicit operation attributes (`morph.have<rule:goal_class>`) and first-class `!obligation` markers
- Deterministic JSON serialization (`dialect: "morph.v1"`)

A future C++/Python MLIR `morph` dialect can ingest `ProofIR.to_dict()` or the textual IR directly without changing any frontend, analysis contract, or Lean backend semantics.

---

## 3. Dual Backend Profiles & 5-Stage Trust Boundary (Round 2)

MORPH provides two distinct, non-overlapping backend profiles (`src/morph/env_config.py`):

| Profile | Lean Toolchain | Libraries | Purpose |
|---|---|---|---|
| `lean-core` | `leanprover/lean4:v4.36.0` | `Init` + `Std` + `MorphRuntime` | Zero-external-dependency standalone compilation and metatheory. |
| `lean-mathlib` | `leanprover/lean4:v4.35.0-rc2` | Prebuilt local Mathlib (`06535612`, reused read-only) | Real-world Mathlib mathematics (linear algebra, inner products, operators, spectral arguments, groups, rings, modular arithmetic, limits, measure theory, complex numbers). |

### Environment-Backed Theorem Linker (`src/morph/passes/linker.py`)
- Queries the live Lean/Mathlib environment (`Lean.Environment` + `Lean.Meta.ppExpr`) to
  discover declarations, inspect real elaborated signatures and typeclasses, rank candidates,
  verify live applicability, and cache results in `.morph_cache/linker_cache.json`.
- Never fabricates declaration names; handles Mathlib API refactors (e.g., `Submodule.starProjection`
  and `Mathlib.Basic.Complex.Basic` in Mathlib `06535612`) via live environment lookup.

### 5-Stage Trust Boundary (`TrustStages` + `src/morph/security.py`)
Never collapsed into a single boolean flag:
1. `SOURCE_VALIDATED`: passed raw-Lean/sorry/axiom/path-traversal security scan + frontend parse.
2. `IR_VALIDATED`: passed bidirectional typing + adversarial semantic hazard audit (`Nat` truncating subtraction, `Int` truncating division, variable shadowing, inconsistent assumptions) + implicit-dependency-aware scoped scheduling.
3. `TARGET_ELABORATED`: actual Lean 4 compiler elaborated the generated theorem and printed `#check @<thm>`.
4. `KERNEL_VERIFIED`: Lean kernel accepted the proof AND `#print axioms` + source scan confirmed zero `sorry`, zero `admit`, zero unauthorized axioms.
5. `SEMANTICALLY_CERTIFIED`: independent elaborated-Lean statement audit (`audit_elaborated_lean_type`) and statement-preservation check passed.

Statuses remain tracked independently:
`PARSED` | `TYPED` | `TESTED` | `COMPUTED` | `CONDITIONAL` | `OPEN` | `CERTIFIED` | `PROVED`

---

## 4. Local LLM JSON Protocol (`morph-protocol/1.0`)

Designed for ordinary local LLMs fluent in Python/TeX without Lean training:

**Request JSON**:
```json
{
  "proof_source": "def thm(a: Real, b: Real) -> Prop: ...",
  "proof_frontend": "python",
  "statement_source": "\\forall a, b \\in \\mathbb{R}, 2ab \\le a^2 + b^2",
  "statement_frontend": "tex",
  "verify": true
}
```

**Response JSON** includes:
- `status`: strict `ProofStatus`
- `ir` / `ir_text`: normalized SSA Typed Proof IR
- `lean_code`: generated Lean 4 source
- `statement_check`: alpha-canonical statement hashes & discrepancies
- `axiom_audit`: verified Lean axioms & forbidden-construct check
- `obligations`: explicit unresolved proof obligations (e.g., `b != 0`)
- `diagnostics`: source-mapped mathematical error messages (with original Python/TeX lines)
- `local_repair_requests`: targeted per-IR-node repair instructions so the LLM fixes only failing steps rather than regenerating the entire proof.

---

## 5. CLI Usage & Reproduction Commands

```bash
# 1. Build all 7 Lean modules (including MorphCertValidator and MorphScheduling)
lake build Morphed

# 2. Run all automated test suites (Round 1 + Round 2 + Round 3 certified + 12-category adversarial)
python3 -m unittest -v tests/test_semantic_integrity.py tests/test_morph_compiler.py tests/test_round2.py tests/test_round3_certified.py tests/test_round3_adversarial.py

# 3. Run benchmark suites (Core A-L, Mathlib A-O + H1-H5, Research Math R1-R10)
PYTHONPATH=. python3 benchmarks/suite.py
PYTHONPATH=. python3 benchmarks/mathlib_suite.py
PYTHONPATH=. python3 benchmarks/research_math_suite.py

# 4. Run 40-theorem 3-arm multi-model controlled blind experiment (requires local Ollama)
PYTHONPATH=. python3 benchmarks/controlled_experiment.py

# 5. CLI workflow examples
./morph parse theorem.tex
./morph lower proof.py --statement theorem.tex
./morph compile proof.py --statement theorem.tex --profile lean-core --out out.lean
./morph verify proof.py --statement theorem.tex --profile lean-mathlib --diagnostics-out diag.json
./morph explain diag.json
./morph protocol request.json
```


---

## Round 4 Architectural Extensions

Round 4 integrates three new compiler subsystems and one scoped optimization pass directly into `MorphCompiler` (`src/morph/pipeline.py`), each controllable via explicit causal-ablation flags:

```
Source (Python / TeX / Multi-Paragraph Mathematical Discourse)
  |
  +--> [Lambek Chart Parser + Montague Ambiguity Check + DRT Engine] (src/morph/linguistics/)
  |       Resolves anaphora, enforces branch discharge, rejects scope ambiguity
  |
  v
Unified TheoremAST  --->  [Binding-Aware De Bruijn Transducer] (src/morph/semantics/tree_transducer.py)
  |                          Emits alpha-invariant FrontendTransducerCertificate
  v
Normalized Typed Proof IR
  |
  +--> [Attribute Grammar Pass] (src/morph/semantics/attribute_constraints.py)
  |       Propagates Attr(v) = (type, context, prop, deps, constraints, obligations);
  |       distinguishes partial math division from totalized Lean division
  |
  +--> [Scoped Dependency Analysis] (src/morph/passes/dependency.py)
  |
  +--> [Common Subproof Sharing / Proof DAG Compression] (src/morph/information/semantic_compression.py)
  |       Deduplicates identical HaveNodes per lexical scope & rewires deps
  |
  +--> [Context-Pressure-Aware Scoped Scheduler] (src/morph/passes/context_pressure_scheduling.py)
  |       Minimizes peak/avg live context while preserving admissibility
  |
  +--> [Representation Complexity & PRISM Profiler] (src/morph/information/metrics.py)
  |       Measures (mathCost, adminCost), dep_depth, dep_width, peakLiveContext, PRISM chain
  |
  v
Certified Translation Validation + Lean 4 Emission + Lean 4 Kernel Verification
```

See `docs/ROUND4_COMPILER_IMPLEMENTATION.md` for module specifications and ablation flags.


---

## Round 5 Bidirectional Reverse Compilation & Exposition Pipeline

Round 5 adds a strictly LLM-independent reverse compilation and mathematical exposition stack reusing the shared MORPH AST, type system, De Bruijn transducer, Montague semantics, and DRT state:

- **`src/morph/reverse/`**:
  - `lean_environment.py`: Direct `Lean.Environment` / `ConstantInfo` / `Lean.Expr` / `Lean.collectAxioms` metaprogramming extractor supporting external `.lean` files, prebuilt Mathlib `.olean` modules, and project modules.
  - `expression_decoder.py`: Partial reverse semantics `D_Lean` preserving typeclasses, `Nat.sub` / `Int.div` / totalized-division hazards, and explicit `opaque_terms`.
  - `proof_term_decoder.py` & `certificate_decoder.py`: Curry–Howard scoped natural-deduction decompiler + mathematical tactic-certificate reconstructor (`ReconstructionKind`).
  - `reverse_pipeline.py` & `status.py`: `MorphReverseCompiler` with explicit 12-state verification status lattice and optional forward Lean-kernel round-trip verification (`ROUND_TRIP_VERIFIED`).
- **`src/morph/linguistics/`**: `semantic_generation.py` and `discourse_generation.py` (reverse Lambek/Montague/DRT realization).
- **`src/morph/exposition/`**: `proof_compression.py`, `exposition_metrics.py` (PRISM audit & vector human complexity), `tex_emitter.py`, `markdown_emitter.py`, `document_builder.py` (Level 6 project docs), and `synchronization.py` (`MORPH_SYNC_MANIFEST` stale-document detection & change classification).
- **CLI (`src/morph/cli.py`)**: `morph decompile`, `morph document`, `morph roundtrip`, `morph audit-exposition`, `morph sync`.

See `docs/ROUND5_REVERSE_COMPILER_ARCHITECTURE.md`.
