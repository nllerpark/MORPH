# MORPH Architecture

MORPH is a bidirectional, deterministic mathematical proof compiler and
decompiler built around a shared typed intermediate representation (IR) and a
Lean 4 kernel verification boundary.

---

## 1. Forward Compilation Pipeline

```
Python DSL / Controlled Discourse / TeX Proof Subset
  │  src/morph/frontends/{python,discourse,tex}_frontend.py
  ▼
Unified Mathematical AST (`TheoremAST`)
  │  src/morph/ast_nodes.py, src/morph/types.py
  ▼
Typed SSA Proof IR (`ProofIR`)
  │  src/morph/ir.py
  ▼
Deterministic Verification & Analysis Passes
  ├─ Type & attribute checking        src/morph/passes/typecheck.py
  ├─ Scoped dependency & scheduling   src/morph/passes/dependency.py, context_pressure_scheduling.py
  ├─ Environment-backed linker        src/morph/passes/env_index.py, theorem_registry.py
  ├─ Certificate builder              src/morph/passes/cert_builder.py
  ├─ Independent statement check      src/morph/passes/independent_oracle.py, semantics/tree_transducer.py
  └─ Security & axiom guard           src/morph/security.py
  ▼
Lean 4 Emitter & Kernel Verifier
  │  src/morph/backend/lean_emitter.py, src/morph/backend/verifier.py
  ▼
Lean 4 Kernel (`lake env lean`)  ──►  5-Stage Trust Ledger (`PROVED` / `OPEN`)
```

### Key Forward Design Rules
- **Fail-closed parsing**: unsupported Python, Discourse, or TeX syntax yields
  structured diagnostics with source spans and repair hints; it is never
  silently approximated.
- **Generic TeX product handling**: `tex_frontend._expand_numeric_products`
  expands integer coefficients before unambiguous declared scalar variables
  (e.g., `2ab` when `a, b` are declared scalar binders) while rejecting
  ambiguous names.
- **Exact statement preservation**: emitted Lean theorem types are checked
  against the parsed target statement and audited for allowed axioms
  (`propext`, `Classical.choice`, `Quot.sound`); `sorryAx` and custom axioms
  are rejected.

---

## 2. Deterministic Reverse Compilation & Kernel Replay Pipeline

```
Verified Lean 4 File / Environment (`Lean.ConstantInfo`, `Lean.Expr`)
  │  src/morph/reverse/lean_environment.py (`_mExtractOne`, bounded `value_depth` & `max_dag_nodes`)
  ▼
Reverse Expression & Proof-Term Decoders
  ├─ Expression decoder (`D_Lean`)    src/morph/reverse/expression_decoder.py
  │    (supports scalar, algebraic, `LinearMap`, `TensorProduct`, `Nat.card`, `Fintype.card`,
  │     and reifies generic syntax into `LeanExprSyntaxNode` with explicit hazard tags)
  ├─ Proof-term & certificate decoder src/morph/reverse/{proof_term_decoder,certificate_decoder}.py
  └─ Serialized Nat/Fin/Pi wire check src/morph/reverse/dependent_nat_bridge.py
       ──► `MorphSerializedWire.certifyClosedWireWithBinding` (toggle: `enable_serialized_wire_cert`)
  ▼
Scope-Preserving Exposition Compression & Generation
  ├─ Proof compression                src/morph/exposition/proof_compression.py
  ├─ Lambek/Montague/DRS discourse    src/morph/linguistics/{discourse_generation,semantic_generation}.py
  └─ TeX & Markdown emitters          src/morph/exposition/{tex_emitter,markdown_emitter,document_builder}.py
  ▼
Optional Kernel-Checked Round-Trip Replay (`roundtrip=True`)
  │  src/morph/reverse/kernel_certificate.py (`reconstruct_and_kernel_check`, `_render_kernel_expr_dag`)
  ▼
Reverse Trust Ledger + Sync Provenance Manifest + Receipts
```

### Bounded DAG Extraction and Scope-Safe Sharing
- **Bounded extraction budgets** (`src/morph/reverse/lean_environment.py`):
  `extract_declarations` enforces bounded `value_depth ∈ [1, 1024]` and
  `max_dag_nodes ∈ [1, 200_000]` (default `50_000`), emitting explicit
  `depth_limit` or `node_limit` sentinels on budget exhaustion rather than
  risking unbounded memory growth.
- **Scope-safe DAG rendering** (`src/morph/reverse/kernel_certificate.py`):
  `_render_kernel_expr_dag` tracks `free_bvars` per postorder DAG node, hoists
  only closed repeated subterms (`free_bvars == ∅`) into `let` bindings so open
  de Bruijn variables are never captured, and enforces `max_emitted_bytes`
  (default `10_000_000`) fail-closed.

---

## 3. Trust Boundaries and Fail-Closed Hazard Gating

MORPH separates distinct certification states in `TrustStages` (forward) and
`ReverseTrustLedger` (reverse):

1. **Parsed / Extracted**: source or `Lean.ConstantInfo` was read cleanly.
2. **Statement Preserved / Decoded**: De Bruijn alpha-equivalence or reverse
   decoding succeeded without opaque placeholders.
3. **Hazard Gate** (`reverse_pipeline._has_certification_fragment_hazard`):
   declarations containing `Nat.card`, `Fintype.card`, `TensorProduct.tmul`,
   `LinearMap.rTensor`, `Ideal.span`, typed map applications, or uninterpreted
   `LeanExprSyntaxNode` retain explicit hazards and **cannot** claim
   `statement_semantically_certified` without exact kernel replay.
4. **Serialized Wire Certificate** (`serialized_wire_certificate`): for closed
   `Nat`/`Fin`/`Pi` terms, Lean's `MorphSerializedWire.certifyClosedWireWithBinding`
   independently checks canonical JSON bytes against `certificate_source_semantics`.
5. **Kernel Verified / Replay Certified**:
   - Forward: Lean 4 kernel accepts the emitted theorem with clean axioms.
   - Reverse (`roundtrip=True`): `reconstruct_and_kernel_check` re-extracts from
     a pinned workspace source file, verifies digest/statement/dependency/axiom
     bindings, replays the reconstructed proof in Lean 4, and validates every
     receipt (`validate_kernel_receipt`). Replay is explicitly labeled as proof
     replay, never independent synthesis.

---

## 4. Profiles and CLI

- **`lean-core` profile**: uses the repository's pinned Lean 4 toolchain
  (`lean-toolchain`: `leanprover/lean4:v4.36.0`) and `Morphed` library with no
  external Mathlib dependency.
- **`lean-mathlib` profile**: resolves a compatible local Mathlib checkout via
  `MORPH_MATHLIB_DIR` / `MORPH_LEAN_WORKSPACE` (`src/morph/env_config.py`).
- **CLI entry point**: `./morph` (`src/morph/cli.py`), supporting `compile`,
  `verify`, and reverse decompilation commands. See [quickstart.md](quickstart.md)
  and [reproducibility.md](reproducibility.md).
