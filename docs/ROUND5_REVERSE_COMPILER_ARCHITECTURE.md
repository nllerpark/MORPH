# MORPH Round 5 — Bidirectional Reverse Compiler Architecture

**Epistemic Status**: `IMPLEMENTED ALGORITHM` + `VERIFIED THEOREM` (Lean 4)

## 1. Unified Bidirectional Architecture

Round 5 extends MORPH from a forward mathematical compiler into a **bidirectional mathematical language infrastructure** sharing a single AST (`src/morph/ast_nodes.py`), type system (`src/morph/types.py`), Typed Proof IR (`src/morph/ir.py`), De Bruijn transducer (`src/morph/semantics/tree_transducer.py`), Montague semantics (`src/morph/linguistics/compositional_semantics.py`), and DRT context (`src/morph/linguistics/discourse_context.py`):

```
Human Mathematical Language (Python / TeX / Controlled Discourse)
                          ↕  (Forward: parse_python/tex/rich_discourse | Reverse: semantic/discourse_generation + tex_emitter)
         Mathematical Linguistics (Lambek + Montague + DRT)
                          ↕
           Common Mathematical Semantic IR & De Bruijn Hash
                          ↕  (Forward: lower + certify + emit_lean | Reverse: D_Lean + proof_term_decoder + compress_derivation)
                Lean 4 Source & Compiled Modules
                          ↕
       Existing Lean 4 Compiler & Kernel (`Lean.Environment`)
```

## 2. Strictly LLM-Independent Deterministic Reverse Pipeline (`src/morph/reverse/reverse_pipeline.py`)

Every stage of `MorphReverseCompiler` is 100% deterministic and requires **zero LLM inference**:
1. **Lean Environment Extraction** (`src/morph/reverse/lean_environment.py`): Invokes live `lake env lean` metaprogramming (`Lean.Environment`, `ConstantInfo`, `Lean.Expr`, `Lean.collectAxioms`).
2. **Reverse Mathematical Semantics** (`src/morph/reverse/expression_decoder.py`): Decodes elaborated `Lean.Expr` types into shared `TheoremAST` + `TypeclassConstraint` + explicit `semantic_hazards` + explicit `opaque_terms`.
3. **Curry–Howard & Tactic Certificate Decompilation** (`src/morph/reverse/proof_term_decoder.py`, `certificate_decoder.py`): Reconstructs scoped natural-deduction derivations (`ScopedDerivation`) preserving branch-local scopes and labeling each step with its honest `ReconstructionKind`.
4. **Certified Exposition Compression** (`src/morph/exposition/proof_compression.py`): Scope-preserving administrative echo elimination, DAG subproof sharing, and equality-chain fusion.
5. **Reverse Linguistics & Exposition** (`semantic_generation.py`, `discourse_generation.py`, `tex_emitter.py`, `markdown_emitter.py`, `document_builder.py`): Generates canonical round-trippable controlled discourse, human-readable prose, and Levels 1–6 TeX/Markdown documents.
6. **Independent Certification, PRISM Audit & Synchronization** (`exposition_metrics.py`, `synchronization.py`): Re-parses generated controlled discourse via Round 4's forward parser to verify De Bruijn statement hash equivalence, computes PRISM sufficiency & vector human cost, optionally runs true forward Lean kernel round-trip verification (`ROUND_TRIP_VERIFIED`), and embeds `% MORPH_SYNC_MANIFEST`.

## 3. Verification Status Lattice (`src/morph/reverse/status.py`)
Never collapses source kernel truth and exposition fidelity into a single flag:
`LEAN_KERNEL_VERIFIED`, `STATEMENT_EXTRACTED`, `STATEMENT_SEMANTICALLY_CERTIFIED`, `PROOF_TERM_EXTRACTED`, `DERIVATION_RECONSTRUCTED`, `DERIVATION_CERTIFIED`, `CONTROLLED_DISCOURSE_GENERATED`, `EXPOSITION_SEMANTICALLY_CERTIFIED`, `ROUND_TRIP_VERIFIED`, `PARTIAL_EXPOSITION`, `OPAQUE_THEOREM_REFERENCE`, `UNSUPPORTED`.
