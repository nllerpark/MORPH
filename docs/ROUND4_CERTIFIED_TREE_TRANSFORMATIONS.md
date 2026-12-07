# MORPH Round 4 — Certified Binding-Aware Tree Transformations

**Epistemic Status**: `VERIFIED THEOREM` (`src/lean/MorphDiscourse.lean`) + `IMPLEMENTED ALGORITHM` (`src/morph/semantics/tree_transducer.py`)

## 1. Eliminating Variable Capture via De Bruijn Tree Transducers

Naive name-based AST rewriting risks silent variable capture when moving or normalizing terms under quantifiers (`∀`, `∃`, `λ`). Round 4 introduces nameless De Bruijn ASTs (`DBExpr`, `DBProp`) both in Lean 4 (`src/lean/MorphDiscourse.lean`) and Python (`src/morph/semantics/tree_transducer.py`).

**`VERIFIED THEOREM` (`Morph.Discourse.transduceExpr_preserves_denotation`)**:
For every De Bruijn expression `e : DBExpr` and environment `env : List Int`:
$$\llbracket \mathrm{transduceExpr}(e) \rrbracket_{\mathrm{env}} = \llbracket e \rrbracket_{\mathrm{env}}.$$

**`VERIFIED THEOREM` (`Morph.Discourse.transduceProp_preserves_denotation`)**:
For every De Bruijn proposition `p : DBProp` and environment `env : List Int`:
$$\llbracket \mathrm{transduceProp}(p) \rrbracket_{\mathrm{env}} \iff \llbracket p \rrbracket_{\mathrm{env}}.$$

Both theorems are machine-checked in Lean 4 with zero `sorry` and zero custom axioms, covering algebraic identity elimination (`e + 0 → e`, `0 + e → e`, `e * 1 → e`, `1 * e → e`), comparison orientation normalization (`a > b → b < a`, `a >= b → b <= a`), and binder-preserving recursion under quantifiers (`∀`, `∃`).

## 2. Frontend-to-IR Validation Certificate & Explicit TCB Boundary

`build_frontend_transducer_certificate(source_text, ast_thm, ir)` emits a `FrontendTransducerCertificate` on every compilation run containing:
- `source_sha256`: SHA-256 digest of exact source text
- `ast_debruijn_hash`: SHA-256 digest of alpha-invariant, transducer-normalized De Bruijn statement from parsed `TheoremAST`
- `ir_debruijn_hash`: SHA-256 digest of alpha-invariant, transducer-normalized De Bruijn statement from lowered `ProofIR`
- `transducer_preserves_statement`: boolean assertion `ast_debruijn_hash == ir_debruijn_hash`

### Explicit Trusted Computing Base (TCB) Accounting
Round 4 does **not** falsely claim that Python's `ast.parse` or regex character lexing is verified inside Lean. The trust boundary is explicitly partitioned:
1. **Verified inside Lean 4 kernel**: Target proof term, axiom cleanliness, independent `P ↔ Q` certificate (`MorphCertValidator.lean`), De Bruijn transducer soundness (`MorphDiscourse.lean`), scheduling invariance (`MorphScheduling.lean`).
2. **Hash-verified across Python pipeline**: `TheoremAST → DeBruijn → ProofIR` statement equality (`FrontendTransducerCertificate`) and cross-frontend alpha-invariance (`Python == TeX == Discourse`).
3. **Minimal unverified TCB**: Character-level surface lexing / Python `ast.parse` / TeX tokenizer (audited independently by `independent_oracle.py`, which renders the theorem statement directly from source AST without touching the main IR/emitter path).
