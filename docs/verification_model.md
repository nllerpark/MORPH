# MORPH Verification & Trust Model

MORPH enforces strict separation between parsing, semantic checking, kernel verification, and exposition certification. It never collapses source verification and translation/exposition fidelity into a single flag.

## 1. Forward 5-Stage Trust Boundary (`src/morph/diagnostics.py`)
1. **`source_validated`**: Security scan (`security.py`) rejects raw Lean injection, `sorry`/`admit`, floating-point literals, and invalid identifiers; Lambek/Montague parser rejects ambiguous scopes (`QUANTIFIER_SCOPE_AMBIGUITY`) and discharged branch references (`DISCHARGED_HYPOTHESIS_REFERENCE`).
2. **`ir_validated`**: Bidirectional typechecking, semantic hazard audit (`Nat` subtraction, `Int` division, variable shadowing, inconsistent assumptions), attribute grammar checks (`DIVISION_NONZERO_OBLIGATION`), scoped dependency analysis, and zero unresolved proof obligations.
3. **`target_elaborated`**: Emitted Lean 4 file elaborates cleanly under `lake env lean`.
4. **`kernel_verified`**: Lean 4 kernel accepts the proof term and `#print axioms` contains zero `sorryAx` and zero unauthorized custom axioms.
5. **`semantically_certified`**: Statement preservation matches the target specification, the independent elaborated-type audit (`audit_elaborated_lean_type`) passes, and within the certified scalar/FOL fragment Lean's kernel verifies `_cert_valid := by decide` and `_sem_equiv := Morph.Cert.validateStmtCert_sound ...` (plus independent `P_oracle ↔ Q_emitted`).

## 2. Reverse 12-State Status Lattice (`src/morph/reverse/status.py`)
- `LEAN_KERNEL_VERIFIED`: Extracted Lean declaration has clean kernel axioms (`Lean.collectAxioms`).
- `STATEMENT_EXTRACTED`: Elaborated `Lean.Expr` type extracted from `Lean.Environment`.
- `STATEMENT_SEMANTICALLY_CERTIFIED`: Decoded completely into shared Semantic IR with zero opaque terms.
- `PROOF_TERM_EXTRACTED`: Actual proof body `Lean.Expr` recovered from `ConstantInfo`.
- `DERIVATION_RECONSTRUCTED` / `DERIVATION_CERTIFIED`: Scoped natural-deduction derivation built and certified under honest `ReconstructionKind`.
- `CONTROLLED_DISCOURSE_GENERATED` / `EXPOSITION_SEMANTICALLY_CERTIFIED`: Controlled discourse generated and independently re-parsed to the exact same De Bruijn statement hash.
- `ROUND_TRIP_VERIFIED`: Generated controlled discourse recompiled through forward MORPH and verified by Lean 4's kernel.
- `PARTIAL_EXPOSITION` / `OPAQUE_THEOREM_REFERENCE` / `UNSUPPORTED`: Explicitly flags unmodeled constants or unavailable proof bodies (never silently approximated).

## 3. Explicit Trusted Computing Base (TCB)
- Lean 4 compiler & kernel (`lean-core` v4.36.0; optional `lean-mathlib` v4.35.0-rc2).
- Surface character lexing (`ast.parse`, TeX tokenizer, discourse tokenizer) — bounded by `FrontendTransducerCertificate` and `independent_oracle.py`.
- Python reverse-extraction glue (`lean_environment.py`, `expression_decoder.py`) — checked independently per theorem via De Bruijn re-parsing and optional round-trip kernel compilation.
