# MORPH Round 6 — Trust Boundary Closure Map

**Epistemic Status**: `ANALYSIS` — every entry below was checked against actual
source code and actual kernel runs during the Round 6 session, not against prior
reports.

This document maps **every remaining gap** between the nine stages of the
bidirectional pipeline (mission §3), stating for each boundary what is
*formally verified*, *independently validated*, *experimentally tested*,
*trusted*, and *unsupported*. Correctness is never defined as "successful
compilation": each stage's validation mechanism is named explicitly.

---

## 1. Boundary Map (Forward Direction)

### B1. Raw source text → parsed syntax
- **Formally verified**: nothing (character-level lexing/parsing is in Python).
- **Independently validated**: `FrontendTransducerCertificate` De Bruijn AST→IR
  hashing; TeX/Python/discourse parsers reject malformed input with source-mapped
  diagnostics (`DISCOURSE_PROP_SYNTAX`, `UNKNOWN_TYPE`, `UNRECOGNIZED_DISCOURSE`).
- **Experimentally tested**: Round 3 12-category mutation suite (12/12 detected);
  Round 6 grammar-parity test (`Have` marker accepted identically by the forward
  frontend and the Lambek+DRT rich re-parser).
- **Trusted**: Python `ast.parse`, the TeX tokenizer, and the discourse line
  classifiers. **This remains the largest TCB surface** (OB-R4-01, unchanged).
- **Unsupported**: unrestricted prose outside the controlled lexicon.

### B2. Parsed syntax → mathematical semantics
- **Formally verified**: abstract-fragment properties only
  (`Morph.Metatheory.statement_preservation`, `frontend_independence` — these
  model a separate abstract fragment and do **not** mechanize the Python
  frontend; per `docs/ROUND1_AUDIT.md`).
- **Independently validated**: bidirectional typechecker (`passes/typecheck.py`):
  type inference, division-obligation detection (`DIVISION_NONZERO_OBLIGATION`),
  quantifier-scope ambiguity (`QUANTIFIER_SCOPE_AMBIGUITY`), `Nat` truncation
  hazards, variable shadowing/capture, vacuous-assumption detection, and
  **live-environment theorem resolution** — a `By theorem <name>` reference that
  does not resolve in the active profile now fails with `UNKNOWN_THEOREM`
  (Round 6: the `lean-mathlib` registry resolves against the live Mathlib
  environment or fails honestly; it can no longer emit `Morph.*` names into a
  Mathlib-workspace target).
- **Experimentally tested**: Round 6 test_06 (corrupted `By theorem` justification
  proposition → never `PROVED`, ERROR diagnostics), test_07 (registry profile
  separation), Round 3 adversarial suite.
- **Trusted**: the typechecker's own inference rules (Python).
- **Unsupported**: dependent type families beyond the modeled fragments.

### B3. Mathematical semantics → typed proof IR
- **Formally verified**: `MorphDiscourse.transduceExpr_preserves_denotation` /
  `transduceProp_preserves_denotation` (binding-aware De Bruijn transducers);
  `MorphScheduling` invariance theorems for the IR-level dependency graph.
- **Independently validated**: SSA scoped-IR construction with cycle detection and
  topological scheduling (`ir.py`, `passes/dependency.py`).
- **Experimentally tested**: Round 4 ablations (DAG sharing −40…−50% IR nodes;
  context-pressure scheduling −14…−20% live context, admissibility preserved and
  Lean-verified).
- **Trusted**: Python lowering (`passes/lowering.py`).

### B4. Typed proof IR → generated Lean source
- **Formally verified**: nothing directly (emitter is Python).
- **Independently validated**: scope-aware emission with line-level `SourceMap`;
  `security.py` blocks raw Lean injection (`sorry`, `admit`, `:= by`, `#eval`,
  `unsafe`, path traversal); **Round 6**: the emitter never emits a
  `MorphRuntime`-local name under `lean-mathlib` (profile separation) and appends
  the registry-verified module import for every resolved theorem reference.
- **Experimentally tested**: Round 1–5 benchmark corpora (0 forbidden constructs);
  Round 6 test_01/test_02 (emitted `By theorem sq_nonneg(...)` / `Since <nonzero>`
  chains elaborate and verify in the real kernel).
- **Trusted**: tactic-selection heuristics (`_select_tactic`,
  `_select_mathlib_tactic`) — **kernel-adjudicated, never self-certifying**: a
  wrong tactic yields a Lean error and an `OPEN` status, never a silent success.
- **Unsupported**: — (all selections are honest failures when wrong).

### B5. Generated Lean source → elaborated Lean expressions
- **Formally verified**: the Lean 4 elaborator itself (existing kernel-adjacent
  component; not MORPH code).
- **Independently validated**: `extract_elaborated_type` re-reads `#check @<thm>`
  from the actual compiler output; `TARGET_ELABORATED` requires `returncode == 0`
  **and** an extracted elaborated type.
- **Experimentally tested**: every compiled benchmark in Rounds 1–5.
- **Trusted**: nothing beyond the elaborator's own correctness.
- **Unsupported**: —.

### B6. Elaborated expressions → verified proof objects
- **Formally verified**: **the existing Lean 4 kernel** — the single source of
  truth. `KERNEL_VERIFIED` requires a clean `#print axioms` audit.
- **Independently validated**: forbidden-token/axiom auditor
  (`audit_lean_source_and_output`) — catches `sorryAx`, `admit`, custom axioms,
  and forbidden constructs in *output*, independent of exit code. **Round 6 audit
  finding**: Lean's error recovery inserts `sorryAx` into a declaration when a
  tactic block fails; the auditor detects this and the pipeline reports `OPEN`
  (reproduced directly: `elem_07`-style corrupted artifact depended on
  `[propext, sorryAx, Classical.choice, Quot.sound]` → `FORBIDDEN_AXIOM`). The
  trust model held; the defect was that a *broken* artifact could be emitted at
  all (fixed by B2/B4 profile separation).
- **Experimentally tested**: 104-declaration Round 5 benchmark + all Round 6
  round-trip runs (10/10 kernel-verified).
- **Trusted**: the Lean kernel (by design — it is the verification backend).
- **Unsupported**: —.

### B7. Verified proof objects → semantic certification of the statement
- **Formally verified**: `Morph.Cert.validateStmtCert_sound` (non-circular
  independent source/target denotational semantics over exact rationals,
  binder-capture check) for the mechanized scalar/FOL fragment; kernel-checked
  `P_oracle ↔ Q_emitted` (`independent_oracle.py`) and `_cert_valid := by decide`
  for all compiled theorems.
- **Independently validated**: alpha-canonical statement-preservation checker;
  **Round 8 M3 (OB-R4-02 partial discharge)**: exact 2×2 matrix theorems over
  `Mat2[Int/Nat/Rat]` now carry a deep denotational certificate —
  `Morph.MatCert.validateMatStmtCert_sound` (independent `Mx4` compositional
  model, two-environment `MatEnvAgrees` soundness, `noBinderCapture` guard,
  faithful rfl bridge to `Morph.Mat2`) with kernel-enforced
  `_mat_cert_valid := by decide` + `_mat_sem_equiv` obligations emitted in the
  same compiled file (`src/lean/MorphMatrixCert.lean`; 22 tests;
  `docs/ROUND8_NONSCALAR_CERTIFICATION.md`). Abstract-space theorems still
  relying on the kernel-checked `stmt_iff` + elaborated-type audit: Hilbert
  spaces, measures, topological filters, general dimensions (OB-R4-02
  remainder, **still open**).
- **Experimentally tested**: Round 4 Arm G ablation — disabling certification let
  4/8 passing proofs silently drift from the target statement (demonstrating the
  certification is load-bearing, not decorative).
- **Trusted**: Python orchestration outside `MorphCertValidator.lean`'s mechanized
  scalar fragment.
- **Unsupported**: deep semantic certificates for abstract Mathlib spaces.

### B8. Semantic certification → reconstructed mathematical derivation (reverse)
- **Formally verified**: `Morph.Decomp.proof_decompilation_soundness`,
  `decompile_scope_preservation`; `Morph.Reverse.decodeLeanExpr_sound` /
  `unsupported_never_approximated` (mechanized scalar+FOL fragment).
- **Independently validated**: **Round 6 (OB-R5-02/OB-R5-04 closure)**:
  - a structural trace consisting solely of an opaque tactic-certificate wrapper
    (`le_of_not_gt`, `of_eq_true`, `id`, `congrArg`) is no longer accepted as an
    exact reconstruction when kernel `proof_deps` evidence a certificate family;
    the family reconstruction supersedes it, honestly labeled
    `CERTIFIED_ALTERNATIVE_DERIVATION`;
  - sum-of-squares reconstruction requires a **structural** two-variable AM-GM
    match (association/commutativity-aware), proven *necessary* by kernel-checked
    counterexample J3 (`Morph.Just.loose_fragment_not_inferential`);
  - a bare `Therefore <goal>. QED.` is **never** emitted without either explicit
    justified step lines or an honest derivation note; incomplete justifications
    record `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` in the trust ledger.
- **Experimentally tested**: Round 5 19-category reverse mutation suite (19/19);
  Round 6 test_03 (non-matching SOS goal → no fabricated chain), test_04 (no
  vacuous QED), test_05 (kernel-adjudicated alternative derivation with recorded
  obligation).
- **Trusted**: the Python proof-term walker's structural pattern matching outside
  the mechanized fragment; tactic-family *detection* heuristics (evidence-based on
  kernel `proof_deps`, never on theorem names alone).
- **Unsupported**: `aesop`/`simp`/`grind` deep traces beyond `value_depth=16`
  (OB-R5-04); case-split branch structure in controlled discourse (Round 6 note
  path, recorded as obligation OB-R6-02).

### B9. Reconstructed derivation → generated TeX/discourse exposition
- **Formally verified**: `Morph.SemGen.semantic_generation_soundness` (generation
  from a derivation); `Morph.ExpComp.elimUnused_sound` /
  `eqChain_compression_sound` (compression preserves derivations).
- **Independently validated**: **non-circular re-parse verification** — generated
  controlled discourse is re-parsed by the independent Lambek+DRT engine and its
  alpha-invariant De Bruijn statement hash is compared against the decoded Lean
  statement (`EXPOSITION_SEMANTICALLY_CERTIFIED` requires this hash match);
  **Round 6**: the Lambek grammar gained the `Have` marker so all emitted chain
  lines are re-parseable (parity test_08); TeX/Markdown render derivation notes
  explicitly instead of an unjustified "Therefore …" closing.
- **Experimentally tested**: Round 5 compression ablation (−44.57% steps, PRISM
  sufficiency unchanged at 0.9979); Round 6 test_01/test_02 (full explicit chains
  re-parse and round-trip).
- **Trusted**: TeX emission formatting (mathematical content is hash-checked, not
  the layout).
- **Unsupported**: human-comprehension claims (OB-R5-05 — no human study).

## 2. Boundary Map (Round-Trip Path, mission §4E)

`Lean → Semantic IR → TeX → Semantic IR → Lean` is implemented as
`Lean → D_Lean → derivation → controlled discourse → (re-parse hash) → forward
MORPH → Lean kernel`. Round 6 verification: **10/10** Round 5 round-trip targets
reach `ROUND_TRIP_VERIFIED` (was 8/10), with the two previously open targets now
carrying *explicit* justification chains rather than obligations alone.

## 3. Status Lattice Discipline (mission §10)

The seven-way lattice is preserved and **never collapsed**:
`KERNEL_VERIFIED`, `SEMANTICALLY_CERTIFIED`, `DERIVATION_CERTIFIED`,
`ROUND_TRIP_VERIFIED`, `PARTIAL_EXPOSITION`, `OPEN`, `UNSUPPORTED` map onto the
12-state `ReverseStatus` lattice and the 5-stage forward trust boundary. Round 6
adds one refinement: a round-trip may legitimately pass as a **kernel-checked
alternative derivation** (mission §4E allows a different final proof) while the
*derivation-fidelity* gap is still recorded in `unresolved_obligations` — the two
facts are reported independently, never merged.

## 4. Remaining Trusted Computing Base (honest summary)

1. Lean 4 kernel + elaborator (by design — the verification backend).
2. Character-level surface lexing/parsing in Python (B1) — OB-R4-01.
3. Python orchestration outside the mechanized `MorphCertValidator` scalar
   fragment (B3, B4, B7) — OB-R4-02 for abstract spaces (the exact 2×2 matrix
   instance moved into the mechanized fragment in Round 8 M3; Hilbert spaces,
   filters, measures remain).
4. Tactic-family detection heuristics in reverse reconstruction (evidence-based on
   kernel `proof_deps`; every reconstructed step is labeled with its
   `ReconstructionKind`, and round-trips are kernel-adjudicated).
5. Import-candidate coverage for live resolution (B2): a live Mathlib name
   reachable only through an import outside the candidate set fails honestly
   (`UNKNOWN_THEOREM`), never fabricates — OB-R6-03 (discharged in Round 8 M4:
   a persistent version-keyed theorem index over the live environment —
   504,733 theorems, unsafe names skipped and counted — now supplies the
   declaring module for exact-name verification and whole-environment search;
   every indexed name still comes from the live `Lean.Environment` and the
   kernel remains the backstop; `MORPH_NO_ENV_INDEX=1` restores this
   Round-6 behavior exactly; `docs/ROUND8_MATHLIB_SEMANTIC_LINKER.md`).