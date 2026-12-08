# Round 8 M3 — Certified Non-Scalar Mathematical Fragment (Exact 2×2 Matrices)

**Date**: 2026-12-09 · **Obligation**: OB-R4-02 (advanced — *not* fully discharged) ·
**Commit**: Round 8 M3 (local) · **Verification**: actual Lean 4.36.0 kernel

## 1. Mission and scope

Round 7 left `OB-R4-02` open: matrix (and abstract-space) theorems certified only
through the kernel-checked `P_oracle ↔ Q_emitted` statement equivalence and the
`#check` elaborated-type audit — never through a deep denotational model. Round 8
M3 closes the **matrices instance** of that obligation by extending the certified
translation-validator architecture to a genuinely non-scalar fragment:

- **New Lean module** `src/lean/MorphMatrixCert.lean` (19th module; `lake build
  Morphed` → 40 jobs, 0 errors/warnings): an independent compositional model of
  exact 2×2 matrices, a fragment syntax, name-erased certificates, an executable
  `decide`-able validator, and machine-checked soundness theorems with **zero
  `sorry` and zero custom axioms**.
- **Python integration**: `MatrixCertificateBundle` +
  `build_matrix_translation_certificate` (`src/morph/passes/cert_builder.py`),
  kernel-obligation emission (`src/morph/backend/lean_emitter.py`), pipeline
  wiring (`src/morph/pipeline.py`), and reverse decoding of `Morph.Mat2.*` heads
  (`src/morph/reverse/expression_decoder.py`).

Levels B–D of the Round 7 plan (linear maps, normed/Hilbert spaces, filters,
measures) remain **open**; this fragment is deliberately small and fully
certified rather than broad and uncertified.

## 2. The independent semantic model (M3a)

`Morph.MatCert` (namespace in `src/lean/MorphMatrixCert.lean`) defines:

| Component | Definition | Role |
|---|---|---|
| `Mx4 α` | 4-field structure, entrywise `mxAdd/mxSub/mxMul/mxTranspose/mxTrace/mxDet` | Independent model — deliberately **not** `Morph.Mat2` and deliberately without `DecidableEq` |
| `MatExpr α` | `mvar, madd, msub, mmul, mtr` (no literals in v1) | Fragment syntax, parametric in entry type |
| `ScalExpr α` | `sdet, strace, sadd, smul` (no literals, no subtraction in v1) | Scalar fragment over matrices |
| `MatProp α` | `meq, seq, notP, andP, orP, impP, iffP, forallMat` | Proposition fragment; `forallMat x body` binds a matrix variable |
| `denoteMat/denoteScal/denoteMatProp` | Compositional denotation over `MatEnv α := String → Mx4 α` | Mathematics: every syntax node has an environment-dependent meaning |
| `MatSemanticallyEquivalent src tgt` | `∀ ρ, denoteMatProp ρ src ↔ denoteMatProp ρ tgt` | **Direct semantic bi-implication — never defined in terms of validation** (non-circularity) |
| `MatExprCert/ScalExprCert/MatPropCert/MatStmtCert` | Monomorphic (no `α`), name-erased certificates | Produced by the untrusted compiler |
| `validateMatExprCert/validateScalExprCert/validateMatPropCert/validateMatStmtCert` | Pure structural `Bool` matching, no entry-type computation | `decide`-able executable validator |
| `noBinderCapture bm xs xt` | `bm.all (fun e => e.1 == xs ∨ e.2 ≠ xt)` | Binder-capture guard |

### 2.1 The two-environment soundness design (load-bearing)

The recursive soundness theorems
(`validateMatExprCert_sound`, `validateScalExprCert_sound`,
`validateMatPropCert_sound`) carry **two environments** `ρs ρt` plus a
`MatEnvAgrees bm ρs ρt` hypothesis:

```lean
def MatEnvAgrees {α} (bm : List (String × String)) (ρs ρt : MatEnv α) : Prop :=
  ∀ x y, bm.lookup x = some y → ρs x = ρt y
```

A single shared environment would be **unsound** for binder chains: with
`bm = [(a,b), (b,c)]`, the propositions `meq a b` and `meq b c` would validate
against each other while denoting different equations. The agreement hypothesis
together with the kernel-checked `matEnvAgrees_cons` is exactly what makes
rename chains sound. Only the top-level statement is single-environment
(`bm = []` makes agreement vacuous), mirroring the scalar architecture.

### 2.2 Binder correspondence from structure (positive discovery)

`validateMatPropCert` derives the binder correspondence from the shared
`forallMat` structure itself — the certificate is name-erased, so **renamed
target binders validate positively** (`∀A∀B∀C. …` ↔ `∀X∀Y∀Z. …` with the same
certificate). This is a feature, not a gap: it is pinned by kernel tests
(`test_renamed_binder_validate_positively`, `test_pure_renaming_is_not_capture`).
Capture is rejected: the target's inner binder shadowing an already-mapped
target name (`∀X∀X. X = X`, true by shadowing, vs `∀A∀B. A = B`, false) fails
`noBinderCapture` and the kernel refuses the certificate
(`test_capture_attempt_rejected_by_kernel`).

### 2.3 Faithful bridge to the runtime type

`mat2OfMx4`/`mx4OfMat2` convert between model and runtime matrices; rfl
correspondence lemmas (`mat2OfMx4_mxAdd` … `mat2OfMx4_mxDet`), a manual
`mat2_ext`, and `evalMat2/evalScal2` with
`evalMat2_eq_denoteMat`/`evalScal2_eq_denoteScal` establish that evaluating the
fragment with the **runtime** `Morph.Mat2` operations computes exactly the
independent model's denotation. `evalMat2_eq_denoteMat` is **axiom-free**;
`evalScal2_eq_denoteScal` and `mat2_ext` use `[propext]`.

## 3. Axiom profile (policy-conformant)

The certificate theorems (`*_mat_cert_valid` via `decide`,
`*_mat_sem_equiv`) depend on `[propext, Classical.choice, Quot.sound]`.
Isolated-source investigation (`/tmp/r8_m3_axiom_isolate.lean`, scalar parity
check `/tmp/r8_m3_scalar_parity.lean`) shows this profile comes from **Lean core
`String` `BEq`/`List.lookup` reduction** — even `("A" == "A") = true` by
`decide` exhibits `Classical.choice` — and the scalar `validateStmtCert`
obligations show the **exact same profile**. The matrix fragment therefore adds
**nothing new** to the trusted axiom set, which matches the project policy
(`CONTRIBUTING.md`: standard set = `{propext, Classical.choice, Quot.sound}`;
`MorphJustification`, the 17th module, already shipped with `Classical.choice`).
No `sorryAx`, no `sorry`, no custom axioms anywhere in the module.

## 4. Python integration (M3b)

### 4.1 Certificate builder (`src/morph/passes/cert_builder.py`)

`build_matrix_translation_certificate(src_ast, tgt_ir)` walks
`src_ast.to_statement_prop()` and `tgt_ir.closed_statement()` in parallel:

- **Binders**: every `Quantifier` must be `forall` over `Mat2Type` with
  *exactly equal* entry types; the first binder fixes the shared entry type
  (`Int`/`Nat`/`Rat` only in v1). Source and target binder names may differ.
- **Equalities**: `Compare(op = eq)` resolves to `.meq` (matrix–matrix) or
  `.seq` (scalar–scalar via det/trace) by fragment type inference
  (`_frag_type`); mixed matrix/scalar equalities and all other relation
  operators are outside the fragment.
- **Expressions**: entrywise `+ - *` → `.madd/.msub/.mmul`; `transpose` →
  `.mtr`; `det/trace` → `.sdet/.strace`; scalar `+ *` → `.sadd/.smul`.
  Variables resolve through the binder environments; entry types must match
  exactly on both sides.
- **Propositions**: `and/or/implies/iff` → `.andP/.orP/.impP/.iffP`
  (assumption folding uses `.impP`); `not` → `.notP`.

`None` from any builder means **"outside the certified fragment"** — never "the
statement is false" — and the bundle carries an explicit reason string.

### 4.2 Emission (`src/morph/backend/lean_emitter.py`)

When the matrix bundle is supported (lean-core profile only), the emitted file
imports `MorphMatrixCert` and contains five kernel-checked declarations:

```lean
def <name>_mat_src : Morph.MatCert.MatProp <Elem> := <src_lean>
def <name>_mat_tgt : Morph.MatCert.MatProp <Elem> := <tgt_lean>
def <name>_mat_cert : Morph.MatCert.MatStmtCert := <cert_lean>
theorem <name>_mat_cert_valid :
    Morph.MatCert.validateMatStmtCert <name>_mat_src <name>_mat_tgt <name>_mat_cert = true := by
  decide
theorem <name>_mat_sem_equiv :
    Morph.MatCert.MatSemanticallyEquivalent <name>_mat_src <name>_mat_tgt :=
  Morph.MatCert.validateMatStmtCert_sound _ _ _ <name>_mat_cert_valid
```

The `MorphMatrixCert` import is emitted **only when the matrix fragment
applies** — scalar-only output is byte-identical to Round 7 (pinned by
`test_scalar_cert_still_supported_matrix_unsupported`).

### 4.3 Pipeline (`src/morph/pipeline.py`)

The matrix bundle is built next to the scalar bundle (the two fragments are
disjoint in practice), passed to the emitter, carried on
`CompilationResult.matrix_certificate` (+ `to_dict`), and extends
`equivalence_certified`:

```python
if ver_res.succeeded and (cert_bundle.supported or matrix_bundle.supported or oracle_stmt is not None):
```

This is sound because the matrix obligations live **in the same compiled
file**: a failing `decide` makes `ver_res.succeeded` false, and a passing
`decide` plus the kernel-checked `validateMatStmtCert_sound` yields
`MatSemanticallyEquivalent` — the certification is kernel-enforced, not
trust-claimed.

### 4.4 Tactic-sequence fix (`try grind`)

`_tactic_for_matrix` appends `try grind` after the entrywise `simp only` pass.
Motivation: for identities the `simp` pass already closes (e.g.
`transpose (transpose A) = A`), a bare trailing `grind` failed with "no goals
to be solved". Kernel-verified properties of the fix: `try grind` skips when
no goals remain, and a genuinely unproven goal still leaves unsolved goals and
fails verification (checked directly: `example : (1 : Int) = 2 := by try grind`
errors with `unsolved goals ⊢ 1 = 2`).

### 4.5 Reverse decoding (`src/morph/reverse/expression_decoder.py`)

- `_decode_type`: `Morph.Mat2 <elem>` → `Mat2Type(elem)` (alongside the
  existing `Matrix (Fin 2)` → `Mat2Type` path).
- `decode_expr`: `Morph.Mat2.det/trace/transpose` → `CallExpr("det"/"trace"/
  "transpose")`; `Morph.Mat2.mk a b c d` → `CallExpr("mat2", (a,b,c,d))`
  (implicit entry-type argument tolerated via last-four-args extraction).

Round-trip probe: `mt_det_transpose` and `mt_trace_id` decompile to
`fully_decoded=True` conclusions `det(transpose(A)) = det(A)` and
`trace(mat2(1,0,0,1)) + trace(A) = trace(A) + 2`, both reaching
`PROVED / ROUND_TRIP_VERIFIED` with clean axioms.

## 5. Fragment boundary (v1, explicit)

**Supported**: `Mat2[Int/Nat/Rat]` binders; entrywise `+ - *`; `transpose`;
`det`; `trace`; scalar `+ *` over det/trace results; matrix and scalar
equalities; `and/or/not/implies/iff`; `forall` binders (including assumption
folding via `impP`).

**Explicitly unsupported** (honest reason strings, never silent): matrix
literals (`mat2(...)`); general dimensions (`Matrix[3, …]`); mixed entry types
(rejected earlier at typecheck with `MATRIX_ELEMENT_TYPE_MISMATCH`); scalar
literals (`trace A + 1`); scalar subtraction; bare scalar binders inside
matrix statements; `Real`/`Complex` entries (require additional field
infrastructure); subspaces, linear maps, finite sums, analytic functions;
`conj_transpose`; matrix `≠` (no `noteP` mapping in v1).

## 6. Kernel verification results (actual Lean 4.36.0)

**Positive identities** (all `PROVED`, matrix certificates kernel-verified —
`decide` obligations discharged inside the compiled file):

| Identity | Certificate shape |
|---|---|
| `(A + B) * C = A * C + B * C` | `forallMat³ (meq (mmul (madd .mvar .mvar) .mvar) (madd (mmul .mvar .mvar) (mmul .mvar .mvar)))` |
| `det (A * B) = det A * det B` | `forallMat² (seq (sdet (mmul .mvar .mvar)) (smul (sdet .mvar) (sdet .mvar)))` |
| `trace (A + B) = trace A + trace B` | `forallMat² (seq (strace (madd .mvar .mvar)) (sadd (strace .mvar) (strace .mvar)))` |
| `transpose (transpose A) = A` | `forallMat (meq (mtr (mtr .mvar)) .mvar)` |
| `det (transpose A) = det A` | `forallMat (seq (sdet (mtr .mvar)) (sdet .mvar))` |
| `A * B = B * A → det (A * B) = det (B * A)` | `forallMat² (impP (meq (mmul .mvar .mvar) (mmul .mvar .mvar)) (seq (sdet (mmul .mvar .mvar)) (sdet (mmul .mvar .mvar))))` |
| `trace (A + B) = trace (B + A)` over `Mat2[Nat]` | `forallMat² (seq (strace (madd .mvar .mvar)) (strace (madd .mvar .mvar)))`, `elem = Nat` |

**Kernel adversarial controls** (all behave as required):

- corrupted certificate (`.msub` where `.mmul` required) → `decide` rejects
  (`= true` fails; `= false` validates);
- mutated statement (RHS summands reordered to a non-equivalent shape) →
  rejected;
- binder capture (`∀X∀X. X = X` true-by-shadowing vs `∀A∀B. A = B` false) →
  `noBinderCapture` rejects;
- pure renaming (`A,B → X,Y`) → validates positively (sound correspondence).

**M3a standalone controls** (`/tmp/r8_m3_lean_check.lean`, `lake env lean`):
all positive/negative controls passing, including the distributivity,
determinant-multiplicativity, and trace-additivity certificate families, the
renamed-binder positive control, and the concrete bridge examples
(`evalMat2_eq_denoteMat` axiom-free).

## 7. Honest positioning

- The v1 matrix certificate is a **structural mirror** of the source/target
  propositions: it certifies that the emitted statement and the source statement
  denote the same mathematical content under the independent `Mx4` model, via
  the faithful bridge to `Morph.Mat2`. It does **not** certify any internal
  proof structure (that remains the `stmt_iff` + elaborated-audit + tactic path).
- The fragment's value is threefold: (1) an **independent kernel-checked
  denotational model** of exact 2×2 matrices (first non-scalar instance of the
  `MorphCertValidator` architecture); (2) a **faithful bridge** to the runtime
  type with rfl correspondences; (3) a **drift regression guard** — any mutation
  of the emitted statement makes the `decide` obligation fail in the kernel.
- **OB-R4-02 is advanced, not discharged.** Hilbert spaces, filters, measures,
  and abstract Mathlib spaces (the full obligation text) remain open; matrix
  literals, `Real`/`Complex` entries, and general dimensions are explicit
  unsupported cases, not oversights.

## 8. Regression coverage

`tests/test_round8_matrix_certification.py` — **22 tests**:

- `TestMatrixForwardCertification` (7): the positive identities above, each
  asserting `PROVED`, `supported=True`, exact certificate shape, and the full
  trust chain (`kernel_verified`, `semantically_certified`).
- `TestMatrixHonestBoundaries` (5): 3×3, matrix literals, mixed entries
  (typecheck rejection), scalar literals, bare scalar binders — all with
  explicit reasons; scalar-literal case demonstrates honest layering (oracle
  path proves, deep matrix certificate refuses).
- `TestMatrixKernelAdversarial` (6): valid/corrupted/mutated/capture/renaming
  kernel `decide` controls + pure-renaming positive control.
- `TestMatrixReverseDecoding` (3): `Morph.Mat2.*` head decoding, `Mat2Type`
  binder typing, `mat2` literal decoding, round-trip `PROVED`.
- `TestScalarPathUnaffected` (1): scalar certificate unchanged; no
  `MorphMatrixCert` import in scalar-only output.

Suite status after M3: see `CHANGELOG.md` (Round 8 M3 entry) and
`PROOF_LEDGER.md`.
