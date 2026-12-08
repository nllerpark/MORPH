# Round 8 M5a — TeX Proof-Environment Frontend

**Date**: 2026-12-09 · **Commit**: `ed0795a` · **Module**: `src/morph/frontends/tex_frontend.py`
**Tests**: `tests/test_tex_proof_frontend.py` (54 tests) · **Report status**: milestone complete; arms D/F activation remains subject to the frozen benchmark protocol

## 1. Motivation and scope

The Round 7 plan listed TeX frontend parity (arm D) as a pending
implementation. M5a delivers the **TeX proof-environment frontend**: ordinary
mathematical TeX documents containing theorem and proof environments are
compiled through the existing shared Typed Proof IR, the existing Lambek /
Montague / DRT infrastructure, and the existing Lean emitter — no parallel
pipeline, no weakened trust boundary, and **no claim of unrestricted TeX
compilation**.

Supported input shapes:

- **P1 — merged document**: a `theorem` / `lemma` / `proposition` environment
  that uniquely fixes the name, binders, hypotheses, and conclusion, plus a
  bare `\begin{proof}...\end{proof}` environment that contributes proof steps
  only. The theorem environment is the single source of statement truth; the
  proof body may not silently restate or weaken it.
- **P2 — proof-environment-only document**: a `\begin{proof}...\end{proof}`
  whose body is a complete controlled mathematical discourse document with
  inline TeX mathematics (the statement is supplied separately, e.g. via
  `--statement`).

## 2. Mechanisms

| Mechanism | Role |
|---|---|
| Proof-environment locator | Finds theorem/proof environments; rejects ambiguity and malformed structure explicitly (`AMBIGUOUS_TEX`, `STRUCTURE`, `UNSUPPORTED_TEX_ENV`, including titled environments and nested proof environments) |
| Line-preserving proof-line converter | Each supported TeX proof line converts to a controlled discourse line with **line numbers preserved**; IR spans remap through the conversion so every diagnostic points at the original TeX line |
| TeX math surface | `\frac`, `\sqrt`, `\det`, `\mathbb{N/Z/Q/R}`, `\mathrm`, `\operatorname`, subscripts/superscripts with explicit guards; unsupported macros and subscript shapes rejected (`UNSUPPORTED_TEX_MACRO`, `UNSUPPORTED_SUBSCRIPT`, `TEX_FUNC_ARGUMENT_MISSING`) |
| Proposition-form gate | `\to` / `\Rightarrow` / `\iff` at the proof-line level and other unsupported proposition forms rejected explicitly (`UNSUPPORTED_PROPOSITION_FORM`) rather than silently re-interpreted |
| Statement-integrity gates | Theorem-environment vs proof-assumption conflict → `TEX_PROOF_STATEMENT_CONFLICT`; Goal line vs established theorem → `TEX_PROOF_GOAL_MISMATCH`; unreadable/empty proof body → `MISSING_CONCLUSION` (emitted by the shared discourse layer — never a vacuous QED) |
| Brace tightening | Unclosed `{` / stray `}` in proof lines → explicit `UNBALANCED_BRACES` diagnostic with source column and repair hint |
| Discourse lowering | Converted lines are parsed by the shared controlled discourse frontend (`UNRECOGNIZED_DISCOURSE`, `MISSING_CONCLUSION` originate there), so DRT scope, discharge, and attribute-grammar gates apply unchanged |

## 3. Certification boundary

The frontend emits a `FrontendTransducerCertificate`
(`src/morph/passes/tree_transducer.py`): the AST→IR De Bruijn hash of the
compiled statement and the transducer-preservation flag
(`transducer_preserves_statement`) are checked against
`independent_oracle.py`. This is **fragment-level** certification of the
AST→IR stage. The surface-lexing trusted computing base (OB-R4-01) is
**unchanged and remains open**: character-level TeX lexing is still Python.
No unrestricted TeX or arbitrary-LaTeX verification is claimed.

## 4. Verification evidence (actual Lean 4 kernel)

End-to-end compilations (`MorphCompiler(...).compile_and_verify(...,
proof_frontend="tex", verify=True)`, `lean-core` profile):

- AM-GM (P1 merged document) — `PROVED`, clean axiom audit.
- P2 documentation proof — `PROVED`, clean axiom audit.
- Structural induction — `PROVED`, clean axiom audit.
- Classical case analysis — `PROVED`, clean axiom audit.
- Two-file case (statement-only theorem environment + P2 proof document) —
  `PROVED` with `statement_check.preserved`.
- Discourse-equivalence transducer: `frontend_cert.ir_debruijn_hash ==
  cert.ast_debruijn_hash` for the compiled AM-GM statement.
- Shipped example `examples/forward/tex_proof_am_gm.tex` — live CLI
  verification (2026-12-09, warm `lean-core` build): `PROVED`,
  `Statement preserved: True`, axiom audit clean
  (`propext, Classical.choice, Quot.sound`).

Test suite: **54 M5a tests** (locator, converter, discourse conversion,
statement-integrity, end-to-end kernel classes). Full-suite collection
**243**; fresh post-consolidation run **243/243 OK**.

## 5. Reproduction

```bash
python3 -m unittest tests.test_tex_proof_frontend -v        # 54 tests

# P1 merged document (theorem environment + bare proof environment):
./morph verify examples/forward/tex_proof_am_gm.tex --frontend tex --profile lean-core

# P2 proof-environment-only document with a separate statement:
./morph verify <proof.tex> --statement <stmt.tex> --frontend tex --profile lean-core
```

## 6. Limitations and open items

- Surface-lexing TCB (OB-R4-01) remains open; certification is
  AST→IR-fragment-level only.
- Benchmark arms D (`morph_tex`) and F (`combined`) were **not** run in the
  frozen Round 7 baseline (marked pending in the frozen protocol); activation
  requires an explicit protocol amendment and a fresh frozen run — M5a does
  not retroactively change the frozen baseline.
- Titled theorem environments, nested proof environments, and multi-theorem
  documents are rejected explicitly rather than partially supported.
