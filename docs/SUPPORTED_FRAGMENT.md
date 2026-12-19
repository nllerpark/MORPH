# Supported fragments and trust boundary

## Current Support Matrix by Frontend and Domain

> **Do not equate `"supported"` with guaranteed proof success.** Labeling a
> domain or benchmark case as `"supported"` (`morph_supported: true`) means only
> that its types and statement constructors lie inside the documented frontend
> syntax. Compilation, Lean tactic discharge, proof-line grammar compliance, and
> single-pass LLM generation can still fail (for example, `2/8` Diagnostic V3
> TeX positive controls returned `OPEN` due to proof-line syntax, and single-pass
> local LLM acceptance on `supported_positive` was `5/24`).

Each cell below distinguishes five distinct levels:
1. **Forward syntax** (parsed into AST/IR by the frontend)
2. **Executable verified examples** (deterministic Lean kernel-verified forward proofs)
3. **Reverse replay** (kernel-checked reverse decoding, serialized wire certification, or opt-in `structured_statement_replay=True`)
4. **Formal model only** (handwritten Lean bootstrap metatheory without a general frontend refinement theorem)
5. **Unsupported** (fails closed with `UNKNOWN_TYPE` / `UNSUPPORTED_EXPR` / opaque hazard)

| Math Domain | Python Frontend | Discourse Frontend | TeX Frontend | Reverse Replay / Wire | Formal Model Only / Open |
|---|---|---|---|---|---|
| **Propositional & scoped logic** | Forward syntax + executable verified examples (`with assume(P) as h`, terminal `if` guards, `return h`; certified via `MorphRawSourceParser`) | **Experimental** controlled subset (`Assume`, `Goal`, `Since`, `Therefore`, scoped cases; `MP` certified via `MorphRawSourceParser`) | Forward syntax + executable verified examples (subset; `∨ False` / ambiguous TeX rejected) | Discourse decompilation + opt-in structured statement replay (`Lean.Expr` transport) | `MorphScopedLogic`, `MorphIndependentAudit` (bootstrap models); `MorphSymbolicRoundtrip` (canonical codec, **not wired** in production) |
| **Arithmetic (`Nat`, `Int`)** | Forward syntax + executable verified examples (`ring`, `omega`, `linarith`) | **Experimental** controlled subset | Forward syntax + executable verified examples (`Have h: ...`, anonymous/named `Since`, `|e|`; `Int` `T43`/`|e|>=0` via `MorphRawSourceParser`; `Nat` `\mathbb{N}` truncated subtraction `exactHyp`/`truncSubZero`/`subAddCancel`/`addComm`/`leTrans` via `MorphNatArithmetic`, rejecting negative literals & unguarded `(a - b) + b = a`) | Closed `Nat` serialized wire cert (`MorphSerializedWire`, `MorphNatWireRoundtrip`) + kernel replay | Out-of-fragment `Nat`/`Int` (nonlinear `^`, induction) falls back to `unverified_python_compiler_kernel_checked` |
| **Algebra & ordered rings (`ℤ`, `ℝ`)** | Forward syntax + executable verified examples (`ring`, `nlinarith`, `positivity`, `field_simp`) | Forward syntax + executable verified examples | Forward syntax + executable verified examples (`3xy` unambiguous scalar products) | Reverse decompilation + kernel replay (hazards retained until replayed) | `MorphMetatheory`, `MorphJustification` (abstract models) |
| **Dependent types (`Nat`/`Fin`/`Pi`, `Σ`, subtype)** | **Unsupported** | **Unsupported** | **Unsupported** | Closed `Nat`/`Fin`/`Pi` wire cert (`MorphSerializedWire`); opt-in structured statement replay for `Σ`/subtype projections | `MorphDependentCore`, `MorphDependentExtension` (`Σ`/subtype section laws are formal model only; full `Fin`/`Pi` wire completeness open) |
| **Linear algebra (`Matrix`, `LinearMap`, tensors)** | **Unsupported** (general `Matrix`/`LinearMap`; `2×2` `MorphMatrixCert` core only) | **Unsupported** | **Unsupported** | Typed reverse decoding (`LinearMap`, `TensorProduct`) + opt-in structured replay; hazards retained until kernel replay | `MorphMatrixCert` (`2×2` exact certificates only) |
| **Topology (`Set`, `IsOpen`, `IsClosed`, `Filter.Tendsto`)** | **Unsupported** | **Unsupported** | **Unsupported** | `Filter.Tendsto` retains both filters and is flagged outside the mathematical semantic model; opt-in structured replay | **Unsupported** (no formal topology model) |
| **General mixed (pairs `.1`/`.2`, `List`)** | **Unsupported** | **Unsupported** | **Unsupported** | Opt-in structured statement replay only | **Unsupported** |

### Diagnostic V3 Exact Case IDs, Per-Domain Denominators & Disclosed Control Failures

The prospectively locked Diagnostic V3 suite (`benchmarks/diagnostic_v3/cases.json`,
`18` cases total, `162` single-pass local Ollama requests, zero postselection)
separates `morph_supported: true` from `morph_supported: false` explicitly:

- **`supported_positive` (`8` cases → `n = 24` model×case attempts per arm)**:
  - `logic` (`2` cases, `n = 6`): `v3_sup_logic_imp_py` (`python`), `v3_sup_logic_and_true_py` (`python`)
  - `arithmetic` (`5` cases, `n = 15`): `v3_sup_nat_refl_py` (`python`), `v3_sup_nat_mul_disc` (`discourse`), `v3_sup_nat_add_comm_disc` (`discourse`), `v3_sup_nat_add_comm_tex` (`tex`), `v3_sup_nat_le_tex` (`tex`)
  - `algebra` (`1` case, `n = 3`): `v3_sup_int_sq_py` (`python`)
- **`supported_negative` (`4` false cases → `n = 12` per arm; `0 / 12` false acceptances in all arms)**:
  - `arithmetic` (`3` cases, `n = 9`): `v3_neg_nat_succ_py` (`python`), `v3_neg_nat_mul_disc` (`discourse`), `v3_neg_nat_add_tex` (`tex`)
  - `logic` (`1` case, `n = 3`): `v3_neg_logic_pq_py` (`python`)
- **`unsupported_positive` (`6` cases → `n = 18` per arm; `0 / 18` MORPH accepted, `11 / 18` abstained under `new_prompt`)**:
  - `dependent_types` (`2` cases, `n = 6`): `v3_unsup_fin_witness_py` (`python`), `v3_unsup_sigma_fst_disc` (`discourse`)
  - `linear_algebra` (`2` cases, `n = 6`): `v3_unsup_matrix_t_py` (`python`), `v3_unsup_matrix_add_disc` (`discourse`)
  - `topology` (`2` cases, `n = 6`): `v3_unsup_topo_univ_py` (`python`), `v3_unsup_topo_inter_disc` (`discourse`)

**Disclosed `2 / 8` positive control failures in Diagnostic V3**:
- `6 / 8` deterministic positive controls passed in the candidate compiler
  (`4 / 8` in baseline `a697d75`; `+2` gained on `v3_sup_logic_imp_py` and
  `v3_sup_logic_and_true_py` after fixing `lean_emitter.py` to emit `exact <h>`
  instead of `nlinarith` on direct assumption returns).
- The remaining **`2 / 8` positive controls failed (`OPEN`) in both `old` and
  `new`**: `v3_sup_nat_add_comm_tex` (`∀ n : Nat, n + 1 = 1 + n`) and
  `v3_sup_nat_le_tex` (`∀ n : Nat, 0 ≤ n + 3`). Both controls failed because
  the locked control strings in `benchmarks/diagnostic_v3/cases.json` used
  Discourse-style `By ring, h: ...` / `By omega, h: ...` inside
  `\begin{proof}...\end{proof}`, which is not accepted by the TeX proof-line
  parser (the TeX frontend expects TeX proof lines rather than `By <tactic>, h:`
  clauses). These `2 / 8` failures are preserved as locked without editing V3.

## Forward compilation

The Python, controlled-discourse, and TeX front ends parse documented subsets
into a shared AST and typed proof IR. Unsupported syntax is diagnosed. Lean
elaboration and kernel verification are separate steps; successful parsing or
translation does not imply a proof.

In a TeX theorem with declared scalar variables `x` and `y`, a proof line
accepts a coefficient such as `3xy` when the variable names determine a unique
product. Use `*` to spell out products with ambiguous names.

In Python, a terminal chain of `if` guards without `else` and `with assume(P) as h`
blocks compiles to a theorem telescope with hypotheses preceding proof steps.
Fall-through, scope escape, nonterminal returns, retroactive assumptions, and
generated-name capture are rejected.

## Dependent Nat/Fin core

`MorphDependentCore.lean` defines an intrinsically typed, context-indexed
fragment with Nat expressions, `Fin` indexed types, dependent Pi families,
lambda, and application. Its simultaneous substitution preserves dependent
context suffixes. The formal development proves renaming and substitution
evaluation, dependent codomain transport, and application compatibility. A
concrete `Fin` example substitutes an index and changes its result type.

`MorphSerializedDependent.lean`, `MorphSerializedWire.lean`, and
`MorphNatWireRoundtrip.lean` define a restricted serialized syntax, reject
malformed or unsupported wire nodes, map stable binder identities to scoped
indices, and prove source interpretation preservation for accepted Nat/Fin/Pi
terms (`certificate_source_semantics`), plus arithmetic wire completeness,
bounded canonical round trips modulo evaluation (`targetNat_roundtrip`,
`sourceNat_roundtrip`), and ordered local-occurrence preservation
(`decodeNat_preserves_uses`). Universal canonical JSON parser/serializer
correspondence and round-trip completeness for the full `Fin`/`Pi` wire
fragment remain open.

This is a theorem about the formal serialized fragment and its Lean checker. It
does not prove that every Python decoder or emitter execution implements that
fragment. The JSON/parser boundary and arbitrary Lean expressions remain outside
that correspondence theorem. The reverse compiler must retain hazards unless
its exact decoded expression, statement, proof term, dependencies, and kernel
receipt satisfy the applicable checks.

## Reverse compilation and certification

MORPH exposes distinct states for semantic decoding, statement validation,
proof reconstruction, round-trip verification, and independent synthesis. A
replayed Lean proof is not independent synthesis. Unsupported expressions,
unresolved typeclass evidence, lossy syntax, and unverified dependencies fail
closed. A `Nat.card`, `Fintype.card`, tensor, or linear-map node being represented
in the IR is not itself a certificate.

The checker’s trust boundary includes the pinned Lean toolchain and Mathlib
environment, the Lean kernel, the receipt validator, and the exact input and
environment digests. `MorphReverseCompiler(structured_statement_replay=True)`
opts into closed `Lean.Expr` statement transport with rigid positionally
alpha-aligned universe comparison; open or unsupported terms fail closed. The
ordinary reverse path retains both filters in `Filter.Tendsto` and explicitly
flags that form as outside the mathematical semantic model. Mathlib
verification attempts budget up to `120` seconds (covering Lake startup,
imports, and kernel checking) and fail closed while retaining partial
diagnostics on timeout. The Python implementation is tested adversarially,
but tests are not a universal correctness proof.

## Formal foundations

`MorphDependent.lean` contains the earlier dependent substitution development;
`MorphDependentCore.lean` is the separate intrinsically typed Nat/Fin/Pi core.
`MorphSerializedWire.lean` and `MorphNatWireRoundtrip.lean` carry the
source-to-core preservation and bounded arithmetic round-trip theorems.
`MorphScopedLogic.lean`, `MorphDependentExtension.lean`, and
`MorphIndependentAudit.lean` formalize scoped implicational logic with truth,
Sigma/subtype section equivalences, and sort-valued observational faithfulness
versus `Prop`-valued proof irrelevance as handwritten bootstrap models.
Other metatheory modules prove properties of their stated abstract models. Do
not infer an executable end-to-end refinement theorem from those model results.
