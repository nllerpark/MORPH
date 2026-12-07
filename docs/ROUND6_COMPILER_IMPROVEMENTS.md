# MORPH Round 6 — Compiler Improvements

**Epistemic Status**: `IMPLEMENTED + VERIFIED` — every item below changed actual
shipped code (commits `f0ee844`, `cee7cc2`) and was verified by the actual Lean 4
kernel and the 89-test suite. No LLM explanation was substituted for deterministic
reconstruction anywhere.

---

## 1. Reverse Compiler Improvements (mission §5)

### 1.1 Opaque wrapper suppression (OB-R5-04 mechanism, OB-R5-02 closure)
**File**: `src/morph/reverse/proof_term_decoder.py`

*Defect*: a proof term whose head is an opaque tactic-certificate wrapper
(`le_of_not_gt` around an `nlinarith` certificate; `of_eq_true` around a
`field_simp` normalisation) short-circuited structural decompilation with
`exact_hit=True`, suppressing tactic-family reconstruction. The controlled
discourse then degenerated to a bare `Therefore <goal>. QED.` — an unjustified
closing that the mission explicitly forbids.

*Fix*: when kernel `proof_deps` evidence a certificate family **and** the entire
non-intro structural trace is a single wrapper application
(`_WRAPPER_PLUMBING_HEADS = {le_of_not_gt, of_eq_true, id, congrArg}`), the
wrapper is replaced by the honest family reconstruction, labeled
`CERTIFIED_ALTERNATIVE_DERIVATION`. Genuine structural traces (And/Or/Exists/
Classical/induction paths) are untouched — all Round 1–5 tests still pass.

### 1.2 Structural AM-GM fragment gate (honesty fix)
**File**: `src/morph/reverse/certificate_decoder.py`

*Defect*: the sum-of-squares reconstruction used a substring heuristic
(`"2" in lhs and "^ 2" in rhs`), which would attach the intermediate claim
`0 ≤ (x-y)²` to *any* inequality whose rendered strings happen to contain those
substrings — fabricating derivations that do not follow (necessity proven by
kernel-checked counterexample J3).

*Fix*: `_am_gm_pattern_matches` requires a **structural** match of the decoded
proposition against exactly `2*a*b ≤ a²+b²` (or `ge` orientation) for the first
two binders, up to `+`/`*` association and commutativity. Non-matching goals get
the generic honest step plus a derivation note.

### 1.3 Field-certificate evidence & machine-readable deps
**File**: `src/morph/reverse/certificate_decoder.py`

- `Mathlib.Tactic.FieldSimp` in kernel `proof_deps` now evidences the field
  cancellation family (works for `.olean`-extracted declarations without source
  snippets).
- Nonzero-hypothesis names propagate as `field_deps` on the reconstructed step,
  enabling the explicit `Since <nonzero>, h_field: <claim>.` emission.

### 1.4 Explicit-justification controlled discourse (OB-R5-02 closure)
**File**: `src/morph/linguistics/discourse_generation.py`

- SOS family → `By theorem sq_nonneg(a - b), h_sos: 0 <= (a - b)^2.` /
  `Have h_expand: (a - b)^2 = a^2 - 2*a*b + b^2.` /
  `Since h_sos, h_expand, h_final: <goal>.`
- Field family → `Since <nonzero hyps>, h_field: <claim>.`
- **Vacuous-QED elimination**: a bare `Therefore <goal>. QED.` is emitted only
  with an accompanying `# [MORPH] derivation note:` line and a
  `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` trust-ledger obligation when no
  reconstructible steps exist. `GeneratedDiscourse.justification_complete` /
  `discourse_notes` make the gap machine-readable.
- Classical case splits: branches are *not* silently flattened into a bare
  `Therefore`; the note path discloses the gap (branch-structure discourse is
  obligation OB-R6-02).

### 1.5 Shared-grammar parity
**Files**: `src/morph/linguistics/lambek_grammar.py`, `src/morph/linguistics/discourse_context.py`

The `Have <h>: <prop>.` marker was added to the Lambek grammar and the rich
re-parser (with DRS fact registration so `Since`-dependency accessibility checks
pass), restoring parity with the forward discourse frontend. Every emitted chain
line is now re-parseable by both engines.

### 1.6 Compression & exposition propagation
**Files**: `src/morph/exposition/proof_compression.py`, `tex_emitter.py`, `markdown_emitter.py`

- `sos_base`/`field_deps` propagate through compression's `DerivStep`
  reconstruction sites and equality-chain fusion.
- TeX/Markdown render a `\begin{remark}[Derivation Note]` / blockquote whenever
  justification is incomplete, instead of an unjustified "Therefore …" closing.

## 2. Forward Compiler Improvements (mission §6)

### 2.1 Profile-separated theorem resolution (trust-boundary fix)
**File**: `src/morph/passes/theorem_registry.py`

*Defect*: under `lean-mathlib`, `resolve()` returned static `MorphRuntime` names
(`Morph.sq_nonneg`, …) that do not exist in the Mathlib workspace target
environment; emitted files cited unknown identifiers, Lean error-recovery
inserted `sorryAx`, and the audit (correctly) reported `OPEN` — but the artifact
was broken by construction.

*Fix*: in the mathlib profile, MORPH-local names are resolved against the **live
environment** (exact-name `env.find?` lookup, disk-cached) or fail honestly
(`UNKNOWN_THEOREM`); static `Morph.*` names are never emitted into a Mathlib
target. The `lean-core` profile keeps its verified static registry unchanged.

### 2.2 Tactic-sequencing repair
**File**: `src/morph/backend/lean_emitter.py`

`field_simp; ring` → `field_simp <;> ring`: `field_simp` may already close the
goal (exactly the `elem_11` case), where `; ring` fails with "No goals to be
solved". `<;>` applies `ring` to the (zero or more) remaining goals.

### 2.3 Import closure for resolved theorem references
**File**: `src/morph/backend/lean_emitter.py`

`_add_theorem_module_imports` appends the registry-verified providing module for
every resolved `By theorem` reference to the generated file's imports (safe-token
checked; never fabricated).

## 3. Metatheory Additions (mission §4C/§4F)

**File**: `src/lean/MorphJustification.lean` (17th module; 36 build jobs;
0 errors/warnings; axioms `[propext, Classical.choice, Quot.sound]`)

- **J1** `sos_chain_inference_preserving` — premise-driven soundness of the
  emitted SOS chain (every emitted premise genuinely used).
- **J2** `chain_premises_kernel_discharged` — emitted premises are `MorphRuntime`
  theorems; the chain is never vacuous.
- **J3** `loose_fragment_not_inferential` — kernel-checked counterexample
  (x=5, y=z=1 over `Int`) proving the structural fragment gate necessary.

## 4. What Was Explicitly *Not* Done (mission constraints honored)

- No LLM explanation substituted for deterministic reconstruction (§5).
- No opaque theorem reference presented as a complete proof (§5) — the vacuous
  QED path is eliminated, not patched cosmetically.
- No Lean-specific complexity transferred into the source DSL (§6): the discourse
  grammar additions (`Have`) are two lines of marker syntax; the source model
  still requires zero Lean training.
- No benchmark-specific proof generation (§9/§10): fixes are fragment-generic
  (structural matcher, family detection, profile separation), with the AM-GM
  fragment explicitly specified and its boundary proven necessary by J3.
- Unsupported constructs produce explicit diagnostics: `UNKNOWN_THEOREM`,
  `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE`, `# [MORPH] derivation note`.