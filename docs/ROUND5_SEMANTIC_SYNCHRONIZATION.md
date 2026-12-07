# MORPH Round 5 — Formal Proof & Mathematical Document Synchronization

**Epistemic Status**: `IMPLEMENTED ALGORITHM` (`src/morph/exposition/synchronization.py`, CLI `morph sync` and `morph audit-exposition`)

## 1. Traceable Verification Provenance Manifest

Every generated TeX (`% MORPH_SYNC_MANIFEST: {...}`) and Markdown (`<!-- MORPH_SYNC_MANIFEST: {...} -->`) exposition records:
- `morph_version`, `declaration`, `profile`, `toolchain`, `source_file`, `module_imports`
- `statement_digest` (SHA-256 of elaborated `Lean.Expr` type)
- `debruijn_hash` (alpha-invariant, comparison-normalized De Bruijn statement hash including typeclasses!)
- `proof_digest` (SHA-256 of elaborated proof term), `dependency_digest` (deps + axioms)
- `axioms`, `assumptions`, `conclusion_str`, `certification_status`

## 2. Change Classification (`compare_manifests`)

When `morph sync generated.tex --file Updated.lean` compares a recorded exposition against freshly extracted Lean truth, it never silently overwrites stale mathematics; instead it reports `stale: true/false` with an explicit semantic classification:
- `UNCHANGED`: statement, proof, and dependency digests match identically
- `STYLISTIC_ONLY`: proof body changed while elaborated statement and dependencies stayed identical
- `SEMANTICALLY_EQUIVALENT`: elaborated Lean syntax changed (e.g. alpha-renaming) while alpha-invariant De Bruijn hash matches identically
- `MATHEMATICAL_STRENGTHENING`: same conclusion with strictly fewer hypotheses (`test_RM04`)
- `MATHEMATICAL_WEAKENING`: same conclusion with additional hypotheses (`test_05`, `test_RM05`)
- `INCOMPATIBLE_CHANGE`: theorem conclusion changed (`test_05`)
- `UNKNOWN`: statement differs and equivalence is not decidably established (honoring undecidability of general logical equivalence!)

Verified end-to-end in `tests/test_round5_reverse_compiler.py` (`test_05`, `test_06`) and `tests/test_round5_adversarial.py` (`test_RM04`, `test_RM05`, `test_RM11`, `test_RM19`).
