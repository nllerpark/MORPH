# MORPH Round 5 — Adversarial Verification Audit (19/19 Categories Detected)

**Test Suite**: `tests/test_round5_adversarial.py`
**Measured Detection Rate**: **19/19 (100%) in `0.88 s`** (independent checks across Semantic IR, De Bruijn hashes, Lean decoder hazards, DRT branch discharge, forward Lean kernel witness check, and TeX sync manifest audits — never relying solely on shared-bug round trips).

| ID | Mutation Category | Detection Mechanism | Result |
|----|------------------|---------------------|--------|
| `RM01` | Quantifier reversal (`∀x∃y` ↔ `∃y∀x`) | Alpha-invariant De Bruijn hash mismatch | **DETECTED** |
| `RM02` | Variable capture under existential binder | De Bruijn index shift mismatch | **DETECTED** |
| `RM03` | Binder substitution (`a ≤ b` → `b ≤ a`) | De Bruijn positional hash mismatch | **DETECTED** |
| `RM04` | Missing hypothesis | Sync classifier → `MATHEMATICAL_STRENGTHENING` | **DETECTED** |
| `RM05` | Added hypothesis | Sync classifier → `MATHEMATICAL_WEAKENING` | **DETECTED** |
| `RM06` | Changed constants (`+1` → `+2`) | De Bruijn hash mismatch | **DETECTED** |
| `RM07` | Strict/non-strict inequality swap (`<` → `≤`) | De Bruijn hash mismatch | **DETECTED** |
| `RM08` | Incorrect mathematical domain (`Nat` → `Int`) | Binder-type De Bruijn hash mismatch | **DETECTED** |
| `RM09` | `Nat` truncated subtraction misinterpretation | `NAT_TRUNCATED_SUBTRACTION` hazard + `cert_fragment_supported=False` | **DETECTED** |
| `RM10` | Totalized division (`x / 0 = 0`) misinterpretation | `LEAN_TOTALIZED_FIELD_DIVISION` hazard flagged | **DETECTED** |
| `RM11` | Fabricated theorem dependency | `dependency_digest` mismatch → `stale=True` | **DETECTED** |
| `RM12` | Discharged branch hypothesis reuse | DRT `DISCHARGED_HYPOTHESIS_REFERENCE` error | **DETECTED** |
| `RM13` | Altered inductive conclusion | De Bruijn hash mismatch | **DETECTED** |
| `RM14` | Incorrect witness reconstruction | Forward Lean 4 kernel rejects `witness=x+1` | **DETECTED** |
| `RM15` | Classical assumption disguised as constructive | `is_classical=True` + `CLASSICAL_CHOICE_AXIOM` + `Classical.choice` in audit TeX | **DETECTED** |
| `RM16` | Omitted `FiniteDimensional` typeclass constraint | Typeclass-sensitive De Bruijn hash mismatch | **DETECTED** |
| `RM17` | Opaque theorem presented as complete proof | Status capped at `VERIFIED_THEOREM_REFERENCE`; explicit "unavailable" notice | **DETECTED** |
| `RM18` | Unsupported Lean constant silently approximated | Explicit `opaque_terms` + `Opaque Terms Preserved` notice; never `ROUND_TRIP_VERIFIED` | **DETECTED** |
| `RM19` | Tampered TeX manifest (`sorryAx`) / literal `sorry` | `audit_exposition_file` flags `FORBIDDEN_AXIOM` + `UNEXPECTED_SORRY_TEXT` | **DETECTED** |
