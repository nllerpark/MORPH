# MORPH Round 8 — M1: Arithmetic Certificate Reconstruction

**Date**: 2026-12-08
**Milestone**: M1 (Priority I) — reconstruct arithmetic certificates
**Obligation discharged**: OB-R6-01 — tactic-certificate families without discourse syntax
**Status**: **DISCHARGED**, with explicitly verified coverage boundaries (sound-but-incomplete by design)

---

## 1. What OB-R6-01 required

Round 6 reconstructed the `ring` and hypothesis-free `omega` certificate families
honestly but could not express their mathematical content in controlled discourse:
`elem_01_sq_sum` and `elem_14_int_succ_lt` round-tripped as kernel-checked
*alternative derivations* with `DERIVATION_NOT_EXPRESSED_IN_DISCOURSE` recorded.
Discharge required a mathematical-notation step marker that does **not** transfer
Lean tactic complexity into the source DSL, plus independently verifiable support.

## 2. Mechanism 1 — integer polynomial normal forms (ring family)

`src/morph/reverse/normal_form.py` implements an exact integer-polynomial engine:

- `polynomial_of(expr)` normalizes `+`, `-`, `*`, `^` (literal exponent) and unary
  negation over integer variables/literals to a monomial→coefficient map.
  Division, rational literals, calls, lambdas, finite sums, non-literal exponents,
  exponents above 32, total degree above 64, and monomial counts above 256 are
  honestly unsupported (`None`), never approximated.
- `ring_normal_form_pair(lhs, rhs)` emits a certificate **only when both sides
  normalize to the identical polynomial** (exact coefficient comparison). Lean's
  `ring` is never invoked; the engine is the certificate.
- `ring_binder_types_supported` enforces the binder-type soundness precondition:
  every binder must range over a genuine commutative-ring type (`Int`, `Rat`,
  `Real`, `Complex`). `Nat` is deliberately excluded (truncated subtraction is
  not ring subtraction). Ground (zero-binder) goals are accepted: kernel-verified
  integer literals are well-typed there by construction, and the round-trip kernel
  check remains the final arbiter.

Emitted chain (controlled discourse):

```
Have h_nf_lhs: L = N.
Have h_nf_rhs: R = N.
Since h_nf_lhs, h_nf_rhs, h_final: L = R.
```

where `N` is the canonical rendering of the shared normal form and every line is
independently kernel-checkable. The `terms` field of `PolynomialNormalForm`
records exact monomial/coefficient content, so the certificate is auditable
independently of the rendered strings.

## 3. Mechanism 2 — linear difference certificates (omega family)

`linear_difference_certificate(concl, binders)` computes the constant difference
`D = R − L` of a relational goal and orientation-checks it against the relation:

| Relation | Orientation required of `D` | J5 lemma |
|---|---|---|
| `lt` | `D > 0` | `difference_certificate_lt` |
| `le` | `D ≥ 0` | `difference_certificate_le` |
| `gt` | `D < 0` | `difference_certificate_gt` |
| `ge` | `D ≤ 0` | `difference_certificate_ge` |
| `eq` | `D = 0` | `difference_certificate_eq` |
| `ne` | `D ≠ 0` | `difference_certificate_ne` |

Guards: at least one binder; **all** binders of type `Int`; both sides supported
polynomial expressions; `D` constant; orientation satisfied. The certificate is
sound but incomplete by design: a non-constant difference (e.g. `2n + 1 ≠ 4n`,
where `D = 2n − 1`) yields `None` — "no certificate", never "goal false".

Emitted chain:

```
Have h_diff: (R - L) = c.
Since h_diff, h_final: <goal>.
```

## 4. Statement-driven reconstruction and the plumbing gate

`reconstruct_statement_certificate(decoded)` (in `certificate_decoder.py`)
attempts both engines directly from the decoded statement — no tactic-family
evidence required — but **only for hypothesis-free goals**. Hypothesis-bearing
omega targets (`elem_17_int_trans`, `struct_01/03`) keep their Round 6
dependency-declared `Since h1, h2, h_final` behavior untouched; the statement-driven
path never fires there (verified by test).

`proof_term_decoder.py` gains a plumbing gate: a structural trace whose **only**
non-intro steps are `apply_theorem` citations of pure tactic plumbing is replaced
by the statement-driven reconstruction when one exists. The plumbing category is:

- named decidability plumbing: `Decidable.byContradiction`, `Decidable.byCases`,
  `Decidable.decide`, `of_decide_eq_true`;
- anonymous tactic-synthesized auxiliary declarations of the current theorem
  (`<theorem>._proof_…`), which `omega` creates when closing a `≠` goal
  (discovered while testing `elem_15_int_odd_ne_even`). These carry no
  user-facing mathematical content — they are internal packaging of a decision
  procedure, exactly like the named heads.

If the helper returns `None`, the original steps are left untouched. The gate can
therefore never fabricate a chain: helper availability is the soundness gate, and
every emitted claim is independently kernel-checked.

## 5. Discourse syntax and integrity gates

`discourse_generation.py` emits the two new chains only when the
machine-readable certificate data is present **and** consistent with the claim
strings and the realized goal (a data-integrity gate, not a formatting choice):

- ring chain: all three steps share equal `normal_form_data`, the `lhs`/`rhs`
  statements equal `render_ring_lhs_claim`/`render_ring_rhs_claim`, and the final
  statement equals the realized goal;
- omega chain: both steps share equal `difference_data` and their statements match
  the rendered difference claim and the realized goal.

Corrupted or mismatched data never produces a chain; it falls through to the
honest derivation-note path (`justification_complete=False` + explicit note).
Three corruption gates per chain are regression-tested.

The certificate data (`normal_form_data`, `difference_data`) is propagated
verbatim through `ReconstructedCertStep` → `DerivStep` → proof compression, so
the discourse generator can re-check consistency at emission time.

## 6. Lean metatheory — 18th module `MorphArithmetic.lean`

`src/lean/MorphArithmetic.lean` (registered in the lakefile; `lake build Morphed`
now 38 jobs / 18 modules) mechanizes the inference rules the compiler emits:

- **J4** `Morph.Arithmetic.normal_form_chain_sound` — if `L = N` and `R = N` then
  `L = R`, proved by the explicit equality-chain composition
  `Eq.trans h1 (Eq.symm h2)`. **Kernel axioms: none.**
- **J5** `Morph.Arithmetic.difference_certificate_{lt,le,gt,ge,eq,ne}` — for
  integers, `b − a = c` plus the orientation condition on `c` yields the
  corresponding relation. **Kernel axioms: `[propext, Quot.sound]`.**

These certify the *inference rules*; they do not claim recovery of any tactic's
internal execution history.

## 7. Honest classification

Every step of both reconstructed chains is labeled
`CERTIFIED_ALTERNATIVE_DERIVATION`. MORPH does **not** claim
`EXACT_CERTIFICATE_RECONSTRUCTION`: the internals of Lean's `ring`/`omega` are
not recoverable (OB-R5-04, by design). The emitted derivations are independently
kernel-verified *alternative* derivations of the same statements, and are labeled
accordingly. The verification-status lattice is unchanged; no step is upgraded,
downgraded, or reclassified.

## 8. Verified examples

`elem_01_sq_sum` (ring family):

```
Theorem elem_01_sq_sum:
Let a, b in Real.
Goal: ((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2)).
Have h_nf_lhs: ((a + b) ^ 2) = a ^ 2 + 2 * a * b + b ^ 2.
Have h_nf_rhs: (((a ^ 2) + ((2 * a) * b)) + (b ^ 2)) = a ^ 2 + 2 * a * b + b ^ 2.
Since h_nf_lhs, h_nf_rhs, h_final: ((a + b) ^ 2) = (((a ^ 2) + ((2 * a) * b)) + (b ^ 2)).
QED.
```

`elem_14_int_succ_lt` (omega family):

```
Theorem elem_14_int_succ_lt:
Let n in Int.
Goal: n < (n + 1).
Have h_diff: ((n + 1) - n) = 1.
Since h_diff, h_final: n < (n + 1).
QED.
```

`elem_15_int_odd_ne_even` (omega family, `≠` via anonymous auxiliary declaration):
`Have h_diff: ((2 * n) - ((2 * n) + 1)) = -1.` / `Since h_diff, h_final:
((2 * n) + 1) != (2 * n).` — kernel round-trip PROVED.

## 9. Coverage boundaries (sound-but-incomplete, explicit)

- `Nat` binders are excluded from both families (truncated subtraction). Nat
  goals never receive a statement-driven chain (regression-tested).
- Hypothesis-bearing goals are never statement-driven (family/structural paths
  own them; no `c_partial` noise).
- Non-constant differences yield `None` (sound, incomplete).
- Division, rational literals, calls, lambdas, finite sums, non-literal
  exponents, exponent > 32, total degree > 64, monomials > 256 → `None`.
- Ground goals: ring path accepts; difference path requires ≥ 1 binder.
- `None` from either engine never means "the goal is false".

## 10. Verification record (2026-12-08)

- `benchmarks/round8_roundtrip_verification.py` →
  `benchmarks/round8_roundtrip_results.json`: **10/10** round-trip targets
  `ROUND_TRIP_VERIFIED`; M1 discharge targets `elem_01_sq_sum` and
  `elem_14_int_succ_lt` additionally assert `justification_complete=True`,
  empty unresolved obligations, and `derivation_certified=True`. Round 6 raw
  results are preserved unmodified.
- Full regression suite: **112/112 OK** (89 established + 23 Round 8), including
  the updated Round 6 `test_05` (`r6_linear_no_hyp` is now a fully justified
  difference chain instead of a recorded obligation).
- `lake build Morphed`: 38 jobs, 18 modules, 0 errors/warnings.
- Axiom audit: J4 depends on **no** axioms; J5 depends on `[propext, Quot.sound]`.
  Zero `sorry`, zero `admit`, zero custom axioms.

## 11. Reproduction

```bash
lake build Morphed
python3 benchmarks/round8_roundtrip_verification.py
python3 -m unittest tests.test_round8_certificate_reconstruction -v
python3 -m unittest discover -s tests -p "test_*.py"
```

Axiom audit:

```lean
import MorphArithmetic
open Morph.Arithmetic
#print axioms normal_form_chain_sound
#print axioms difference_certificate_lt
```

## 12. What this does not claim

- It does not recover `ring`/`omega` execution histories (impossible by OB-R5-04).
- It does not claim decidability of general mathematical equivalence.
- It does not claim the emitted discourse is the original proof; it is a
  certified alternative derivation of the same statement.
- It does not change the verification-status lattice or silently discharge any
  other obligation; OB-R6-02/03/04 remain open.
