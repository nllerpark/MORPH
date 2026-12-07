# MORPH Round 6 — Bidirectional Mathematical Theorems

**Epistemic Status**: `MIXED` — each property below is labeled with its actual
verification mode: `MECHANIZED` (kernel-checked Lean 4), `INDEPENDENTLY VALIDATED`
(deterministic non-circular check in the compiler), or `EMPIRICAL` (measured on
real runs). Nothing is upgraded beyond its actual mode.

Mission §4 required *actual mathematical results*, not new abstract metatheorems
for their own sake. Round 6 therefore (i) maps properties A–F onto the existing
machine-checked results with honest fragment boundaries, and (ii) adds one new
kernel-checked module, `MorphJustification.lean` (J1–J3), mechanizing exactly the
mathematical content that the Round 6 compiler fix emits.

---

## 0. Framework Inventory (where each is actually used)

| Framework | Mechanized location | Executable location |
|---|---|---|
| Curry–Howard correspondence | `MorphProofDecompilation.lean` | `reverse/proof_term_decoder.py` |
| Curry–Howard–Lambek / Lambek calculus | `MorphLambek.lean` | `linguistics/lambek_grammar.py` |
| Montague compositional semantics | `MorphLambek.lean`, `MorphSemanticGeneration.lean` | `linguistics/compositional_semantics.py` |
| Discourse Representation Theory | `MorphDiscourse.lean` | `linguistics/discourse_context.py` |
| Attribute grammars | `MorphDiscourse.lean` (`attr_div_sound`) | `semantics/attribute_constraints.py` |
| Binding-aware De Bruijn tree transformations | `MorphDiscourse.lean` (`transduce*`) | `semantics/tree_transducer.py` |
| Dependent type theory | `MorphReverseSemantics.lean` (scalar+FOL fragment) | `reverse/expression_decoder.py` |
| Information sufficiency (PRISM) | `MorphInformation.lean`, `MorphBidirectional.lean` | `information/metrics.py`, `exposition/exposition_metrics.py` |
| Certified translation validation | `MorphCertValidator.lean` | `passes/cert_builder.py`, `passes/independent_oracle.py` |
| Proof representation complexity | `MorphRepComplexity.lean` | `pipeline.py` (complexity profile) |

## 1. Property A — Forward Semantic Preservation

*Source proposition and elaborated Lean proposition have equivalent mathematical
interpretations.*

- **MECHANIZED** (scalar arithmetic + FOL fragment):
  `Morph.Cert.validateStmtCert_sound` — non-circular independent
  `SourceExpr`/`TargetExpr` denotational semantics over exact rationals with
  binder-capture checking; emitted per theorem as kernel-checked
  `_cert_valid := by decide` and `_sem_equiv`.
- **INDEPENDENTLY VALIDATED** (all fragments): kernel-checked
  `P_oracle ↔ Q_emitted` statement certificate + live `#check @<thm>`
  elaborated-type audit (`SEMANTICALLY_CERTIFIED` stage).
- **Honest boundary**: for abstract Mathlib spaces (Hilbert spaces, matrices,
  measures) the deep `MorphCertValidator` denotational model does not apply
  (OB-R4-02, open); preservation there rests on the `stmt_iff` certificate +
  elaborated-type audit, which are kernel-checked but fragment-limited.

## 2. Property B — Reverse Semantic Preservation

*Extracted Lean proposition and generated exposition have equivalent
interpretations.*

- **MECHANIZED**: `Morph.Reverse.decodeLeanExpr_sound`,
  `reverse_statement_soundness`, `unsupported_never_approximated` — unsupported
  expressions decode to `opaque` and can never claim
  `STATEMENT_SEMANTICALLY_CERTIFIED`.
- **INDEPENDENTLY VALIDATED**: the non-circular re-parse check — generated
  controlled discourse is re-parsed by the *independent* Lambek+DRT engine and
  its alpha-invariant De Bruijn statement hash must equal the decoded Lean
  statement hash before `EXPOSITION_SEMANTICALLY_CERTIFIED` is set.
- **Round 6 repair**: the Lambek grammar lacked the `Have` marker accepted by
  the forward frontend; every emitted chain line is now re-parseable by both
  engines (grammar-parity test_08).

## 3. Property C — Inferential Preservation

*Every reconstructed proof step follows from its stated dependencies and
permitted background theory.*

- **MECHANIZED** (decompilation): `Morph.Decomp.proof_decompilation_soundness`,
  `decompile_scope_preservation`, `compositional_decompilation`.
- **MECHANIZED (new, Round 6)** — `MorphJustification.lean`, the exact fragment
  the Round 6 reverse compiler emits for the SOS AM-GM certificate family:
  - **J1 `sos_chain_inference_preserving`**: in any ordered field,
    `0 ≤ (a-b)²` ∧ `(a-b)² = a²-2ab+b²` ⇒ `2ab ≤ a²+b²`, proved by a
    premise-driven `sub_nonneg` rearrangement — *every emitted premise is
    genuinely used* (no unconditional tactic closure). The emitted discourse
    chain `By theorem sq_nonneg(a - b) / Have h_expand / Since h_sos, h_expand`
    is inferentially sound as a unit.
  - **J2 `chain_premises_kernel_discharged`**: both emitted premises are
    `MorphRuntime` theorems (`sq_nonneg`, `sub_sq_expand`) — the reconstruction
    never depends on an undischarged intermediate claim.
  - Axiom audit (actual kernel): all three Round 6 theorems depend only on
    `[propext, Classical.choice, Quot.sound]`; zero `sorry`/`admit`/custom axioms.
- **INDEPENDENTLY VALIDATED**: wrapper-suppression rule — a trace whose only
  non-intro step is an opaque certificate wrapper (`le_of_not_gt`, `of_eq_true`,
  `id`, `congrArg`) with kernel `proof_deps` family evidence is replaced by the
  honestly labeled `CERTIFIED_ALTERNATIVE_DERIVATION` family reconstruction.
- **EMPIRICAL**: round-trip kernel adjudication of emitted chains (10/10 targets).

## 4. Property D — Bidirectional Stability

*`Decode(Encode(m)) ≃ m` for supported objects, with the equivalence relation
defined independently.*

- **MECHANIZED**: `Morph.Bidirectional.quotient_roundtrip_id` (semantic quotient
  retraction), `roundTripProp_semEquiv`, `Morph.Reverse.decode_encode_expr`,
  `forward_reverse_semantic_stability`.
- **Independence of the equivalence**: the quotient retraction is mechanized
  separately from the executable De Bruijn alpha-invariant hashing used by the
  compiler; the two definitions are not circular (hash ⟶ re-parse ⟶ hash
  comparison).
- **Fragment boundary**: stability is mechanized for the scalar+FOL fragment;
  dependent type families remain explicit opaque objects (OB-R5-03, open).

## 5. Property E — Certified Round-Trip Correctness

*`Lean → Semantic IR → TeX → Semantic IR → Lean` establishes the original
proposition under equivalent assumptions; the final proof need not be
syntactically identical.*

- **MECHANIZED** (fragment): `Morph.Bidirectional.reverse_forward_verification`.
- **EMPIRICAL** (real runs, Round 6): all 10 Round 5 round-trip targets reach
  `ROUND_TRIP_VERIFIED` against the actual Lean 4 kernel
  (`benchmarks/round6_roundtrip_results.json`). Two pass with *explicit*
  justification chains (new in Round 6); two (`elem_01_sq_sum`,
  `elem_14_int_succ_lt`) pass as kernel-checked **alternative derivations** with
  the derivation-fidelity gap recorded in `unresolved_obligations` — exactly the
  §4E semantics (statement re-established, proof need not match), with the
  fidelity loss disclosed rather than hidden.

## 6. Property F — Information-Loss Characterization

*Which information is irrecoverably lost in elaboration; which is
reconstructible; semantic vs. syntactic vs. historical reversibility.*

- **MECHANIZED**: `Morph.Bidirectional.forward_non_injective_info_loss`
  (authorial/tactic history irrecoverably lost in general — proved impossible to
  invert without optional provenance metadata);
  `Morph.ExpComp.shortest_not_clearest_tradeoff`;
  `Morph.SemGen.discourse_non_uniqueness` (exposition non-uniqueness).
- **MECHANIZED (new, Round 6)** — **J3 `loose_fragment_not_inferential`**:
  there exist concrete integers `x=5, y=z=1` with `0 ≤ (x-y)²` true while
  `2x ≤ y²+z²` is false. This kernel-checked counterexample proves that a
  reconstruction attaching sum-of-squares premises to a *non-matching* goal
  fabricates a non-inferential derivation: the structural fragment gate is
  mathematically **necessary**, not cosmetic. It is the first Round 6 result
  characterizing *semantic* reversibility limits inside the reconstruction
  layer itself (as opposed to elaboration-level info loss).
- **Documented boundaries**: `docs/QUANTITATIVE_INFORMATION_LOSS.md`,
  `docs/ROUND5_INFORMATION_LOSS_AND_LIMITATIONS.md` (unchanged conclusions).

## 7. What Round 6 Deliberately Did *Not* Prove

- No new abstract metatheorems were added for their own sake (mission §3:
  "prioritize eliminating actual trust gaps"). J1–J3 are the only new Lean
  declarations; each mechanizes a property the shipped compiler now depends on.
- Properties A/B/C/D/E remain fragment-bounded exactly as in Rounds 3–5;
  the open obligations are unchanged and re-listed in
  `ROUND6_REMAINING_OBLIGATIONS.md`.
- No statistical/informational sufficiency result (PRISM) is presented as
  logical validity (mission §7 boundary preserved: `Morph.Information.sufficiency_not_logical_validity`).