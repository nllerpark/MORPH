# MORPH benchmark continuity repair

## Authoritative anchor

The longitudinal small-model benchmark is the frozen Round 7 reference suite,
not a replacement set of newly numbered elementary identities. Its 40 problems,
prompts, controls, reference statement policy and recorded outputs are preserved
in Git revision `2b075177a8abc81055cff132f37af70a05c253e3`. The v0.8.0 curation
commit removed the raw files from the worktree, not from Git history.

| Evidence | Repository-relative path / identity |
|---|---|
| Frozen suite | `benchmarks/frozen/reference_suite_v1.json` |
| Suite SHA-256 | `594dc86e9d73bd53f0921ad162111563314d5d6d95da1e14cb876283132bfff9` |
| Independent statement oracle | `benchmarks/frozen/reference_statements_v1.json` |
| Statement SHA-256 | `bebf4a64ca00f2d8475224d98e1256c8f0a6bb177c68e09920d757ddf385cdea` |
| Complete run | `benchmarks/results/round07/baseline/runs/baseline_full/` |
| Complete run dimensions | 40 problems, 3 models, 4 arms: 480 cells and 908 attempts |
| Original runner | `benchmarks/scripts/run_frozen_baseline.py` |
| Compiler / harness commits | `1527c98a062f5a0e0c4c822db331eab72e0f5945` / `1cb5dcf83bf138fd35e700a0b848daec99ad351d` |

Round 7 uses the same recorded model digests as the current model manifest:
Qwen 4B `7f3251fa...`, Qwen 9B `d63f830f...`, and Llama 8B `46e0c10c...`.
The earlier Round 3/4 Qwen 9B used digest `6488c96f...`; it is a different model
export and must remain a distinct historical record. Qwen 4B first appeared in
Round 7. These facts are recorded in the archived run provenance and
`.morph_cache/expanded_benchmark_private/historical/historical_models.json`.

## What the original benchmark measured

Frozen arm A asks for a complete Lean theorem and proof from the problem's
original mathematical TeX statement. It does not supply the expected Lean type
or a proof body to complete. Arms C and E receive the same mathematical statement
and their respective frozen language specifications. The private canonical Lean
statements are used by the independent statement checker.

The controls are temperature 0.1, seed 42, 384 generated tokens per pass, one
model repair, 120 seconds per request and 45 seconds for Lean. The original
MORPH arms call `compile_and_verify(verify=True, statement_source=...)`; compiler
verification and local repair are part of the measured pipeline. Its own
translated diagnostics are used for model repair. Direct Lean compiles the
generated source with its imports as written.

## Why the later evaluations cannot replace that anchor

`benchmarks/run_local.py` supplies the exact Lean expected type to Direct Lean
in its `prompt_for` function, whereas MORPH receives a TeX statement. The
targeted 14-case results therefore belong to a separate protocol. Their recorded
scores are retained, but they cannot be relabeled as the original full-generation
test.

The v6 experiment changed the problem set, language of the problem, available
imports, source specification, repair feedback, output extraction and compiler
evaluation path. In particular, it preloads all Mathlib for Direct Lean and uses
`verify=False` for MORPH emission followed by a separate audit. Stage-only model
feedback also differs from the original diagnostic feedback. This prevents
attributing score differences to the compiler extension.

The v6 claim of complete semantic disjointness is unsupported: its normalizer
only collapses whitespace. Its `v6_alg_03` is original T04, `v6_ana_02` is T09,
and `v6_logic_01_trans` is T33 up to variable spelling and grouping. Its
`v6_logic_02_or_comm` is original Round 4 H15. The stopped v6 record remains
diagnostic evidence and is excluded from the longitudinal denominator.

## Comparison layers

1. **Preservation on the same original 40 problems.** Index every saved attempt,
   retain every failure, check the original request identity and replay saved
   MORPH inputs through v0.8.0 and the current compiler under the same profile,
   verification and local-repair budget. This requires no model inference.
   Independently audit Direct/assisted outputs with the same private oracle.
   Preserve archived outcomes, evaluator corrections and compiler changes as
   different observations. Report first pass and recorded final attempts
   separately; do not fabricate a new repair conversation from old responses.
2. **TeX D on the same original 40 problems.** The frozen suite already marks D
   as pending implementation. Fill that missing arm using the original problem
   statements, a fixed validated TeX grammar and the original model budget.
   Reuse an existing exact request identity whenever present, and evaluate each
   response on both compiler versions. Retain unsupported cases in the fixed
   denominator. This manifest only plans this layer; it does not issue requests.
3. **Existing extension fixtures.** Inventory existing TeX absolute-value,
   theorem-scope, dependent bridge and structured-statement tests and frozen
   support probes. Map each to the changed implementation and existing theorem
   IDs before considering missing cells. A newly accepted source syntax is not
   automatically a theorem that the previous compiler could not prove using
   another supported source form. Do not fabricate constant variants or combine
   different frontend successes into an oracle performance figure.

## Evidence integrity and limits

`benchmarks/continuity_repair/build_manifest.py` verifies the frozen suite/oracle hashes, all three
model identities, all 480 cell identities, all 908 attempt identities, initial
prompts against frozen templates, options, preceding response in each repair,
and the mandatory raw response and source for every attempt. It records hashes
for available ancillary artifacts and explicitly marks any absent diagnostic
logs as unavailable, with counts by role. For example, Git revision `2b075177`
contains `T01_A_direct_lean_attempt0_source.lean` but not the referenced
`T01_A_direct_lean_attempt0_kernel.log` in the Llama artifact directory. The
missing log is not silently reconstructed or described as recovered. Saved
responses and sources are sufficient for a fresh replay; that replay is new
verification evidence, not the original log.

The index retains response/source/request hashes and all recorded failed
outcomes. Its output is deterministic; it refuses to
replace a different existing output. It does not use the network, generate model
responses, alter source code, publish results or edit the archived observations.

The wrapper catalogue is an inspection, not a corrected success score. The
original fence extractor accepts fewer labels than modern output conventions;
any wrapper-only correction must be separately documented and replayed without
changing mathematical code, adding imports, constructing a missing theorem
signature or giving the private target to the model. A high Direct Lean score
is not itself evidence of a defect, and the earlier low score is not a target
that subsequent results must reproduce.

This audit and the generated manifest establish a reproducible comparison
design and an evidence inventory. They do not claim that the replay, TeX D
evaluation or extension-effect measurement has already completed.

## Execution and version boundaries

The saved-response replay uses the v0.8.0 compiler and the frozen pre-alias-fix
candidate `66eb580e232102ca437e23fe6827309cedbbe57f47888da98690f7dd50e10b0e`.
It is an original-corpus, same-response compiler comparison, not an exact rerun
of the historical Round 7 compiler `1527c98a`. Historical outcomes remain their
own column. The replay's corrected fence handling and stricter single-public-
theorem/exact-statement gate are evaluator differences, not model improvements.
Stored repair responses retain their historical feedback trajectory; report
first-pass acceptance separately from acceptance among the recorded attempts.

The active replay was moved from the working tree to a byte-identical immutable
snapshot, preserving completed checkpoints and the runtime theorem indexes.
The snapshot manifest pins source assets, benchmark helpers, runtime cache
files and configuration. The Lean workspace remains v4.35.0 / Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

Independent raw-source inventory for Qwen 4B Direct found 79 attempts, 72
`lean4` fences, 7 `lean` fences, complete named theorem signatures in all 79,
and no imports in any response. All 72 `lean4` responses were stored with their
entire fences by the historical extractor. These are packaging and environment
facts, not successful proof counts. See
`.morph_cache/continuity_audit_20261218/qwen4b_direct_source_audit.json`.

The v6 run stopped at 60 of 228 planned records. Its `RETIRED.json` marker is
checked by the runner and blocks restart. Original run artifacts are preserved.
The original D pilot remains four problems / seven responses / one accepted
problem; its full-run gate records a hold. A separate revised D bundle preserves
all initial prompts and exact first-request identities while recording the
general logical-alias and repair-feedback corrections. Old and revised repair
responses must not be selected by outcome or pooled into one pass@2 score.

`benchmarks/continuity_repair/feature_delta_inventory.json` maps ten extension
areas to existing implementation files and verification evidence. Its two
matched saved assumption-return responses show a v0.8.0-to-candidate compiler
gain under their recorded diagnostic protocol. They are not added to the
original 40-problem denominator and are not new independent model samples.

### TeX logical aliases: offline diagnostic (2026-12-18 KST)

This diagnostic preserves the original Round 7, 40-problem reference suite and
the saved Arm D pilot responses. It adds no model requests and does not change
the mathematical problems, prompts, inference budgets, or historical results.

The comparator is the immutable current-compiler snapshot
`66eb580e232102ca437e23fe6827309cedbbe57f47888da98690f7dd50e10b0e`.
The isolated alias candidate has source fingerprint
`4770e5a06f33808ab1f6a3186cae0207e7bdd31559e38c24fdc1159f9f29255d`.
These identify compiler source snapshots, not new benchmark suites.

#### Change and method

The proof-line converter already recognized `\wedge` as conjunction and
`\vee` as disjunction. Two entries in `_TEX_REL_MAP` add their standard TeX
aliases, `\land` and `\lor`, with the same meanings. The lexer still consumes
the entire macro name before an exact lookup; longer unsupported names such as
`\landscape` remain errors. This is a generic lexical change with no theorem,
case ID, numerical constant, or benchmark-specific proof rule.

The focused tests cover nested logical structure, complete theorem/proof
statement and step preservation, rejection of unsupported macro prefixes, and
the existing implication boundary. In particular, `\to` remains supported in
theorem statements and rejected inside TeX proof-line propositions. The alias
change does not add proof-line implication support.

Both compiler snapshots use the original TeX statement as
`statement_source`, full `verify=True` compilation, at most two local compiler
repairs, and the same 45-second per-Lean-invocation limit. Successful outputs
then undergo the same independent kernel, exact-type, and axiom audit. The
diagnostic records source/response hashes, pins both compiler fingerprints, and
checks the unchanged original pilot hash on completion.

#### Observed controls

| Authored control | Comparator | Alias candidate | What was checked |
|---|---|---|---|
| Proof step `Q and P` for the original conjunction target | Accepted | — | The existing supported spelling works |
| Same proof step written `Q \land P` | Rejected: `UNSUPPORTED_TEX_MACRO` | Accepted | The alias gap is repaired |
| Proof step changed to `Q \lor P`, with the conjunction theorem header retained | — | Rejected: `TEX_PROOF_GOAL_MISMATCH` | Proof conclusion still must match the theorem header |

Both accepted positive controls proved
`∀ (P Q : Prop), P ∧ Q → Q ∧ P`, matched the expected type, and had an empty
axiom set. The last control is **not a false mathematical theorem control**:
from `P ∧ Q`, the weaker conclusion `Q ∨ P` is valid, but it does not establish
the declared conclusion `Q ∧ P`. Rejection occurred in the proof/header
consistency check before kernel compilation; the independent exact-type audit
was not reached for that control.

#### Saved pilot replay and limits

The replay completed for **seven saved responses covering four problems**, not
seven independent problems. No response was regenerated or edited.

| Saved problem | Attempts replayed | Accepted before | Accepted after |
|---|---:|---:|---:|
| T01 | 2 | 0 | 0 |
| T19 | 1 | 1 | 1 |
| T30 | 2 | 0 | 0 |
| T35 | 2 | 0 | 0 |

All seven acceptance outcomes were unchanged. The authored controls establish
the alias repair; the saved pilot provides no recovered acceptance from that
repair. In particular, both stored T30 attempts still failed. These observations
do not establish overall TeX generation accuracy or a performance improvement
on the full 40-problem suite.

#### Evidence

All paths below are relative to the repository root:

- `.morph_cache/continuity_audit_20261218/compiler_66eb_snapshot/`: immutable comparator.
- `.morph_cache/continuity_audit_20261218/tex_alias_candidate/`: isolated two-line alias candidate.
- `.morph_cache/continuity_audit_20261218/round7_tex_extension/pilot_results.json`: original saved pilot; SHA-256 `860b0bfe5803926cad60c0031f7d261321c7f3401aab8d5c7865649867750ac7`.
- `.morph_cache/continuity_audit_20261218/tex_alias_diagnostic.json`: four authored controls, seven saved-response replays, and final fingerprint checks; `complete=true` and `all_fingerprints_verified_at_end=true`.

The benchmark comparator remains the immutable snapshot even if the alias fix
is subsequently integrated into the working tree. An updated compiler must
receive its own recorded fingerprint; results from the two versions must not
be combined under one version label.

## Completed component: original40 Qwen 4B Direct Lean

All 79 saved attempts (40 initial responses and 39 historical repairs) were
re-evaluated without new inference. First-pass exact acceptance is **3/40**;
acceptance among the recorded attempts is also **3/40**. The accepted problems
are T31, T32 and T33. Every accepted response passes kernel, exact-statement and
axiom checks; all axiom lists are empty. The historical record accepted only
T33. The additional T31 and T32 proofs (`exact h.1` and `exact Or.inl h`) were
already present in the original `lean4`-fenced responses and require only
correct removal of the wrapper. No imports, target type or proof were added.
This is corrected evaluation of saved outputs, not a new model generation run
or a newly executed current repair conversation.

None of the 79 responses contains an import. Missing tactics, identifiers and
typeclass instances appear in many failed diagnostics. This does not establish
that adding imports would fix every proof: T30, for example, returns the two
conjuncts in the wrong order. The log fragments are diagnostic evidence, not
an exhaustive root-cause attribution for every failure.

Evidence: `.morph_cache/continuity_audit_20261218/qwen4b_direct_completed.json`
and `qwen4b_direct_source_audit.json`. These completed Direct results are not
comparable to the archived V4 19/24 score with a supplied Lean target and
Mathlib environment on a different problem set.

## Observed extension case within original40

The revised TeX pilot's Llama T30 first response is a single captured source
accepted by the alias-fixed candidate `4770e5a0…` and rejected by v0.8.0 for
unsupported proof-line `\land`. The candidate preserves the statement and
passes kernel/exact/clean checks with an empty axiom list and no local repair.
This is support for an alternative source spelling on an existing mathematical
problem, not a claim that conjunction commutativity was previously unprovable.
The response was not edited or regenerated between compiler evaluations.
Evidence is frozen in
`.morph_cache/continuity_audit_20261218/tex_t30_saved_response_gain.json`.

## Revised D pilot reviewed; original40 D execution resumed

The fixed v2 pilot completed all 12 cells (four predeclared original problems
for each of the three pinned models), with 17 request/response/receipt records.
Four original Qwen 4B first requests were reused, and 13 new requests were
needed for the other model/case inputs and changed feedback. All responses
ended normally at 71–190 generated tokens under the unchanged 384-token cap.
Every response receipt confirmed context 32768; all accepted results passed
independent kernel, exact-statement and allowed-axiom checks.

| Four-case pilot only | v0.8.0 first / recorded final | Alias-fixed candidate first / recorded final |
|---|---:|---:|
| Llama 3.1 8B | 1/4 / 1/4 | 2/4 / 2/4 |
| Qwen 3.5 9B | 3/4 / 3/4 | 4/4 / 4/4 |
| Qwen 3.5 4B | 1/4 / 1/4 | 1/4 / 1/4 |

The T30 alias gain is present for Llama and Qwen 9B. Qwen 4B still produces
unsupported proof-line forms even after explicit grammar feedback. Its T35
also adds unused universal binders; this is statement-shape drift, not false
arithmetic. Llama T35 changes the original numerical equality into a false
universal characterization of Pythagorean triples. These failures remain scored
as failures. There were no infrastructure/provenance or control-consistency
blockers. This review does not justify a full-suite success-rate claim.

The concrete `pilot_review.json` records `proceed_D_only` and binds the pilot
result and manifest hashes. The full D-only run is now using the same original
40 problems and fixed v2 protocol. Exact pilot requests and evaluations are
reused. Check `benchmarks/continuity_repair/status.py` for live progress; full
original-corpus replay and D evaluation are not yet complete.

### Alias-only change and the original A/B/C/E replay

The A/B/C/E results retain their actual executed `66eb580e…` provenance.
A separate static source/input assessment found that the later `4770e5a0…`
change consists solely of two TeX proof-line alias entries. The native A/B path
and the Python/Discourse proof paths, with the original 40 marker-free TeX
statements, do not consult those entries. All 40 input statements and the caller
paths are recorded in
`.morph_cache/continuity_audit_20261218/tex_alias_original40_static_scope.json`.
This supports applying the unchanged-path findings without duplicating the 908
attempts solely for this alias patch. It is not whole-program formal equivalence
and does not relabel the executed `66eb…` results as an executed `4770…` replay. D keeps
its separate `4770…` execution identity.

### Completion reports

`benchmarks/continuity_repair/summarize.py --watch` validates the hashed original
attempt index, pinned compiler identities, complete denominators and acceptance
receipts. It publishes each phase only after all 908 original saved attempts or
all 120 D model/problem cells respectively complete, and exits when both are
complete. It makes no model calls and performs no compilation. The resulting
`comparison_summary.json` and `comparison_summary.md` are written under the
continuity audit cache directory. Pending phases have no projected score.
