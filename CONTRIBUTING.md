# Contributing to MORPH

MORPH is an independent mathematical compiler research project — *Toward an
LLVM for Mathematics: compiling mathematics instead of training models* —
combining a mathematical theory of proof representation, certified
translation, and bidirectional compilation with its executable
implementation, verified by the Lean 4 kernel.

## Licensing Your Contributions (BSD 3-Clause)

MORPH is released under the BSD 3-Clause License (see [LICENSE](LICENSE);
rationale: [docs/LICENSE_RATIONALE.md](docs/LICENSE_RATIONALE.md)).

- **Inbound equals outbound.** By submitting a contribution (code,
  documentation, proofs, benchmarks, or data), you agree that it is
  provided under the BSD 3-Clause License.
- **Attribution is preserved.** The copyright notice (© 2026 Park Junhu)
  and license notices remain intact; scholarly credit is governed by
  citation norms ([CITATION.cff](CITATION.cff)).
- **No CLA, no copyleft.** There is no contributor license agreement and
  no obligation to publish derivative works. You retain copyright in your
  contributions and grant the freedoms described in the license.
- Do not submit contributions you are not willing to license under
  BSD 3-Clause.

## What MORPH Welcomes

- Mathematical compiler theory: scoped typed proof IR, certified
  transformations, bidirectional compilation, Lean 4 metatheory.
- Mathematical linguistics and information theory: Lambek/Montague/DRT
  infrastructure, information-sufficiency results, representation
  complexity.
- Frontends and semantics: Python, TeX, controlled mathematical
  discourse, non-scalar semantic certification.
- Benchmarks, tooling, documentation, tests — including negative results
  and honest boundary documentation.

Contributions must adhere strictly to MORPH's soundness, epistemic
honesty, and reproducibility standards.

## Mandatory Soundness Policy
The following are strictly forbidden in any code, proof, or benchmark:
- `sorry`, `admit`, `sorryAx`, or unauthorized custom Lean axioms.
- Hidden assumptions, theorem weakening, theorem substitution, or fabricated proof steps/dependencies.
- Fabricated tactic traces or misrepresented proof reconstructions (a
  certified alternative derivation must never be presented as recovery of
  the original proof).
- Circular correctness definitions (e.g., defining semantic equivalence as successful compilation).
- Benchmark-specific hardcoded translation or decompilation scripts.
- Hidden LLM dependencies inside deterministic compiler or reverse-compiler paths.

## Required Verification Before Committing
1. Build all Lean 4 metatheory modules cleanly with the pinned toolchain
   (`lean-toolchain`, currently `leanprover/lean4:v4.36.0`):
   ```bash
   lake build Morphed
   ```
   Expect zero errors and zero warnings.
2. Run the full regression and adversarial test suite:
   ```bash
   python3 -m unittest discover -s tests -p 'test_*.py' -v
   ```
3. If benchmark reporting or derived documents changed, regenerate and
   verify consistency:
   ```bash
   python3 benchmarks/scripts/report_benchmarks.py --check
   ```
4. Audit new Lean declarations with `#print axioms` to confirm only
   standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) or
   none are used.
5. Clearly label epistemic status in documentation (`KERNEL-VERIFIED
   THEOREM`, `ABSTRACT METATHEORETICAL GUARANTEE`, `EXECUTABLE
   IMPLEMENTATION GUARANTEE`, `EXPERIMENTALLY VERIFIED BEHAVIOR`,
   `CONDITIONAL RESULT`, `OPEN OBLIGATION`).
6. Never commit credentials, local caches (`.lake/`, `.morph_cache/`,
   `__pycache__/`), model weights, or unrelated private repositories.

## Benchmark Integrity

- The frozen benchmark protocol, prompts, model digests, and raw records
  are immutable history; never edit them to improve reported results.
- Headline benchmark numbers appear only in machine-generated README
  sections produced by `benchmarks/scripts/report_benchmarks.py`; never
  hand-edit numbers between the auto-generated markers.
- Preserve unfavorable and inconclusive results; report unsupported
  examples as failures or unsupported cases, never as silently excluded
  observations.
- New experimental arms require an explicit, documented protocol
  amendment before execution.

## Development Provenance and AI Assistance

MORPH is developed under the author's mathematical direction with locally
hosted language models (see
[docs/DEVELOPMENT_MODEL_PROVENANCE.md](docs/DEVELOPMENT_MODEL_PROVENANCE.md)
and [benchmarks/development_models.json](benchmarks/development_models.json)).
Contributions from AI-assisted workflows are welcome, with these
requirements:

- Disclose substantial AI assistance in the pull request description.
- The submitter remains accountable for every line; the deterministic
  verification gates above are the arbiter of correctness, not the model.
- The deterministic verification path (compiler, reverse compiler,
  reporting) must remain free of LLM inference; no contribution may
  introduce a model dependency into it.

## Documentation Sync

Update the relevant living documents with substantive changes:
`PROGRESS.md`, `CHANGELOG.md`, `PROOF_LEDGER.md`, `OPEN_OBLIGATIONS.md`,
and the `docs/` research reports. Citation metadata lives in
`CITATION.cff`; its bibliographic naming convention (family `Junhu`,
given `Park`) is an explicit authorial decision — do not reverse or
"normalize" those fields.

## How to Submit

1. Fork the repository and create a focused branch.
2. Make your change under the soundness policy above; keep commits
   incremental and descriptive.
3. Run the full verification gates locally; all must pass.
4. Open a pull request against `main` describing the mathematical and
   engineering content, the verification evidence, and any AI assistance.

Questions and ideas are welcome via GitHub issues on `nllerpark/MORPH`.
