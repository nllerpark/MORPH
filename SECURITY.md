# Security and Soundness Policy

## Scope and Supported Versions

MORPH is public research software. Security findings for MORPH cover both
classical software security (injection, path traversal, credential leakage)
and *mathematical soundness integrity* — the project's core trust
properties. A soundness regression (a `sorry` reaching a verified artifact,
an unauthorized axiom, a mutated theorem statement, an unsound certified
transformation, or a benchmark report that misrepresents raw observations)
is treated with the severity of a security vulnerability.

| Version | Supported |
| ------- | --------- |
| `v0.7.0` (current) | Yes |
| Earlier research releases | Best effort only |

## Public Repository and Private Research Handling

The canonical repository `nllerpark/MORPH` was made public on 2026-12-09
(`v0.7.0`) under the explicit authorization of the author (Park Junhu).
Public visibility of this repository does not authorize publication of
related work. The following must never be committed to any MORPH
repository or mirror:

- API keys, GitHub tokens, SSH keys, `.env` files, or credentials of any
  kind.
- Model weights, inference logs containing private data, or unrelated
  private research repositories and manuscripts.
- Unpublished mathematical results.

## License and Downstream Policy (BSD 3-Clause)

MORPH is released under the BSD 3-Clause License (see [LICENSE](LICENSE)
and the rationale in [docs/LICENSE_RATIONALE.md](docs/LICENSE_RATIONALE.md)):
anyone may use, modify, and extend it — including in commercial and
proprietary settings — provided the copyright and license notices are
preserved (© 2026 Park Junhu).

This policy is maintained for the upstream canonical repository.
Downstream forks, open or proprietary, are free to exist under the
license, but note:

- Verification receipts are tied to exact sources: a fork that modifies
  compiler behavior invalidates prior kernel-verification and benchmark
  records, which describe the upstream lineage that produced them.
- Soundness findings in derived works are requested to be reported
  upstream so that the canonical proof ledger and published verification
  records remain trustworthy for all users.
- Documented trade-offs of BSD 3-Clause: no explicit patent grant, and no
  requirement that downstream improvements be published.

## Compiler Security & Injection Boundaries
MORPH implements explicit boundary checks (`src/morph/security.py`) to prevent untrusted mathematical sources (including LLM outputs) from injecting raw Lean syntax, tactics, axioms, or file-system traversals:
- Raw Lean syntax (`:= by`, `#print`, `axiom `, `sorry`, `admit`, `import `) is rejected in Python, TeX, and Discourse source inputs.
- Identifier validation (`validate_identifier`) blocks syntax-breaking or injection characters in theorem and binder names.
- All forward-compiled theorems undergo kernel verification and axiom
  auditing (`audit_lean_source_and_output`, `src/morph/backend/verifier.py`);
  any `sorryAx` or unauthorized axiom causes immediate rejection
  (`status = OPEN`).
- All reverse-compiled expositions embed traceable cryptographic digests (`% MORPH_SYNC_MANIFEST`) and are auditable via `./morph audit-exposition` and `./morph sync`.
- The public CI workflow (`.github/workflows/`) rebuilds the full Lean
  metatheory and re-runs deterministic verification on every push to the
  default branch; no LLM server is required.

## Reporting Issues
Report security, privacy, or soundness findings privately:

1. Preferred: GitHub private vulnerability reporting (**Security** tab →
   *Report a vulnerability*) on `nllerpark/MORPH`.
2. Alternative: contact the maintainer directly via GitHub (`@nllerpark`).

Do not disclose sensitive findings in public issues until a fix or
mitigation is available. MORPH is a research project maintained on a
best-effort basis: there is no bug bounty and no service-level agreement.
Confirmed fixes land in the next research release and are recorded in the
project ledgers (`PROGRESS.md`, `CHANGELOG.md`, `OPEN_OBLIGATIONS.md`).
