# Security and Soundness Policy

## Private Repository Handling
MORPH contains unpublished mathematical research and must remain **private** until explicitly authorized for public release by the author (Park Junhu).
- Do not enable public visibility, GitHub Pages, public releases, public mirrors, or public gists.
- Never commit API keys, GitHub tokens, SSH keys, `.env` files, or unrelated private research repositories.

## Compiler Security & Injection Boundaries
MORPH implements explicit boundary checks (`src/morph/security.py`) to prevent untrusted mathematical sources (including LLM outputs) from injecting raw Lean syntax, tactics, axioms, or file-system traversals:
- Raw Lean syntax (`:= by`, `#print`, `axiom `, `sorry`, `admit`, `import `) is rejected in Python, TeX, and Discourse source inputs.
- Identifier validation (`validate_identifier`) blocks syntax-breaking or injection characters in theorem and binder names.
- All forward-compiled theorems undergo kernel verification and axiom auditing (`audit_lean_source_and_output`); any `sorryAx` or custom axiom causes immediate rejection (`status = OPEN`).
- All reverse-compiled expositions embed traceable cryptographic digests (`% MORPH_SYNC_MANIFEST`) and are auditable via `./morph audit-exposition` and `./morph sync`.

## Reporting Issues
Report security, privacy, or soundness vulnerabilities directly to the repository owner privately. Do not disclose sensitive findings publicly.
