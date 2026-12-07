# MORPH CLI Reference

All commands listed here are implemented in `src/morph/cli.py` and invoked via `./morph` (or `python3 -m src.morph.cli`).

## Forward Compilation Commands

| Command | Description | Key Flags |
|---------|-------------|-----------|
| `./morph parse <file>` | Parse TeX, Python, or Discourse source into unified AST & IR | `--frontend {tex,python,discourse}`, `--json` |
| `./morph lower <proof>` | Lower proof source to normalized Typed Proof IR | `--statement <stmt>`, `--frontend`, `--statement-frontend`, `--json` |
| `./morph compile <proof>` | Emit standard Lean 4 source without invoking verifier | `--statement`, `--out <out.lean>`, `--profile {lean-core,lean-mathlib}`, `--diagnostics-out`, `--json` |
| `./morph verify <proof>` | Compile to Lean 4 and verify in Lean kernel with axiom audit & certificate | Same as `compile` |
| `./morph explain <diag.json>` | Render compiler diagnostics JSON in mathematical terms | — |
| `./morph protocol <req.json>` | Process a local-LLM JSON submission request | — |

## Reverse Compilation & Exposition Commands (Zero LLM)

| Command | Description | Key Flags |
|---------|-------------|-----------|
| `./morph decompile [File.lean]` | Deterministically decompile Lean declaration(s) to TeX/Markdown/JSON | `--module <Mod>`, `--theorem <name[,name2]>`, `--format {tex,markdown,json}`, `--level {statement,dependency,structured-proof,exposition,audit}`, `--profile {lean-core,lean-mathlib}`, `--out <path>`, `--json` |
| `./morph document` | Generate Level 6 dependency-ordered project mathematical document | `--file <File.lean>`, `--module <Mod>`, `--theorems <a,b>`, `--root-theorem <name>`, `--title <str>`, `--format {tex,markdown,json}`, `--profile`, `--out <path>` |
| `./morph roundtrip <File.lean>` | Decompile Lean theorem to controlled discourse and verify forward Lean round-trip | `--theorem <name>`, `--profile`, `--json` |
| `./morph audit-exposition <doc>` | Audit embedded `MORPH_SYNC_MANIFEST` and check for forbidden axioms or `sorry` | — |
| `./morph sync <doc>` | Detect stale mathematical exposition and classify Lean changes (`UNCHANGED`, `STYLISTIC_ONLY`, `SEMANTICALLY_EQUIVALENT`, `MATHEMATICAL_STRENGTHENING`, `MATHEMATICAL_WEAKENING`, `INCOMPATIBLE_CHANGE`, `UNKNOWN`) | `--file <Updated.lean>`, `--profile` |
