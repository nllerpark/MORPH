# MORPH source and compiler overview

MORPH translates a documented subset of mathematical Python, controlled
mathematical discourse, and TeX into a shared typed representation and Lean 4.
The reverse path reads elaborated Lean declarations and emits structured
mathematical exposition when the source expression remains representable.

## Main components

- `src/morph/frontends/`: parsers for Python, discourse, and TeX.
- `src/morph/ast_nodes.py`, `types.py`, and `ir.py`: shared syntax and typed IR.
- `src/morph/passes/`: validation, lowering, dependency analysis, and
  transformations.
- `src/morph/backend/lean_emitter.py`: Lean source generation.
- `src/morph/reverse/`: Lean environment extraction, expression decoding,
  proof reconstruction, and certificate validation.
- `src/lean/`: formal models and checked metatheory.

## Compilation stages

Parsing, type checking, semantic validation, statement preservation, Lean
elaboration, kernel verification, and dependency/axiom auditing are distinct
stages. A caller must inspect the stage-specific status; no earlier stage stands
in for a later one. The supported fragments and their proof boundary are
specified in [SUPPORTED_FRAGMENT.md](SUPPORTED_FRAGMENT.md).

## Fail-closed behavior

Unknown syntax is preserved as opaque only where the reverse representation can
retain it exactly; otherwise decoding fails. A semantic hazard blocks
certification. Instance arguments, binder identities, universes, and dependent
indices are retained when the decoder has evidence for them. Pretty-printed
names alone are not identity evidence.
