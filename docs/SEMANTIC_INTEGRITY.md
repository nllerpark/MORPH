# Semantic Integrity Layer (SIL)

The **Semantic Integrity Layer** (SIL) is a lightweight, machine‑checked
facility that guarantees the *semantic fidelity* of the MORPH compilation
process.  It does **not** replace formal proofs of type‑preservation or
semantic‑preservation; instead it provides an *independent* artifact linking the
original source program to the generated Lean code.

## Core idea

1. **Fingerprint the source** – Compute a cryptographic hash (SHA‑256) of the
   source file.
2. **Embed the fingerprint** – Prepend a comment ``-- source fingerprint: <hex>``
   to the generated Lean file.
3. **Verification** – When a Lean file is inspected, recompute the hash of the
   purported source and compare it to the embedded value.

If the fingerprints differ, the Lean file cannot be the result of a faithful
translation of that source, indicating a *semantic integrity violation*.

## Why a fingerprint?

* **Independence** – The hash is computed outside of Lean, so the integrity
  check does not rely on any Lean definitions or tactics.
* **Determinism** – SHA‑256 is collision‑resistant; two distinct source files are
  astronomically unlikely to produce the same fingerprint.
* **Simplicity** – The approach works with the current minimal prototype and can
  be replaced by richer certificates (e.g., proof terms) in later milestones.

## Integration with MORPH

The Python module `src/semantic_integrity.py` implements the workflow.  The
translator (`src/morph_translator.py`) is reused unchanged; after translation the
fingerprint is added automatically.

## Limitations

* The fingerprint only guarantees that the *exact* source file produced the Lean
  file; it does not prove that the *semantics* of the source were preserved.
  That property is captured by the formal theorems in `SemanticIntegrity.lean`
  (type‑preservation, evaluation preservation).
* If the source is deliberately altered while keeping the same hash (an
  impossibly hard cryptographic attack), the check would be bypassed.

## Future work

* Replace the fingerprint with a *semantic certificate* – a Lean term that
  proves equivalence between source and target semantics.
* Extend the layer to handle richer language features (quantifiers, binders,
  inequalities) and to record assumptions and conclusions explicitly.

