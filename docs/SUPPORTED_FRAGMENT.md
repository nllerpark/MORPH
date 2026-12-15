# Supported fragments and trust boundary

## Forward compilation

The Python, controlled-discourse, and TeX front ends parse documented subsets
into a shared AST and typed proof IR. Unsupported syntax is diagnosed. Lean
elaboration and kernel verification are separate steps; successful parsing or
translation does not imply a proof.

In a TeX theorem with declared scalar variables `x` and `y`, a proof line
accepts a coefficient such as `3xy` when the variable names determine a unique
product. Use `*` to spell out products with ambiguous names.

## Dependent Nat/Fin core

`MorphDependentCore.lean` defines an intrinsically typed, context-indexed
fragment with Nat expressions, `Fin` indexed types, dependent Pi families,
lambda, and application. Its simultaneous substitution preserves dependent
context suffixes. The formal development proves renaming and substitution
evaluation, dependent codomain transport, and application compatibility. A
concrete `Fin` example substitutes an index and changes its result type.

`MorphSerializedDependent.lean` and `MorphSerializedWire.lean` define a
restricted serialized syntax, reject malformed or unsupported wire nodes, map
stable binder identities to scoped indices, and prove source interpretation
preservation for accepted Nat/Fin/Pi terms. The theorem
`certificate_source_semantics` composes the checked wire certificate with that
source interpreter.

This is a theorem about the formal serialized fragment and its Lean checker. It
does not prove that every Python decoder or emitter execution implements that
fragment. The JSON/parser boundary and arbitrary Lean expressions remain outside
that correspondence theorem. The reverse compiler must retain hazards unless
its exact decoded expression, statement, proof term, dependencies, and kernel
receipt satisfy the applicable checks.

## Reverse compilation and certification

MORPH exposes distinct states for semantic decoding, statement validation,
proof reconstruction, round-trip verification, and independent synthesis. A
replayed Lean proof is not independent synthesis. Unsupported expressions,
unresolved typeclass evidence, lossy syntax, and unverified dependencies fail
closed. A `Nat.card`, `Fintype.card`, tensor, or linear-map node being represented
in the IR is not itself a certificate.

The checker’s trust boundary includes the pinned Lean toolchain and Mathlib
environment, the Lean kernel, the receipt validator, and the exact input and
environment digests. The Python implementation is tested adversarially, but
tests are not a universal correctness proof.

## Formal foundations

`MorphDependent.lean` contains the earlier dependent substitution development;
`MorphDependentCore.lean` is the separate intrinsically typed Nat/Fin/Pi core.
`MorphSerializedWire.lean` carries the source-to-core preservation theorem.
Other metatheory modules prove properties of their stated abstract models. Do
not infer an executable end-to-end refinement theorem from those model results.
