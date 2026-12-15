# MORPH source language

This document describes the user-facing source forms accepted by MORPH. The
compiler translates supported proof descriptions into Lean and asks Lean to
check the generated declaration. Syntax acceptance is not itself a proof: every
claim is subject to the selected Lean environment and its kernel.

## Python proof descriptions

A Python source file may declare one or more proof functions. A proof function
has a proposition-valued return annotation and contains named assumptions and
proof steps. The supported subset is deliberately smaller than Python. It does
not execute arbitrary Python code, import modules for evaluation, or treat
comments and strings as proof evidence.

```python
def addition_commutes(a: Int, b: Int) -> Prop:
    result = have(a + b == b + a, by="ring")
    return result
```

Grammar rules:
- Write a single `def <name>(...) -> Prop:` function. Do not write `import` statements, helper functions, `for`/`while` loops, or floating-point literals.
- Parameters become theorem binders matching the statement's universally quantified variables and types in order.
- Use `h = assume(P)` only for hypotheses stated in the theorem.
- Use `h = have(P, using=[...])` for proof steps. Omit `by` for automatic proof search or use a supported procedure (`by="ring"`, `by="omega"`, `by="simp"`, `by="grind"`).
- Use `==` for mathematical equality, `!=`, `<`, `<=`, `>`, `>=` for comparisons, `*` for multiplication, and `**` for powers (for example, `3 * x ** 2`).
- Return the final proof handle whose proposition matches the theorem conclusion.

Supported proof expressions include variables, integer and natural literals,
arithmetic operations, equality and order comparisons, logical connectives,
quantifiers, and selected algebraic operators. The available expression and
proof constructors are determined by the frontend and the active compiler
profile. Unsupported syntax is diagnosed rather than guessed or silently
weakened.

The type annotations `Int`, `Nat`, `Rat`, `Real`, and `Prop` identify common
source types. Algebraic structures and maps require explicit supported type
annotations and typeclass evidence. Coercions, implicit arguments, and
instance search are accepted only when the generated Lean expression can be
elaborated against the intended declaration.

## Controlled mathematical discourse

The discourse frontend accepts a structured theorem, explicit binder lines, a
goal, proof steps, and a closing marker. A compact example is:

```morph
Theorem addition_commutes:
Let a, b in Int.
Goal: a + b = b + a.
Have h: a + b = b + a.
QED.
```

Exact line grammar:
- `Theorem <name>:` starts the declaration.
- `Let <vars> in <Type>.` declares binders (`Nat`, `Int`, `Rat`, `Real`, `Prop`; omit if there are no variables).
- `Assume h1: <prop>.` introduces each hypothesis stated in the theorem (never add extra assumptions).
- `Goal: <prop>.` states the conclusion. Use `*` for multiplication, `^` for powers, `=` for equality, and `<=`, `>=`, `!=`, `<`, `>`, `and`, `or`, `implies(P, Q)`.
- Proof steps use unique names: `Have h: <prop>.`, `Since h1, h2, s1: <prop>.`, or `Therefore <prop>.`.
- `QED.` closes the proof.

Every bound name has a declared type. Proof steps may refer only to available
assumptions and prior steps, and must not reuse step names. A conclusion must
match the stated goal. The frontend preserves the proof dependencies and emits
a Lean theorem for final checking.

## TeX proof subset

The TeX frontend reads a supported theorem environment and an associated proof
environment. It recognizes a constrained mathematical notation for binders,
propositions, equalities, order relations, arithmetic expressions, and a
limited collection of proof commands. The parser is not a general TeX engine.
Macros, custom environments, or notation without a checked translation are
reported as unsupported.

The theorem body uses TeX notation. Inside `proof`, use controlled discourse
lines such as `Have h: P.` and `Since previous, h: P.`. Write multiplication
explicitly in proof lines, for example `3*x^2`. The emitted Lean statement is
compared with the parsed target before proof checking.

```tex
\begin{theorem}[addition_commutes]
\forall a, b \in \mathbb{Z}, a + b = b + a
\end{theorem}
\begin{proof}
Have h: a + b = b + a.
QED.
\end{proof}
```

## Types and propositions

The source representation distinguishes terms from propositions. Equality
requires terms with compatible types. Arithmetic relations require operands
whose source types admit the selected operation. Logical implication and
conjunction are propositions; they are not treated as executable Boolean
tests. Quantifier binders extend the context for their bodies.

The frontend may represent a proposition using a typed intermediate
representation. That representation records operators, operand types, binder
scope, and references to local evidence. The Lean emitter maps supported
constructors to Lean syntax. A checker validates generated declarations in the
chosen environment; unsupported or ambiguous nodes fail closed.

## Names, scope, and dependencies

Source identifiers are resolved in lexical scope. A binder introduces a fresh
binding for its body, and shadowing does not change the identity of references
already resolved in an outer scope. Proof-step names are unique within their
declaration. A reference to an unknown name or a forward proof-step reference
is an error.

When a frontend carries stable binding identifiers, decoding checks that each
identifier resolves to one binding in the active scope. Dependent expressions
must preserve binder order and the dependencies of later types on earlier
values. A failed scope, index, or type check is not repaired by renaming to a
nearby variable.

## Proof procedures

Proof procedure names select compiler-supported tactics or proof constructors.
Examples include simplification and arithmetic normalization where enabled by
the profile. The procedure must produce a term accepted for the exact target
proposition. A procedure name is not a certificate, and a successful text
generation stage is not a kernel result.

The compiler reports parsing, type checking, proof construction, elaboration,
and kernel verification as separate stages when those stages are available.
An unsupported proof procedure remains unsupported. No source annotation may
authorize bypassing Lean's type checker or kernel.

## Output and trust boundary

Generated Lean is ordinary source code. The final verification step checks
the declaration under the selected Lean toolchain and imported libraries.
When a caller supplies an expected theorem statement, the verifier checks the
generated declaration against that statement rather than trusting the
generated declaration's own type.

The guarantees apply only to constructors for which the implementation and
formal support justify them. Tests exercise the Python implementation, but do
not prove that every possible serialized input is translated correctly. The
dependent core theorem covers its explicitly defined Nat, Fin, and function
fragment; it does not establish a universal correctness theorem for all
Python, discourse, or TeX input.

## Unsupported cases

The source language does not promise support for arbitrary Python, arbitrary
TeX, unrestricted natural-language proofs, custom Lean macros, untracked
coercions, or all typeclass-driven constructions. Unsupported cases retain a
diagnostic and cannot be counted as verified proofs. Users should narrow the
input to a supported fragment or provide a Lean declaration that can be
checked independently.
