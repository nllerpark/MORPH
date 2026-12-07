# MORPH Compact Canonical Source Specification (Round 4 MDL-Compressed)

Compresses the prompt-level grammar description by >68% relative to `MORPH_SOURCE_SPEC.md`
while preserving zero-distortion coverage of every MORPH Python proof construct.

```text
MORPH Python Proof Spec (compact):
Output ONLY one ```python ... ``` block containing `def name(params) -> Prop:`.
Types: Nat, Int, Rat, Real, Complex, Bool, Prop, Set[T], Mat2[T].
Ops: +,-,*,/,**, Rat(p,q), ==,!=,<,<=,>,>=, and,or,not, implies(P,Q), iff(P,Q), forall(x,T,P), exists(y,T,P), fin_sum(n, lambda i: e).
Proof API:
- `h = assume(P)` (ONLY hypotheses stated in the theorem)
- `h1 = have(P)` or `h1 = have(P, using=[h])` or `h1 = have(exists(y,Int,Q), witness=w)`
- `h1 = certify(P)` (concrete ground arithmetic, no vars)
- `with case_split(C, proves=G):` / `with case_pos() as hp:` / `with case_neg() as hn:`
- `with induction(n):` / `with base_case():` / `with inductive_step() as (k, ih):`
- `return h_final` (or `return <conclusion_prop>`)
Rules: No imports, no floats, no loops, no extra assumptions/params, no sorry.
```
