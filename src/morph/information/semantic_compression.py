"""Semantic Compression: Common Subproof Sharing (DAG Compression) & Compact Grammar Spec.

Implements two complementary, soundness-preserving compression mechanisms:
1. **Common Subproof Sharing (`compress_proof_dag`)**:
   Within each lexical scope, detects repeated structurally/alpha-equivalent `HaveNode`s,
   eliminates redundant derivations, and rewires downstream `deps` to the canonical earlier
   proof value — backed by `Morph.Complexity.dag_sharing_sound` in `MorphRepComplexity.lean`.
   Never hoists or merges across lexical branch boundaries (`CaseSplitNode`, `InductionNode`).
2. **Compact Canonical MORPH Prompt Specification (`COMPACT_MORPH_SPEC`)**:
   Directly addresses Round 3's measured input-token overhead (~700 tokens/prompt in Arm B)
   by compressing the grammar prompt to ~210 tokens while retaining 100% of the formal
   syntax required for zero-distortion Python/Discourse proof emission.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from ..ast_nodes import alpha_canonical_prop, format_prop, normalize_prop
from ..ir import (
    AssumeNode,
    CaseSplitNode,
    CertifyNode,
    ContradictionNode,
    HaveNode,
    IRNode,
    InductionNode,
    LetVarNode,
    ProofIR,
    print_ir,
)


def estimate_tokens(text: str) -> int:
    """Deterministic lightweight token count estimate (~4 chars / token for code/math)."""
    if not text:
        return 0
    return max(1, (len(text) + 3) // 4)


@dataclass
class DAGCompressionStats:
    """Measured statistics of common subproof sharing on a `ProofIR`."""

    nodes_before: int
    nodes_after: int
    duplicates_removed: int
    rewritten_refs: int
    ir_bytes_before: int
    ir_bytes_after: int

    @property
    def reduction_ratio(self) -> float:
        if self.nodes_before == 0:
            return 0.0
        return round(self.duplicates_removed / self.nodes_before, 4)

    def to_dict(self) -> dict[str, Any]:
        return {
            "nodes_before": self.nodes_before,
            "nodes_after": self.nodes_after,
            "duplicates_removed": self.duplicates_removed,
            "rewritten_refs": self.rewritten_refs,
            "reduction_ratio": self.reduction_ratio,
            "ir_bytes_before": self.ir_bytes_before,
            "ir_bytes_after": self.ir_bytes_after,
        }


def _count_all_nodes(nodes: list[IRNode]) -> int:
    c = 0
    for n in nodes:
        c += 1
        if isinstance(n, CaseSplitNode):
            c += _count_all_nodes(n.then_nodes) + _count_all_nodes(n.else_nodes)
        elif isinstance(n, InductionNode):
            c += _count_all_nodes(n.base_nodes) + _count_all_nodes(n.step_nodes)
    return c


def _rewrite_deps(node: IRNode, alias_map: dict[str, str]) -> int:
    rewrites = 0
    new_deps: list[str] = []
    for d in node.deps:
        mapped = alias_map.get(d, d)
        if mapped != d:
            rewrites += 1
        if mapped not in new_deps:
            new_deps.append(mapped)
    node.deps = new_deps

    new_imp: list[str] = []
    for d in node.implicit_deps:
        mapped = alias_map.get(d, d)
        if mapped != d:
            rewrites += 1
        if mapped not in new_imp:
            new_imp.append(mapped)
    node.implicit_deps = new_imp

    if isinstance(node, CaseSplitNode):
        for ch in node.then_nodes:
            rewrites += _rewrite_deps(ch, alias_map)
        for ch in node.else_nodes:
            rewrites += _rewrite_deps(ch, alias_map)
    elif isinstance(node, InductionNode):
        for ch in node.base_nodes:
            rewrites += _rewrite_deps(ch, alias_map)
        for ch in node.step_nodes:
            rewrites += _rewrite_deps(ch, alias_map)
    return rewrites


def _dedup_scope(
    nodes: list[IRNode],
    inherited_facts: dict[str, str],
    inherited_aliases: dict[str, str],
    counters: list[int],  # [duplicates_removed, rewritten_refs]
) -> list[IRNode]:
    """Deduplicate alpha-equivalent `HaveNode`s within a single lexical scope.

    Preserves the final node if it directly matches the scope goal (only deduplicating
    strictly earlier redundant derivations whose alias can be cleanly substituted).
    """
    facts = dict(inherited_facts)
    aliases = dict(inherited_aliases)
    out: list[IRNode] = []

    for idx, n in enumerate(nodes):
        counters[1] += _rewrite_deps(n, aliases)

        if isinstance(n, AssumeNode) and n.prop is not None:
            sig = format_prop(alpha_canonical_prop(normalize_prop(n.prop)))
            facts.setdefault(sig, n.proof_name)
            out.append(n)
            continue

        if isinstance(n, HaveNode) and n.prop is not None:
            sig = format_prop(alpha_canonical_prop(normalize_prop(n.prop)))
            is_last = idx == len(nodes) - 1
            # Deduplicate if an identical fact is ALREADY proved in this or an enclosing scope
            # and this isn't the final goal-producing step needed verbatim by the emitter.
            if sig in facts and not is_last:
                canonical_name = facts[sig]
                aliases[n.proof_name] = canonical_name
                aliases[n.node_id] = canonical_name
                counters[0] += 1
                continue
            facts.setdefault(sig, n.proof_name)
            out.append(n)
            continue

        if isinstance(n, CaseSplitNode):
            # Child branches inherit outer facts/aliases, but branch-local facts NEVER escape!
            n.then_nodes = _dedup_scope(n.then_nodes, facts, aliases, counters)
            n.else_nodes = _dedup_scope(n.else_nodes, facts, aliases, counters)
            out.append(n)
            continue

        if isinstance(n, InductionNode):
            n.base_nodes = _dedup_scope(n.base_nodes, facts, aliases, counters)
            n.step_nodes = _dedup_scope(n.step_nodes, facts, aliases, counters)
            out.append(n)
            continue

        out.append(n)

    return out


def compress_proof_dag(ir: ProofIR) -> DAGCompressionStats:
    """Apply scope-respecting common subproof sharing to `ProofIR` in-place.

    Backed by `Morph.Complexity.dag_sharing_sound`: every proposition provable
    before compression remains provable in the deduplicated scope, with zero
    cross-branch hypothesis leakage.
    """
    nodes_before = _count_all_nodes(ir.nodes)
    bytes_before = len(print_ir(ir).encode("utf-8"))

    init_facts: dict[str, str] = {}
    for a in ir.assumptions:
        sig = format_prop(alpha_canonical_prop(normalize_prop(a.prop)))
        init_facts.setdefault(sig, a.name)

    counters = [0, 0]  # [duplicates_removed, rewritten_refs]
    ir.nodes = _dedup_scope(ir.nodes, init_facts, {}, counters)

    nodes_after = _count_all_nodes(ir.nodes)
    bytes_after = len(print_ir(ir).encode("utf-8"))

    return DAGCompressionStats(
        nodes_before=nodes_before,
        nodes_after=nodes_after,
        duplicates_removed=counters[0],
        rewritten_refs=counters[1],
        ir_bytes_before=bytes_before,
        ir_bytes_after=bytes_after,
    )


# ---------------------------------------------------------------------------
# Compact Canonical MORPH Grammar Specification (Round 4 MDL Compression)
# ---------------------------------------------------------------------------

COMPACT_MORPH_SPEC = """MORPH Python Proof Spec (compact):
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
Rules: No imports, no floats, no loops, no extra assumptions/params, no sorry."""
