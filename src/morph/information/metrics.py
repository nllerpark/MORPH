"""Information-Theoretic & Proof Representation Complexity Metrics for MORPH.

Computes:
1. Vector-valued Proof Representation Complexity `(mathCost, adminCost)` separating
   intrinsic mathematical proof content from target-language administrative overhead.
2. Proof Dependency DAG metrics: `dep_depth`, `dep_width`, `peak_live_context`
   (matching `MorphRepComplexity.lean`'s `peakLiveContext` definition).
3. Empirical Shannon entropy bits (`H(X) * |X|`) and MDL amortized description length
   `L_total(N) = L_spec + sum_i L(p_i | spec)`.
4. PRISM realization chain accounting (`L_λ`, `T_τ`, `(P, C)`).
"""

from __future__ import annotations

import math
from collections import Counter
from dataclasses import dataclass, field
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


def shannon_empirical_bits(text: str) -> float:
    """Empirical first-order Shannon self-information `|s| * H_1(s)` in bits."""
    if not text:
        return 0.0
    counts = Counter(text)
    n = len(text)
    entropy = -sum((c / n) * math.log2(c / n) for c in counts.values())
    return round(entropy * n, 3)


def _node_key(node: IRNode) -> str:
    if isinstance(node, HaveNode):
        return node.proof_name or node.node_id
    if isinstance(node, AssumeNode):
        return node.proof_name or node.node_id
    if isinstance(node, CertifyNode):
        return node.proof_name or node.node_id
    if isinstance(node, LetVarNode):
        return node.var_name or node.node_id
    if isinstance(node, (CaseSplitNode, InductionNode)):
        return node.proof_name or node.node_id
    return node.node_id


def _all_deps(node: IRNode) -> set[str]:
    return set(node.deps) | set(node.implicit_deps) | set(node.metavar_deps)


def compute_peak_live_context(nodes: list[IRNode]) -> tuple[int, float]:
    """Compute `(peak_live_context, avg_live_context)` for a scoped node sequence.

    Matches `Morph.Complexity.peakLiveContext` in `MorphRepComplexity.lean`:
    after emitting `nodes[0..i]`, a node `u` in `nodes[0..i]` is live iff some
    subsequent node `v` in `nodes[i+1..]` depends on `u` (explicitly, implicitly,
    or via metavariables). Recurses into child scopes and takes the maximum.
    """
    if not nodes:
        return 0, 0.0

    keys = [_node_key(n) for n in nodes]
    dep_sets = [_all_deps(n) for n in nodes]

    # Collect transitive deps inside compound child blocks so outer live vars stay live
    def block_deps(n: IRNode) -> set[str]:
        s = set(_all_deps(n))
        if isinstance(n, CaseSplitNode):
            for c in n.then_nodes + n.else_nodes:
                s |= block_deps(c)
        elif isinstance(n, InductionNode):
            for c in n.base_nodes + n.step_nodes:
                s |= block_deps(c)
        return s

    full_deps = [block_deps(n) for n in nodes]

    live_counts: list[int] = []
    for i in range(len(nodes)):
        future_needed: set[str] = set()
        for j in range(i + 1, len(nodes)):
            future_needed |= full_deps[j]
        cur_live = sum(1 for u_idx in range(i + 1) if keys[u_idx] in future_needed or nodes[u_idx].node_id in future_needed)
        live_counts.append(cur_live)

    peak = max(live_counts) if live_counts else 0
    avg = sum(live_counts) / len(live_counts) if live_counts else 0.0

    # Recurse into child lexical scopes
    for n in nodes:
        if isinstance(n, CaseSplitNode):
            p1, _ = compute_peak_live_context(n.then_nodes)
            p2, _ = compute_peak_live_context(n.else_nodes)
            peak = max(peak, p1, p2)
        elif isinstance(n, InductionNode):
            p1, _ = compute_peak_live_context(n.base_nodes)
            p2, _ = compute_peak_live_context(n.step_nodes)
            peak = max(peak, p1, p2)

    return peak, round(avg, 3)


def compute_dependency_depth_width(nodes: list[IRNode]) -> tuple[int, int]:
    """Compute `(dep_depth, dep_width)` of the proof dependency DAG within the scope."""
    if not nodes:
        return 0, 0

    key_to_idx: dict[str, int] = {}
    for idx, n in enumerate(nodes):
        key_to_idx[_node_key(n)] = idx
        key_to_idx[n.node_id] = idx

    depths: list[int] = [1] * len(nodes)
    for idx, n in enumerate(nodes):
        pred_depths = [depths[key_to_idx[d]] for d in _all_deps(n) if d in key_to_idx and key_to_idx[d] < idx]
        depths[idx] = (max(pred_depths) + 1) if pred_depths else 1

    max_depth = max(depths)
    # Width = maximum number of nodes at the same topological level (antichain lower bound)
    level_counts = Counter(depths)
    width = max(level_counts.values()) if level_counts else 0

    for n in nodes:
        if isinstance(n, CaseSplitNode):
            d1, w1 = compute_dependency_depth_width(n.then_nodes)
            d2, w2 = compute_dependency_depth_width(n.else_nodes)
            max_depth = max(max_depth, 1 + d1, 1 + d2)
            width = max(width, w1, w2)
        elif isinstance(n, InductionNode):
            d1, w1 = compute_dependency_depth_width(n.base_nodes)
            d2, w2 = compute_dependency_depth_width(n.step_nodes)
            max_depth = max(max_depth, 1 + d1, 1 + d2)
            width = max(width, w1, w2)

    return max_depth, width


def _count_nodes_and_unique(nodes: list[IRNode]) -> tuple[int, int, int]:
    """Return `(total_nodes, have_nodes, unique_have_props)`."""
    total = 0
    have_cnt = 0
    seen_props: set[str] = set()

    def walk(ns: list[IRNode]) -> None:
        nonlocal total, have_cnt
        for n in ns:
            total += 1
            if isinstance(n, HaveNode) and n.prop is not None:
                have_cnt += 1
                seen_props.add(format_prop(alpha_canonical_prop(normalize_prop(n.prop))))
            elif isinstance(n, CaseSplitNode):
                walk(n.then_nodes)
                walk(n.else_nodes)
            elif isinstance(n, InductionNode):
                walk(n.base_nodes)
                walk(n.step_nodes)

    walk(nodes)
    return total, have_cnt, len(seen_props)


def _estimate_lean_admin_cost(lean_code: str) -> int:
    """Count administrative Lean tokens/clauses (imports, open, tactic plumbing, type annotations, certificates)."""
    if not lean_code:
        return 0
    admin = 0
    for line in lean_code.splitlines():
        s = line.strip()
        if not s or s.startswith("--"):
            continue
        if s.startswith(("import ", "open ", "set_option ", "namespace ", "end ", "#check", "#print", "private def", "theorem morph_cert", "theorem morph_oracle")):
            admin += 1
        elif any(tok in s for tok in ("by ", "linarith", "nlinarith", "ring", "omega", "simp", "field_simp", "positivity", "grind", "norm_num", "exact", "apply", "intro", "cases", "induction", "rcases", "obtain")):
            admin += 1
    return admin


@dataclass
class ProofComplexityProfile:
    """Vector-valued proof representation complexity & PRISM realization metrics."""

    theorem_name: str
    math_cost: int
    source_admin_cost: int
    target_lean_admin_cost: int
    dep_depth: int
    dep_width: int
    peak_live_context: int
    avg_live_context: float
    total_ir_nodes: int
    have_nodes: int
    unique_subproofs: int
    source_bytes: int
    ir_bytes: int
    lean_bytes: int
    source_shannon_bits: float
    lean_shannon_bits: float
    prism_chain: dict[str, Any] = field(default_factory=dict)

    @property
    def admin_transfer_ratio(self) -> float:
        denom = max(1, self.source_admin_cost)
        return round(self.target_lean_admin_cost / denom, 3)

    @property
    def compression_ratio_bytes(self) -> float:
        if self.lean_bytes <= 0:
            return 1.0
        return round(self.source_bytes / self.lean_bytes, 3)

    def to_dict(self) -> dict[str, Any]:
        return {
            "theorem_name": self.theorem_name,
            "math_cost": self.math_cost,
            "source_admin_cost": self.source_admin_cost,
            "target_lean_admin_cost": self.target_lean_admin_cost,
            "admin_transfer_ratio": self.admin_transfer_ratio,
            "dep_depth": self.dep_depth,
            "dep_width": self.dep_width,
            "peak_live_context": self.peak_live_context,
            "avg_live_context": self.avg_live_context,
            "total_ir_nodes": self.total_ir_nodes,
            "have_nodes": self.have_nodes,
            "unique_subproofs": self.unique_subproofs,
            "source_bytes": self.source_bytes,
            "ir_bytes": self.ir_bytes,
            "lean_bytes": self.lean_bytes,
            "compression_ratio_bytes": self.compression_ratio_bytes,
            "source_shannon_bits": self.source_shannon_bits,
            "lean_shannon_bits": self.lean_shannon_bits,
            "prism_chain": dict(self.prism_chain),
        }


def compute_proof_complexity(
    ir: ProofIR,
    source_text: str = "",
    lean_text: str = "",
) -> ProofComplexityProfile:
    """Compute complete Round 4 vector proof complexity & PRISM realization metrics."""
    ir_text = print_ir(ir)
    total_nodes, have_cnt, unique_have = _count_nodes_and_unique(ir.nodes)
    peak_live, avg_live = compute_peak_live_context(ir.nodes)
    dep_depth, dep_width = compute_dependency_depth_width(ir.nodes)

    # Mathematical cost = binders + assumptions + unique derived subproofs + conclusion (1)
    math_cost = len(ir.binders) + len(ir.assumptions) + unique_have + 1
    # Source admin cost = decorator/header/QED wrapper overhead (constant small overhead)
    src_admin = max(1, 2 + (have_cnt - unique_have))
    tgt_admin = _estimate_lean_admin_cost(lean_text)

    src_bytes = len(source_text.encode("utf-8"))
    ir_bytes = len(ir_text.encode("utf-8"))
    lean_bytes = len(lean_text.encode("utf-8"))

    prism_chain = {
        "X_source_bytes": src_bytes,
        "Y_canonical_ir_bytes": ir_bytes,
        "L_lambda_lean_bytes": lean_bytes,
        "T_tau_est_source_tokens": max(1, len(source_text.split())),
        "T_tau_est_lean_tokens": max(1, len(lean_text.split())) if lean_text else 0,
        "P_ir_nodes": total_nodes,
        "C_peak_live_context": peak_live,
    }

    return ProofComplexityProfile(
        theorem_name=ir.theorem_name,
        math_cost=math_cost,
        source_admin_cost=src_admin,
        target_lean_admin_cost=tgt_admin,
        dep_depth=dep_depth,
        dep_width=dep_width,
        peak_live_context=peak_live,
        avg_live_context=avg_live,
        total_ir_nodes=total_nodes,
        have_nodes=have_cnt,
        unique_subproofs=unique_have,
        source_bytes=src_bytes,
        ir_bytes=ir_bytes,
        lean_bytes=lean_bytes,
        source_shannon_bits=shannon_empirical_bits(source_text),
        lean_shannon_bits=shannon_empirical_bits(lean_text),
        prism_chain=prism_chain,
    )
