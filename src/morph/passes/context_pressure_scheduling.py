"""Context-Pressure-Aware Scoped Proof Scheduler for MORPH Proof IR.

Minimizes `peakLiveContext(G, sched)` within each lexical scope while preserving:
- All explicit dependencies (`deps`)
- All implicit dependencies (`implicit_deps`)
- All metavariable dependencies (`metavar_deps`)
- Strict lexical scope boundaries (`CaseSplitNode` and `InductionNode` branches are
  scheduled independently and never flattened).

Soundness is backed by `Morph.Scheduling.scoped_block_scheduling_invariance` in
`src/lean/MorphScheduling.lean` and `Morph.Complexity.context_pressure_scheduling_reduction`
in `src/lean/MorphRepComplexity.lean`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from ..information.metrics import compute_peak_live_context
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
)


@dataclass
class ContextSchedulingStats:
    """Measured context-pressure reduction from scoped scheduling."""

    peak_live_before: int
    peak_live_after: int
    avg_live_before: float
    avg_live_after: float
    nodes_reordered: int
    admissibility_preserved: bool

    @property
    def peak_reduction(self) -> int:
        return self.peak_live_before - self.peak_live_after

    def to_dict(self) -> dict[str, Any]:
        return {
            "peak_live_before": self.peak_live_before,
            "peak_live_after": self.peak_live_after,
            "peak_reduction": self.peak_reduction,
            "avg_live_before": self.avg_live_before,
            "avg_live_after": self.avg_live_after,
            "nodes_reordered": self.nodes_reordered,
            "admissibility_preserved": self.admissibility_preserved,
        }


def _node_def_keys(n: IRNode) -> set[str]:
    keys = {n.node_id}
    if isinstance(n, (HaveNode, AssumeNode, CertifyNode, CaseSplitNode, InductionNode)) and n.proof_name:
        keys.add(n.proof_name)
    elif isinstance(n, LetVarNode) and n.var_name:
        keys.add(n.var_name)
    return keys


def _node_uses(n: IRNode) -> set[str]:
    u = set(n.deps) | set(n.implicit_deps) | set(n.metavar_deps)
    if isinstance(n, CaseSplitNode):
        for ch in n.then_nodes + n.else_nodes:
            u |= _node_uses(ch)
    elif isinstance(n, InductionNode):
        for ch in n.base_nodes + n.step_nodes:
            u |= _node_uses(ch)
    return u


def _verify_admissible(nodes: list[IRNode], orig_nodes: list[IRNode]) -> bool:
    """Independently check that `nodes` is a permutation of `orig_nodes` respecting all intra-scope dependencies."""
    if len(nodes) != len(orig_nodes):
        return False
    if {n.node_id for n in nodes} != {n.node_id for n in orig_nodes}:
        return False
    # Map every intra-scope defined key to its index
    all_local_defs: set[str] = set()
    for n in orig_nodes:
        all_local_defs |= _node_def_keys(n)
    seen_defs: set[str] = set()
    for n in nodes:
        needed_local = _node_uses(n) & all_local_defs
        if not needed_local.issubset(seen_defs):
            return False
        seen_defs |= _node_def_keys(n)
    return True


def _schedule_scope_min_live(nodes: list[IRNode]) -> tuple[list[IRNode], int]:
    """Greedy minimum-live-context topological scheduler for a single lexical scope.

    Pin rules for soundness and clean Lean proof emission:
    - `AssumeNode`s remain anchored before derived nodes.
    - The final node (if it closes the goal / contradiction) stays at the end.
    - Independent intermediate chains are serialized branch-by-branch rather than
      interleaved, minimizing `peakLiveContext`.
    """
    n = len(nodes)
    if n <= 2:
        # Recurse into child blocks even if top scope is small
        reord = 0
        for nd in nodes:
            if isinstance(nd, CaseSplitNode):
                nd.then_nodes, r1 = _schedule_scope_min_live(nd.then_nodes)
                nd.else_nodes, r2 = _schedule_scope_min_live(nd.else_nodes)
                reord += r1 + r2
            elif isinstance(nd, InductionNode):
                nd.base_nodes, r1 = _schedule_scope_min_live(nd.base_nodes)
                nd.step_nodes, r2 = _schedule_scope_min_live(nd.step_nodes)
                reord += r1 + r2
        return list(nodes), reord

    # First schedule child lexical scopes independently
    child_reord = 0
    for nd in nodes:
        if isinstance(nd, CaseSplitNode):
            nd.then_nodes, r1 = _schedule_scope_min_live(nd.then_nodes)
            nd.else_nodes, r2 = _schedule_scope_min_live(nd.else_nodes)
            child_reord += r1 + r2
        elif isinstance(nd, InductionNode):
            nd.base_nodes, r1 = _schedule_scope_min_live(nd.base_nodes)
            nd.step_nodes, r2 = _schedule_scope_min_live(nd.step_nodes)
            child_reord += r1 + r2

    # Build intra-scope DAG edges: pred_idx -> succ_idx
    key_to_idx: dict[str, int] = {}
    for idx, nd in enumerate(nodes):
        for k in _node_def_keys(nd):
            key_to_idx[k] = idx

    preds: list[set[int]] = [set() for _ in range(n)]
    succs: list[set[int]] = [set() for _ in range(n)]

    for idx, nd in enumerate(nodes):
        for dep in _node_uses(nd):
            p = key_to_idx.get(dep)
            if p is not None and p < idx:
                preds[idx].add(p)
                succs[p].add(idx)

    # Track TRUE semantic consumers separately from synthetic ordering pins
    true_succs: list[set[int]] = [set(s) for s in succs]

    # Keep the last node pinned as the terminal goal/contradiction step so Lean goal closing never shifts
    last_idx = n - 1
    for i in range(last_idx):
        preds[last_idx].add(i)
        succs[i].add(last_idx)

    # Pin initial AssumeNodes to preserve hypothesis order
    for i in range(n):
        if isinstance(nodes[i], AssumeNode):
            for j in range(i + 1, n):
                if not isinstance(nodes[j], AssumeNode):
                    preds[j].add(i)
                    succs[i].add(j)

    # Greedy min-live-cut topological sort using TRUE dependency liveness
    remaining_preds = [set(p) for p in preds]
    remaining_true_succs = [set(s) for s in true_succs]
    scheduled: list[int] = []
    scheduled_set: set[int] = set()
    currently_live: set[int] = set()

    while len(scheduled) < n:
        ready = [i for i in range(n) if i not in scheduled_set and not remaining_preds[i]]
        if not ready:
            return list(nodes), child_reord

        best_u = ready[0]
        best_score: tuple[int, int, int] = (10**9, 10**9, 10**9)

        for u in ready:
            # Count currently live nodes whose LAST true consumer is u
            retired = 0
            for lv in currently_live:
                if u in remaining_true_succs[lv] and len(remaining_true_succs[lv]) == 1:
                    retired += 1
            # Does u itself become live (has at least one true future consumer)?
            born = 1 if remaining_true_succs[u] else 0
            # Prefer continuing an already-active chain before starting a new independent chain
            continues_chain = 0 if (preds[u] & currently_live) else 1
            score = (born - retired, continues_chain, u)
            if score < best_score:
                best_score = score
                best_u = u

        scheduled.append(best_u)
        scheduled_set.add(best_u)
        for p in range(n):
            if best_u in remaining_true_succs[p]:
                remaining_true_succs[p].discard(best_u)
                if p in currently_live and not remaining_true_succs[p]:
                    currently_live.discard(p)
        if remaining_true_succs[best_u]:
            currently_live.add(best_u)
        for s in succs[best_u]:
            remaining_preds[s].discard(best_u)

    candidate = [nodes[i] for i in scheduled]
    if not _verify_admissible(candidate, nodes):
        return list(nodes), child_reord

    peak_orig, avg_orig = compute_peak_live_context(nodes)
    peak_cand, avg_cand = compute_peak_live_context(candidate)

    # Monotone guarantee: accept candidate only if it does not increase peak live context
    if (peak_cand, avg_cand) <= (peak_orig, avg_orig):
        reord_here = sum(1 for a, b in zip(nodes, candidate) if a.node_id != b.node_id)
        return candidate, child_reord + reord_here
    return list(nodes), child_reord


def schedule_for_context_pressure(ir: ProofIR) -> ContextSchedulingStats:
    """Apply scoped context-pressure-aware scheduling to `ProofIR` in-place."""
    peak_before, avg_before = compute_peak_live_context(ir.nodes)
    orig_snapshot = list(ir.nodes)
    scheduled, reord = _schedule_scope_min_live(ir.nodes)
    admissible = _verify_admissible(scheduled, orig_snapshot)
    if admissible:
        ir.nodes = scheduled
    peak_after, avg_after = compute_peak_live_context(ir.nodes)

    return ContextSchedulingStats(
        peak_live_before=peak_before,
        peak_live_after=peak_after,
        avg_live_before=avg_before,
        avg_live_after=avg_after,
        nodes_reordered=reord if admissible else 0,
        admissibility_preserved=admissible,
    )
