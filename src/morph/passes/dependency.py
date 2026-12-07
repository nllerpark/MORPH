"""Scoped proof dependency analysis, cycle detection, and topological scheduling.

Crucially preserves lexical scope boundaries (`CaseSplitNode`, `InductionNode`):
hypotheses introduced inside one branch are NEVER visible to sibling branches or
the enclosing scope. Independent proof nodes within the same scope are scheduled
by dependency-preserving Kahn topological sort.
"""

from __future__ import annotations

from dataclasses import dataclass

from ..diagnostics import Diagnostic, DiagnosticSeverity
from ..ir import (
    AssumeNode,
    CaseSplitNode,
    CertifyNode,
    ContradictionNode,
    HaveNode,
    InductionNode,
    IRNode,
    LetVarNode,
    ProofIR,
)


@dataclass
class DependencyResult:
    ok: bool
    diagnostics: list[Diagnostic]
    schedule_order: list[str]


def _defined_proof_name(node: IRNode) -> str | None:
    if isinstance(node, (AssumeNode, HaveNode, CertifyNode, CaseSplitNode, InductionNode)):
        return node.proof_name or None
    return None


def _collect_nested_names(nodes: list[IRNode]) -> set[str]:
    names: set[str] = set()
    for n in nodes:
        pn = _defined_proof_name(n)
        if pn:
            names.add(pn)
        if isinstance(n, CaseSplitNode):
            names.add(n.pos_name)
            names.add(n.neg_name)
            names |= _collect_nested_names(n.then_nodes)
            names |= _collect_nested_names(n.else_nodes)
        elif isinstance(n, InductionNode):
            names.add(n.ih_name)
            names |= _collect_nested_names(n.base_nodes)
            names |= _collect_nested_names(n.step_nodes)
    return names


def _schedule_block(
    nodes: list[IRNode],
    visible_proofs: set[str],
    all_scoped_names: set[str],
    diagnostics: list[Diagnostic],
    schedule_out: list[str],
) -> list[IRNode]:
    """Validate dependencies and topologically schedule nodes within a single lexical scope."""
    # Map proof_name -> index within this block
    local_defs: dict[str, int] = {}
    for idx, n in enumerate(nodes):
        pname = _defined_proof_name(n)
        if pname:
            if pname in local_defs or pname in visible_proofs:
                diagnostics.append(
                    Diagnostic(
                        code="DUPLICATE_PROOF_NAME",
                        severity=DiagnosticSeverity.ERROR,
                        message=f"Proof value `%{pname}` is already defined in this scope (SSA proof values are immutable).",
                        span=n.span,
                        ir_node_id=n.node_id,
                    )
                )
            else:
                local_defs[pname] = idx

    # Track local value definitions and metavariable producers so implicit dependencies
    # are never ignored during scheduling.
    local_let_defs: dict[str, int] = {}
    for idx, n in enumerate(nodes):
        if isinstance(n, LetVarNode) and n.var_name:
            local_let_defs[n.var_name] = idx

    # Validate explicit and implicit dependencies and build intra-block DAG edges
    n_count = len(nodes)
    adj: list[list[int]] = [[] for _ in range(n_count)]
    indeg: list[int] = [0] * n_count
    edge_set: set[tuple[int, int]] = set()

    def add_edge(src: int, dst: int) -> None:
        if src != dst and (src, dst) not in edge_set:
            edge_set.add((src, dst))
            adj[src].append(dst)
            indeg[dst] += 1

    # Shared metavariable producer tracking: if two nodes touch the same metavariable,
    # preserve their relative order (they are NOT independent!).
    mv_last_touch: dict[str, int] = {}

    for idx, node in enumerate(nodes):
        # 1. Local `LetVarNode` bindings are implicitly required by any subsequent node
        #    that references the bound variable or inherits the scope.
        if isinstance(node, LetVarNode):
            for later in range(idx + 1, n_count):
                add_edge(idx, later)

        # 2. Implicit dependencies (e.g., metavariables, typeclass constraints, local defs)
        for idep in node.implicit_deps:
            if idep in local_defs:
                add_edge(local_defs[idep], idx)
            elif idep in local_let_defs:
                add_edge(local_let_defs[idep], idx)

        for mv in node.metavar_deps:
            if mv in mv_last_touch:
                add_edge(mv_last_touch[mv], idx)
            mv_last_touch[mv] = idx

        # 3. Explicit proof dependencies (`using=[...]`)
        for dep in node.deps:
            if dep in visible_proofs:
                continue
            if dep in local_defs:
                src_idx = local_defs[dep]
                if src_idx == idx:
                    diagnostics.append(
                        Diagnostic(
                            code="CIRCULAR_DEPENDENCY",
                            severity=DiagnosticSeverity.ERROR,
                            message=f"Circular proof dependency: `%{dep}` depends on itself.",
                            span=node.span,
                            ir_node_id=node.node_id,
                        )
                    )
                    continue
                add_edge(src_idx, idx)
            elif dep in all_scoped_names:
                diagnostics.append(
                    Diagnostic(
                        code="INVALID_SCOPE",
                        severity=DiagnosticSeverity.ERROR,
                        message=f"Invalid scope: hypothesis `%{dep}` is defined inside a closed branch/inner scope and is not accessible here.",
                        span=node.span,
                        ir_node_id=node.node_id,
                        repair_hint=f"Only reference hypotheses from the current or enclosing scope; derive a branch-independent fact instead of referencing `%{dep}`.",
                    )
                )
            else:
                diagnostics.append(
                    Diagnostic(
                        code="MISSING_HYPOTHESIS",
                        severity=DiagnosticSeverity.ERROR,
                        message=f"Unresolved proof dependency: hypothesis `%{dep}` is not defined in scope.",
                        span=node.span,
                        ir_node_id=node.node_id,
                        repair_hint=f"Introduce `%{dep}` via `assume(...)` or `have(...)` before referencing it.",
                    )
                )

    # Kahn topological sort preserving source order among independent ready nodes
    ready = [i for i in range(n_count) if indeg[i] == 0]
    order: list[int] = []
    while ready:
        ready.sort()
        cur = ready.pop(0)
        order.append(cur)
        for nxt in adj[cur]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                ready.append(nxt)

    if len(order) != n_count:
        stuck = [nodes[i] for i in range(n_count) if i not in order]
        stuck_names = ", ".join(_defined_proof_name(s) or s.node_id for s in stuck)
        diagnostics.append(
            Diagnostic(
                code="CIRCULAR_DEPENDENCY",
                severity=DiagnosticSeverity.ERROR,
                message=f"Circular proof dependency cycle detected involving: {stuck_names}.",
                span=stuck[0].span if stuck else None,
                ir_node_id=stuck[0].node_id if stuck else None,
            )
        )
        return nodes

    scheduled = [nodes[i] for i in order]

    # Recursively validate & schedule child scopes (preserving lexical isolation!)
    running_visible = set(visible_proofs)
    for node in scheduled:
        schedule_out.append(node.node_id)
        if isinstance(node, CaseSplitNode):
            then_vis = set(running_visible) | {node.pos_name}
            else_vis = set(running_visible) | {node.neg_name}
            node.then_nodes = _schedule_block(
                node.then_nodes, then_vis, all_scoped_names, diagnostics, schedule_out
            )
            node.else_nodes = _schedule_block(
                node.else_nodes, else_vis, all_scoped_names, diagnostics, schedule_out
            )
        elif isinstance(node, InductionNode):
            base_vis = set(running_visible)
            step_vis = set(running_visible) | {node.ih_name}
            node.base_nodes = _schedule_block(
                node.base_nodes, base_vis, all_scoped_names, diagnostics, schedule_out
            )
            node.step_nodes = _schedule_block(
                node.step_nodes, step_vis, all_scoped_names, diagnostics, schedule_out
            )
        pname = _defined_proof_name(node)
        if pname:
            running_visible.add(pname)

    return scheduled


def analyze_and_schedule(ir: ProofIR) -> DependencyResult:
    """Validate scoped proof dependencies and compute a dependency-preserving schedule."""
    diagnostics: list[Diagnostic] = []
    visible: set[str] = {a.name for a in ir.assumptions}
    all_names = set(visible) | _collect_nested_names(ir.nodes)
    schedule_order: list[str] = []

    ir.nodes = _schedule_block(ir.nodes, visible, all_names, diagnostics, schedule_order)
    ir.schedule_order = schedule_order

    ok = not any(d.severity == DiagnosticSeverity.ERROR for d in diagnostics)
    return DependencyResult(ok=ok, diagnostics=diagnostics, schedule_order=schedule_order)
