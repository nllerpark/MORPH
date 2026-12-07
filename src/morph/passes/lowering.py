"""Lower unified Mathematical AST (`TheoremAST`) into SSA Typed Proof IR (`ProofIR`)."""

from __future__ import annotations

from ..ast_nodes import (
    AssumeStepAST,
    CaseSplitStepAST,
    CertifyStepAST,
    ContradictionStepAST,
    HaveStepAST,
    InductionStepAST,
    LetStepAST,
    ProofStepAST,
    TheoremAST,
)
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
    TypedAssumption,
    TypedBinder,
    normalize_ir,
)


class _Lowerer:
    def __init__(self) -> None:
        self._node_counter = 0
        self._scope_counter = 0

    def _next_node_id(self, prefix: str = "n") -> str:
        self._node_counter += 1
        return f"{prefix}{self._node_counter}"

    def _next_scope_id(self) -> int:
        self._scope_counter += 1
        return self._scope_counter

    def lower_steps(self, steps: tuple[ProofStepAST, ...], scope_id: int) -> list[IRNode]:
        out: list[IRNode] = []
        for s in steps:
            if isinstance(s, LetStepAST):
                out.append(
                    LetVarNode(
                        node_id=self._next_node_id("let"),
                        scope_id=scope_id,
                        var_name=s.name,
                        ty=s.ty,
                        expr=s.expr,
                        span=s.span,
                    )
                )
            elif isinstance(s, AssumeStepAST):
                out.append(
                    AssumeNode(
                        node_id=self._next_node_id("asm"),
                        scope_id=scope_id,
                        proof_name=s.name,
                        prop=s.prop,
                        span=s.span,
                    )
                )
            elif isinstance(s, HaveStepAST):
                out.append(
                    HaveNode(
                        node_id=self._next_node_id("have"),
                        scope_id=scope_id,
                        deps=list(s.deps),
                        proof_name=s.name,
                        prop=s.prop,
                        rule=s.justification,
                        theorem_ref=s.theorem_name,
                        theorem_args=list(s.theorem_args),
                        witness=s.witness,
                        span=s.span,
                    )
                )
            elif isinstance(s, CertifyStepAST):
                out.append(
                    CertifyNode(
                        node_id=self._next_node_id("cert"),
                        scope_id=scope_id,
                        proof_name=s.name,
                        prop=s.prop,
                        span=s.span,
                    )
                )
            elif isinstance(s, ContradictionStepAST):
                out.append(
                    ContradictionNode(
                        node_id=self._next_node_id("contra"),
                        scope_id=scope_id,
                        deps=list(s.deps),
                        goal=s.goal,
                        span=s.span,
                    )
                )
            elif isinstance(s, CaseSplitStepAST):
                then_scope = self._next_scope_id()
                else_scope = self._next_scope_id()
                out.append(
                    CaseSplitNode(
                        node_id=self._next_node_id("cases"),
                        scope_id=scope_id,
                        condition=s.condition,
                        pos_name=s.pos_name,
                        neg_name=s.neg_name,
                        then_scope_id=then_scope,
                        else_scope_id=else_scope,
                        then_nodes=self.lower_steps(s.then_steps, then_scope),
                        else_nodes=self.lower_steps(s.else_steps, else_scope),
                        goal=s.goal,
                        proof_name=s.result_name or self._next_node_id("h_cases"),
                        span=s.span,
                    )
                )
            elif isinstance(s, InductionStepAST):
                base_scope = self._next_scope_id()
                step_scope = self._next_scope_id()
                out.append(
                    InductionNode(
                        node_id=self._next_node_id("ind"),
                        scope_id=scope_id,
                        target_var=s.var,
                        ind_var=s.ind_var,
                        ih_name=s.ih_name,
                        base_scope_id=base_scope,
                        step_scope_id=step_scope,
                        base_nodes=self.lower_steps(s.base_steps, base_scope),
                        step_nodes=self.lower_steps(s.step_steps, step_scope),
                        goal=s.goal,
                        proof_name=s.result_name or self._next_node_id("h_ind"),
                        span=s.span,
                    )
                )
        return out


def lower_ast_to_ir(ast_thm: TheoremAST) -> ProofIR:
    """Lower a `TheoremAST` into a normalized `ProofIR`."""
    lowerer = _Lowerer()
    root_scope = 0
    nodes = lowerer.lower_steps(ast_thm.steps, root_scope)
    ir = ProofIR(
        theorem_name=ast_thm.name,
        binders=[TypedBinder(b.name, b.ty, b.span) for b in ast_thm.binders],
        assumptions=[TypedAssumption(a.name, a.prop, a.span) for a in ast_thm.assumptions],
        conclusion=ast_thm.conclusion,
        nodes=nodes,
        frontend=ast_thm.frontend,
        span=ast_thm.span,
    )
    return normalize_ir(ir)
