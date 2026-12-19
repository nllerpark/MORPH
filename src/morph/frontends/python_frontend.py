"""Safe Python AST frontend for MORPH's restricted mathematical Python subset.

Never executes source code (no `eval`, no `exec`). Parses Python via `ast.parse`
and lowers into MORPH's unified Mathematical AST (`TheoremAST`).
"""

from __future__ import annotations

import ast
from dataclasses import dataclass

from ..ast_nodes import (
    Assumption,
    BinOp,
    Binder,
    BoolLit,
    CallExpr,
    CaseSplitStepAST,
    CertifyStepAST,
    Compare,
    ContradictionStepAST,
    Expr,
    FinSumExpr,
    HaveStepAST,
    InductionStepAST,
    InSet,
    IntLit,
    LambdaExpr,
    LetStepAST,
    LogicOp,
    NotProp,
    PredicateProp,
    ProofStepAST,
    PropExpr,
    PropLit,
    PropVar,
    Quantifier,
    RatLit,
    TheoremAST,
    UnaryOp,
    Var,
)
from ..diagnostics import Diagnostic, DiagnosticSeverity, SourceSpan
from ..types import (
    BOOL,
    COMPLEX,
    ENNREAL,
    INT,
    NAT,
    PROP,
    RAT,
    REAL,
    BoundedLinearMapType,
    FnType,
    GroupHomType,
    LinearMapType,
    Mat2Type,
    MathType,
    MatrixType,
    MeasureType,
    SetType,
    SpaceType,
    SubspaceType,
    ZModType,
    parse_type_name,
)


ALLOWED_MATH_FUNCS = frozenset(
    {
        "det",
        "trace",
        "transpose",
        "conj_transpose",
        "mat2",
        "sin",
        "cos",
        "exp",
        "ln",
        "sqrt",
        "Rat",
        "frac",
        "inner",
        "norm",
        "op_norm",
        "abs",
        "smul",
        "conj",
        "re",
        "im",
        "norm_sq",
        "proj",
        "comp",
        "union",
        "inv",
        "one",
        "zero",
        "real_cast",
    }
)

ALLOWED_PREDICATES = frozenset(
    {
        "subset",
        "congr_mod",
        "continuous",
        "tendsto_at_top",
        "is_symmetric",
        "mem",
        "pos_semidef",
    }
)

ALLOWED_RULES = frozenset(
    {
        "auto",
        "ring",
        "ring_nf",
        "omega",
        "linarith",
        "nlinarith",
        "positivity",
        "field_simp",
        "decide",
        "norm_num",
        "simp",
        "exact",
        "apply",
        "aesop",
        "theorem",
        "witness",
        "grind",
    }
)


@dataclass
class ParseResult:
    theorem: TheoremAST | None
    diagnostics: list[Diagnostic]


class PythonMathParser:
    """Translates a single mathematical theorem function from Python AST."""

    def __init__(self, source: str, filename: str = "<python>") -> None:
        self.source = source
        self.lines = source.splitlines()
        self.filename = filename
        self.diagnostics: list[Diagnostic] = []
        self._auto_counter = 0
        self._callable_vars: set[str] = set()
        self._source_names: set[str] = set()

    def _span(self, node: ast.AST) -> SourceSpan:
        line = getattr(node, "lineno", 1)
        col = getattr(node, "col_offset", 0) + 1
        end_line = getattr(node, "end_lineno", line)
        end_col = getattr(node, "end_col_offset", col) + 1
        snippet = self.lines[line - 1].strip() if 1 <= line <= len(self.lines) else ""
        return SourceSpan(
            file=self.filename,
            line=line,
            col=col,
            end_line=end_line,
            end_col=end_col,
            frontend="python",
            snippet=snippet,
        )

    def _err(
        self,
        code: str,
        message: str,
        node: ast.AST,
        repair_hint: str | None = None,
    ) -> None:
        self.diagnostics.append(
            Diagnostic(
                code=code,
                severity=DiagnosticSeverity.ERROR,
                message=message,
                span=self._span(node),
                repair_hint=repair_hint,
            )
        )

    def _fresh_name(self, prefix: str = "h") -> str:
        while True:
            self._auto_counter += 1
            name = f"{prefix}_{self._auto_counter}"
            if name not in self._source_names:
                return name

    def parse(self) -> ParseResult:
        try:
            tree = ast.parse(self.source, filename=self.filename)
        except SyntaxError as exc:
            span = SourceSpan(
                file=self.filename,
                line=exc.lineno or 1,
                col=exc.offset or 1,
                end_line=exc.lineno or 1,
                end_col=(exc.offset or 1) + 1,
                frontend="python",
            )
            self.diagnostics.append(
                Diagnostic(
                    code="PYTHON_SYNTAX_ERROR",
                    severity=DiagnosticSeverity.ERROR,
                    message=f"Python syntax error: {exc.msg}",
                    span=span,
                )
            )
            return ParseResult(None, self.diagnostics)

        func_defs: list[ast.FunctionDef] = []
        for stmt in tree.body:
            if isinstance(stmt, ast.FunctionDef):
                func_defs.append(stmt)
            elif isinstance(stmt, (ast.Import, ast.ImportFrom)):
                # Permit pure typing/morph DSL imports only; reject side-effectful stdlib imports.
                if isinstance(stmt, ast.ImportFrom) and stmt.module in {
                    "morph",
                    "morph.dsl",
                    "typing",
                    "__future__",
                }:
                    continue
                self._err(
                    "UNSUPPORTED_IMPORT",
                    "Arbitrary Python imports are forbidden in mathematical proof source.",
                    stmt,
                    repair_hint="Remove non-mathematical imports; MORPH provides Nat, Int, Rat, Real, Prop, Mat2, Set built-in.",
                )
            elif isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant) and isinstance(stmt.value.value, str):
                # Module docstring is fine.
                continue
            else:
                self._err(
                    "UNSUPPORTED_TOP_LEVEL",
                    f"Unsupported top-level Python construct `{type(stmt).__name__}`; define a theorem function `def name(...) -> Prop:`.",
                    stmt,
                )

        if not func_defs:
            if not self.diagnostics:
                self.diagnostics.append(
                    Diagnostic(
                        code="NO_THEOREM_FOUND",
                        severity=DiagnosticSeverity.ERROR,
                        message="No theorem function definition found in Python source.",
                        span=SourceSpan(file=self.filename, frontend="python"),
                    )
                )
            return ParseResult(None, self.diagnostics)

        if len(func_defs) > 1:
            self._err(
                "MULTIPLE_THEOREMS",
                "Expected a single theorem definition per proof unit.",
                func_defs[1],
            )
            return ParseResult(None, self.diagnostics)

        theorem = self._parse_theorem_func(func_defs[0])
        if any(d.severity == DiagnosticSeverity.ERROR for d in self.diagnostics):
            return ParseResult(None, self.diagnostics)
        return ParseResult(theorem, self.diagnostics)

    def _parse_type(self, node: ast.AST | None, fallback_node: ast.AST) -> MathType | None:
        if node is None:
            self._err(
                "MISSING_TYPE_ANNOTATION",
                "All mathematical variables must have explicit type annotations (e.g., `a: Real`, `n: Nat`).",
                fallback_node,
                repair_hint="Add an explicit type annotation such as `: Nat`, `: Int`, `: Rat`, `: Real`, `: Prop`, or `: Mat2[Int]`.",
            )
            return None
        if isinstance(node, ast.Name):
            if node.id == "float":
                self._err(
                    "FLOAT_TYPE_FORBIDDEN",
                    "Floating-point type `float` is forbidden in formal proofs; use `Real` or `Rat`.",
                    node,
                    repair_hint="Replace `float` with `Real` or `Rat`.",
                )
                return None
            ty = parse_type_name(node.id)
            if ty is not None:
                return ty
            self._err(
                "UNKNOWN_TYPE",
                f"Unknown mathematical type `{node.id}`.",
                node,
                repair_hint="Use one of Nat, Int, Rat, Real, Bool, Prop, Set[T], Mat2[T], Fn[A, B].",
            )
            return None
        if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
            base = node.value.id
            if base in {"Set", "set"}:
                elem = self._parse_type(node.slice, node)
                return SetType(elem) if elem else None
            if base == "Mat2":
                elem = self._parse_type(node.slice, node)
                return Mat2Type(elem) if elem else None
            if base == "Matrix" and isinstance(node.slice, ast.Tuple) and len(node.slice.elts) == 2:
                dim_node, elem_node = node.slice.elts
                if isinstance(dim_node, ast.Name):
                    dim_s = dim_node.id
                elif isinstance(dim_node, ast.Constant) and isinstance(dim_node.value, int):
                    dim_s = str(dim_node.value)
                else:
                    self._err("INVALID_MATRIX_DIM", "Matrix dimension must be a variable or positive integer.", dim_node)
                    return None
                elem = self._parse_type(elem_node, node)
                return MatrixType(dim_s, elem) if elem else None
            if base == "ZMod":
                if isinstance(node.slice, ast.Name):
                    return ZModType(node.slice.id)
                if isinstance(node.slice, ast.Constant) and isinstance(node.slice.value, int):
                    return ZModType(str(node.slice.value))
                self._err("INVALID_ZMOD", "`ZMod[n]` expects a natural number modulus.", node.slice)
                return None
            if base == "Fn" and isinstance(node.slice, ast.Tuple) and len(node.slice.elts) == 2:
                dom = self._parse_type(node.slice.elts[0], node)
                cod = self._parse_type(node.slice.elts[1], node)
                return FnType(dom, cod) if (dom and cod) else None
            if base == "LinearMap" and isinstance(node.slice, ast.Tuple) and len(node.slice.elts) == 3:
                ring = self._parse_type(node.slice.elts[0], node)
                dom = self._parse_type(node.slice.elts[1], node)
                cod = self._parse_type(node.slice.elts[2], node)
                return LinearMapType(ring, dom, cod) if (ring and dom and cod) else None
            if base in {"BoundedLinearMap", "Op"} and isinstance(node.slice, ast.Tuple) and len(node.slice.elts) == 2:
                dom = self._parse_type(node.slice.elts[0], node)
                cod = self._parse_type(node.slice.elts[1], node)
                return BoundedLinearMapType(dom, cod) if (dom and cod) else None
            if base == "GroupHom" and isinstance(node.slice, ast.Tuple) and len(node.slice.elts) == 2:
                dom = self._parse_type(node.slice.elts[0], node)
                cod = self._parse_type(node.slice.elts[1], node)
                return GroupHomType(dom, cod) if (dom and cod) else None
            if base in {"Subspace", "CompleteSubspace"}:
                sp = self._parse_type(node.slice, node)
                return SubspaceType(sp, complete=True) if sp else None
            if base == "Measure":
                sp = self._parse_type(node.slice, node)
                return MeasureType(sp) if sp else None
        self._err("INVALID_TYPE_EXPR", "Unsupported type annotation expression.", node)
        return None

    def _parse_theorem_func(self, fn: ast.FunctionDef) -> TheoremAST | None:
        for node in ast.walk(fn):
            if isinstance(node, ast.Name):
                self._source_names.add(node.id)
            elif isinstance(node, ast.arg):
                self._source_names.add(node.arg)
            elif isinstance(node, ast.Constant) and isinstance(node.value, str) and node.value.isidentifier():
                self._source_names.add(node.value)
        binders: list[Binder] = []
        for arg in fn.args.args:
            ty = self._parse_type(arg.annotation, arg)
            if ty is not None:
                binders.append(Binder(arg.arg, ty, span=self._span(arg)))
                if isinstance(ty, (FnType, LinearMapType, BoundedLinearMapType, GroupHomType, MeasureType)):
                    self._callable_vars.add(arg.arg)

        assumptions: list[Assumption] = []
        steps: list[ProofStepAST] = []
        conclusion: PropExpr | None = None
        proof_props: dict[str, PropExpr] = {}

        body = list(fn.body)
        if (
            body
            and isinstance(body[0], ast.Expr)
            and isinstance(body[0].value, ast.Constant)
            and isinstance(body[0].value.value, str)
        ):
            body = body[1:]

        def _resolve_prop_or_handle(expr_node: ast.AST) -> PropExpr | None:
            """Resolve either a direct proposition AST or a proof-handle expression (`h`, `h1 and h2`)."""
            if isinstance(expr_node, ast.Name) and expr_node.id in proof_props:
                return proof_props[expr_node.id]
            if isinstance(expr_node, ast.BoolOp):
                op_name = "and" if isinstance(expr_node.op, ast.And) else "or"
                resolved = [_resolve_prop_or_handle(v) for v in expr_node.values]
                if any(r is None for r in resolved):
                    return None
                acc = resolved[0]
                assert acc is not None
                for nxt in resolved[1:]:
                    assert nxt is not None
                    acc = LogicOp(op_name, acc, nxt, span=self._span(expr_node))
                return acc
            return self._parse_prop(expr_node)

        def assumption_context(stmt: ast.stmt) -> ast.withitem | None:
            if isinstance(stmt, ast.With) and len(stmt.items) == 1:
                item = stmt.items[0]
                if isinstance(item.context_expr, ast.Call) and self._call_name(item.context_expr) == "assume":
                    return item
            return None

        def has_theorem_return(stmt_list: list[ast.stmt]) -> bool:
            for stmt in stmt_list:
                if isinstance(stmt, ast.Return):
                    return True
                if (isinstance(stmt, ast.If) and not stmt.orelse) or assumption_context(stmt):
                    if has_theorem_return(stmt.body):
                        return True
            return False

        def process_stmts(stmt_list: list[ast.stmt]) -> None:
            nonlocal conclusion
            for index, stmt in enumerate(stmt_list):
                final = index == len(stmt_list) - 1
                if isinstance(stmt, ast.Return):
                    if not final:
                        self._err("NONTERMINAL_RETURN", "The theorem return must end its proof block.", stmt)
                        return
                    if stmt.value is None:
                        self._err("EMPTY_RETURN", "Theorem must return its conclusion proposition.", stmt)
                        return
                    if isinstance(stmt.value, ast.Call) and self._call_name(stmt.value) == "prove":
                        step, prop = self._parse_prove_call(stmt.value, stmt)
                        if prop is not None:
                            conclusion = prop
                        if step is not None:
                            steps.append(step)
                            proof_props[step.name] = step.prop
                    else:
                        conclusion = _resolve_prop_or_handle(stmt.value)
                elif self._is_top_level_assume(stmt):
                    if steps:
                        self._err("LATE_ASSUMPTION", "Theorem hypotheses must precede proof steps.", stmt)
                        return
                    asm = self._parse_assume_stmt(stmt)
                    if asm is not None:
                        assumptions.append(asm)
                        proof_props[asm.name] = asm.prop
                elif (item := assumption_context(stmt)) or (
                    isinstance(stmt, ast.If) and not stmt.orelse and has_theorem_return(stmt.body)
                ):
                    # Only a terminal chain can be lifted to the theorem telescope.
                    if not final or steps:
                        self._err(
                            "NONTERMINAL_ASSUMPTION",
                            "An assumption block must contain the rest of the theorem proof and precede proof steps.",
                            stmt,
                        )
                        return
                    if item is not None:
                        call = item.context_expr
                        opt_var = item.optional_vars
                        if len(call.args) != 1 or call.keywords or (
                            opt_var is not None and not isinstance(opt_var, ast.Name)
                        ):
                            self._err("INVALID_ASSUME", "Use `with assume(proposition)` with an optional local name.", stmt)
                            return
                        condition = call.args[0]
                    else:
                        opt_var = None
                        condition = stmt.test
                    prop = self._parse_prop(condition)
                    if prop is not None:
                        aname = opt_var.id if isinstance(opt_var, ast.Name) else self._fresh_name("h_asm")
                        assumptions.append(Assumption(aname, prop, span=self._span(stmt)))
                        proof_props[aname] = prop
                    process_stmts(stmt.body)
                else:
                    parsed = self._parse_proof_stmt(stmt)
                    if parsed is not None:
                        steps.append(parsed)
                        if isinstance(parsed, (HaveStepAST, CertifyStepAST)):
                            proof_props[parsed.name] = parsed.prop
                        elif isinstance(parsed, (CaseSplitStepAST, InductionStepAST)) and parsed.result_name and parsed.goal:
                            proof_props[parsed.result_name] = parsed.goal

        process_stmts(body)

        if conclusion is None:
            # Allow `prove(...)` as final statement without explicit `return`
            if steps and isinstance(steps[-1], HaveStepAST):
                conclusion = steps[-1].prop
            elif steps and isinstance(steps[-1], CertifyStepAST):
                conclusion = steps[-1].prop
            elif steps and isinstance(steps[-1], (CaseSplitStepAST, InductionStepAST)) and steps[-1].goal is not None:
                conclusion = steps[-1].goal
            else:
                self._err(
                    "MISSING_CONCLUSION",
                    f"Theorem `{fn.name}` has no conclusion (`return <proposition>` or `prove(<proposition>)`).",
                    fn,
                )
                return None

        return TheoremAST(
            name=fn.name,
            binders=tuple(binders),
            assumptions=tuple(assumptions),
            conclusion=conclusion,
            steps=tuple(steps),
            frontend="python",
            source_text=self.source,
            span=self._span(fn),
        )

    def _call_name(self, call: ast.Call) -> str | None:
        if isinstance(call.func, ast.Name):
            return call.func.id
        return None

    def _is_top_level_assume(self, stmt: ast.stmt) -> bool:
        if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
            return self._call_name(stmt.value) == "assume"
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.value, ast.Call):
            return self._call_name(stmt.value) == "assume"
        return False

    def _parse_assume_stmt(self, stmt: ast.stmt) -> Assumption | None:
        name: str | None = None
        if isinstance(stmt, ast.Assign):
            target = stmt.targets[0]
            if isinstance(target, ast.Name):
                name = target.id
            call = stmt.value
        else:
            assert isinstance(stmt, ast.Expr)
            call = stmt.value
        assert isinstance(call, ast.Call)
        if not call.args:
            self._err("INVALID_ASSUME", "`assume(...)` requires a proposition argument.", stmt)
            return None
        prop = self._parse_prop(call.args[0])
        for kw in call.keywords:
            if kw.arg == "name" and isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, str):
                name = kw.value.value
        if name is None:
            name = self._fresh_name("h_asm")
        return Assumption(name=name, prop=prop, span=self._span(stmt)) if prop else None

    def _parse_prove_call(
        self, call: ast.Call, stmt: ast.AST
    ) -> tuple[HaveStepAST | None, PropExpr | None]:
        if not call.args:
            self._err("INVALID_PROVE", "`prove(...)` requires a conclusion proposition.", stmt)
            return None, None
        prop = self._parse_prop(call.args[0])
        if prop is None:
            return None, None
        rule, deps, thm_name, thm_args, witness = self._parse_proof_kwargs(call, stmt)
        step = HaveStepAST(
            name=self._fresh_name("h_goal"),
            prop=prop,
            justification=rule,
            deps=deps,
            theorem_name=thm_name,
            theorem_args=thm_args,
            witness=witness,
            span=self._span(stmt),
        )
        return step, prop

    def _parse_proof_kwargs(
        self, call: ast.Call, stmt: ast.AST
    ) -> tuple[str, tuple[str, ...], str | None, tuple[Expr, ...], Expr | None]:
        rule = "auto"
        deps: list[str] = []
        thm_name: str | None = None
        thm_args: list[Expr] = []
        witness: Expr | None = None

        for kw in call.keywords:
            if kw.arg == "by":
                if isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, str):
                    rule = kw.value.value
                    if rule not in ALLOWED_RULES:
                        self._err(
                            "UNKNOWN_JUSTIFICATION_RULE",
                            f"Unknown proof justification rule `{rule}`.",
                            kw.value,
                        )
                else:
                    self._err("INVALID_BY_ARG", "`by=` must be a string rule name.", kw.value)
            elif kw.arg == "using":
                deps.extend(self._extract_dep_list(kw.value))
            elif kw.arg == "theorem":
                if isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, str):
                    thm_name = kw.value.value
                    if rule == "auto":
                        rule = "theorem"
                else:
                    self._err("INVALID_THEOREM_ARG", "`theorem=` must be a string theorem name.", kw.value)
            elif kw.arg == "args":
                if isinstance(kw.value, (ast.List, ast.Tuple)):
                    for elt in kw.value.elts:
                        e = self._parse_expr(elt)
                        if e is not None:
                            thm_args.append(e)
                else:
                    self._err("INVALID_ARGS", "`args=` must be a list or tuple of expressions.", kw.value)
            elif kw.arg == "witness":
                witness = self._parse_expr(kw.value)
                if rule == "auto":
                    rule = "witness"
            elif kw.arg == "name":
                pass
            else:
                self._err(
                    "UNKNOWN_KWARG", f"Unknown keyword argument `{kw.arg}`.", kw,
                    repair_hint="Put the proposition in the first argument. Use `by`, `using`, `theorem`, `args`, or `witness` to describe its proof.",
                )

        return rule, tuple(deps), thm_name, tuple(thm_args), witness

    def _extract_dep_list(self, node: ast.AST) -> list[str]:
        deps: list[str] = []
        if isinstance(node, (ast.List, ast.Tuple)):
            for elt in node.elts:
                if isinstance(elt, ast.Name):
                    deps.append(elt.id)
                elif isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                    deps.append(elt.value)
                else:
                    self._err(
                        "INVALID_DEP", "Proof dependencies must be hypothesis names.", elt,
                        repair_hint="Prove an intermediate proposition with `h = have(P)` before citing `using=[h]`.",
                    )
        elif isinstance(node, ast.Name):
            deps.append(node.id)
        elif isinstance(node, ast.Constant) and isinstance(node.value, str):
            deps.append(node.value)
        else:
            self._err("INVALID_USING", "`using=` must be a list/tuple of hypothesis names.", node)
        return deps

    def _parse_proof_stmt(self, stmt: ast.stmt) -> ProofStepAST | None:
        # Reject numerical testing loops masquerading as proof!
        if isinstance(stmt, (ast.For, ast.While)):
            self._err(
                "NUMERICAL_TESTING_NOT_PROOF",
                "Imperative `for`/`while` loops cannot establish universal mathematical proofs (numerical testing is status TESTED, not PROVED).",
                stmt,
                repair_hint="Use `with induction(n):` for mathematical induction or algebraic/logical proof steps.",
            )
            return None

        # Reject try/except/class/delete/global/etc.
        if isinstance(stmt, (ast.Try, ast.ClassDef, ast.Delete, ast.Global, ast.Nonlocal, ast.Raise)):
            self._err(
                "UNSUPPORTED_CONSTRUCT",
                f"Imperative Python construct `{type(stmt).__name__}` is not part of MORPH's mathematical subset.",
                stmt,
            )
            return None

        # `assert P` -> proof obligation (`HaveStepAST`)
        if isinstance(stmt, ast.Assert):
            prop = self._parse_prop(stmt.test)
            if prop is None:
                return None
            return HaveStepAST(
                name=self._fresh_name("h_assert"),
                prop=prop,
                justification="auto",
                span=self._span(stmt),
            )

        # Assignment: `h = have(...)` | `h = by_theorem(...)` | `h = certify(...)` | `x = expr`
        if isinstance(stmt, ast.Assign):
            if len(stmt.targets) != 1 or not isinstance(stmt.targets[0], ast.Name):
                self._err("INVALID_ASSIGN_TARGET", "Only simple single-variable assignments are supported.", stmt)
                return None
            target_name = stmt.targets[0].id
            return self._parse_binding(target_name, None, stmt.value, stmt)

        if isinstance(stmt, ast.AnnAssign):
            if not isinstance(stmt.target, ast.Name) or stmt.value is None:
                self._err("INVALID_ANN_ASSIGN", "Annotated assignment must bind a simple name to a value.", stmt)
                return None
            ty = self._parse_type(stmt.annotation, stmt)
            return self._parse_binding(stmt.target.id, ty, stmt.value, stmt)

        # Expression statement: `have(...)`, `certify(...)`, `contradiction(...)`, `prove(...)`
        if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
            cname = self._call_name(stmt.value)
            if cname == "have":
                return self._parse_have_call(self._fresh_name("h"), stmt.value, stmt)
            if cname == "by_theorem":
                return self._parse_by_theorem_call(self._fresh_name("h_thm"), stmt.value, stmt)
            if cname == "certify":
                return self._parse_certify_call(self._fresh_name("h_cert"), stmt.value, stmt)
            if cname == "contradiction":
                return self._parse_contradiction_call(stmt.value, stmt)
            if cname == "prove":
                step, _ = self._parse_prove_call(stmt.value, stmt)
                return step
            self._err(
                "UNSUPPORTED_OPERATION",
                f"Unsupported statement call `{cname or '<expr>'}` in proof body.",
                stmt,
                repair_hint="Use `have(...)`, `assert ...`, `by_theorem(...)`, `certify(...)`, `contradiction(...)`, or `prove(...)`.",
            )
            return None

        # Scoped case analysis: `if cond: ... else: ...`
        if isinstance(stmt, ast.If):
            return self._parse_if_case_split(stmt)

        # Scoped induction: `with induction(n): ...`
        if isinstance(stmt, ast.With):
            return self._parse_with_stmt(stmt)

        self._err(
            "UNSUPPORTED_STATEMENT",
            f"Unsupported Python statement `{type(stmt).__name__}` in proof body.",
            stmt,
        )
        return None

    def _parse_binding(
        self,
        name: str,
        ty: MathType | None,
        value: ast.AST,
        stmt: ast.AST,
    ) -> ProofStepAST | None:
        if isinstance(value, ast.Call):
            cname = self._call_name(value)
            if cname == "have":
                return self._parse_have_call(name, value, stmt)
            if cname == "by_theorem":
                return self._parse_by_theorem_call(name, value, stmt)
            if cname == "certify":
                return self._parse_certify_call(name, value, stmt)
            if cname == "prove":
                step, _ = self._parse_prove_call(value, stmt)
                if step:
                    return HaveStepAST(
                        name=name,
                        prop=step.prop,
                        justification=step.justification,
                        deps=step.deps,
                        theorem_name=step.theorem_name,
                        theorem_args=step.theorem_args,
                        witness=step.witness,
                        span=step.span,
                    )
                return None
        expr = self._parse_expr(value)
        if expr is None:
            return None
        return LetStepAST(name=name, expr=expr, ty=ty, span=self._span(stmt))

    def _parse_have_call(self, name: str, call: ast.Call, stmt: ast.AST) -> HaveStepAST | None:
        if not call.args:
            self._err("INVALID_HAVE", "`have(...)` requires a proposition argument.", stmt)
            return None
        prop = self._parse_prop(call.args[0])
        if prop is None:
            return None
        for kw in call.keywords:
            if kw.arg == "name" and isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, str):
                name = kw.value.value
        rule, deps, thm_name, thm_args, witness = self._parse_proof_kwargs(call, stmt)
        return HaveStepAST(
            name=name,
            prop=prop,
            justification=rule,
            deps=deps,
            theorem_name=thm_name,
            theorem_args=thm_args,
            witness=witness,
            span=self._span(stmt),
        )

    def _parse_by_theorem_call(self, name: str, call: ast.Call, stmt: ast.AST) -> HaveStepAST | None:
        # Syntax: by_theorem("sq_nonneg", a - b, proves=(0 <= (a - b)**2))
        if not call.args or not (isinstance(call.args[0], ast.Constant) and isinstance(call.args[0].value, str)):
            self._err(
                "INVALID_BY_THEOREM",
                "`by_theorem(name, *args, proves=...)` requires a string theorem name as first argument.",
                stmt,
            )
            return None
        thm_name = call.args[0].value
        thm_args: list[Expr] = []
        for arg in call.args[1:]:
            e = self._parse_expr(arg)
            if e is not None:
                thm_args.append(e)
        prop: PropExpr | None = None
        deps: list[str] = []
        for kw in call.keywords:
            if kw.arg == "proves":
                prop = self._parse_prop(kw.value)
            elif kw.arg == "using":
                deps.extend(self._extract_dep_list(kw.value))
            elif kw.arg == "name" and isinstance(kw.value, ast.Constant) and isinstance(kw.value.value, str):
                name = kw.value.value
            else:
                self._err("UNKNOWN_KWARG", f"Unknown keyword `{kw.arg}` in `by_theorem`.", kw)
        if prop is None:
            self._err(
                "MISSING_PROVES",
                "`by_theorem(...)` requires `proves=<proposition>` specifying the resulting statement.",
                stmt,
                repair_hint="Add `proves=...` with the explicit proposition established by the theorem.",
            )
            return None
        return HaveStepAST(
            name=name,
            prop=prop,
            justification="theorem",
            deps=tuple(deps),
            theorem_name=thm_name,
            theorem_args=tuple(thm_args),
            span=self._span(stmt),
        )

    def _parse_certify_call(self, name: str, call: ast.Call, stmt: ast.AST) -> CertifyStepAST | None:
        if not call.args:
            self._err("INVALID_CERTIFY", "`certify(...)` requires a decidable proposition.", stmt)
            return None
        prop = self._parse_prop(call.args[0])
        if prop is None:
            return None
        return CertifyStepAST(name=name, prop=prop, span=self._span(stmt))

    def _parse_contradiction_call(self, call: ast.Call, stmt: ast.AST) -> ContradictionStepAST:
        deps: list[str] = []
        goal: PropExpr | None = None
        for kw in call.keywords:
            if kw.arg == "using":
                deps.extend(self._extract_dep_list(kw.value))
            elif kw.arg == "proves":
                goal = self._parse_prop(kw.value)
        for arg in call.args:
            if isinstance(arg, ast.Name):
                deps.append(arg.id)
        return ContradictionStepAST(deps=tuple(deps), goal=goal, span=self._span(stmt))

    def _parse_if_case_split(self, stmt: ast.If) -> CaseSplitStepAST | None:
        cond = self._parse_prop(stmt.test)
        if cond is None:
            return None
        if not stmt.orelse:
            self._err(
                "INCOMPLETE_CASE_SPLIT",
                "Case analysis (`if cond:`) must provide an exhaustive `else:` branch.",
                stmt,
                repair_hint="Add an `else:` branch handling `not (cond)`.",
            )
            return None

        then_steps: list[ProofStepAST] = []
        else_steps: list[ProofStepAST] = []
        pos_name = self._fresh_name("h_pos")
        neg_name = self._fresh_name("h_neg")

        for s in stmt.body:
            p = self._parse_proof_stmt(s)
            if p is not None:
                then_steps.append(p)
        for s in stmt.orelse:
            p = self._parse_proof_stmt(s)
            if p is not None:
                else_steps.append(p)

        goal: PropExpr | None = None
        if then_steps and isinstance(then_steps[-1], HaveStepAST):
            goal = then_steps[-1].prop
        elif else_steps and isinstance(else_steps[-1], HaveStepAST):
            goal = else_steps[-1].prop

        return CaseSplitStepAST(
            condition=cond,
            pos_name=pos_name,
            neg_name=neg_name,
            then_steps=tuple(then_steps),
            else_steps=tuple(else_steps),
            goal=goal,
            result_name=self._fresh_name("h_cases"),
            span=self._span(stmt),
        )

    def _parse_with_stmt(self, stmt: ast.With) -> ProofStepAST | None:
        if len(stmt.items) != 1:
            self._err("UNSUPPORTED_WITH", "Only single-context `with` blocks are supported.", stmt)
            return None
        item = stmt.items[0]
        if not isinstance(item.context_expr, ast.Call):
            self._err("UNSUPPORTED_WITH", "Unsupported `with` expression.", stmt)
            return None
        cname = self._call_name(item.context_expr)
        if cname == "induction":
            return self._parse_induction_with(item.context_expr, stmt)
        if cname == "case_split":
            return self._parse_case_split_with(item.context_expr, stmt)
        self._err("UNSUPPORTED_WITH", f"Unsupported `with {cname}(...)` construct.", stmt)
        return None

    def _parse_case_split_with(self, call: ast.Call, stmt: ast.With) -> CaseSplitStepAST | None:
        if not call.args:
            self._err("INVALID_CASE_SPLIT", "`with case_split(cond):` requires a condition.", stmt)
            return None
        cond = self._parse_prop(call.args[0])
        if cond is None:
            return None
        pos_name = "h_pos"
        neg_name = "h_neg"
        then_steps: list[ProofStepAST] = []
        else_steps: list[ProofStepAST] = []
        goal: PropExpr | None = None
        for kw in call.keywords:
            if kw.arg == "proves":
                goal = self._parse_prop(kw.value)
        for sub in stmt.body:
            if isinstance(sub, ast.With) and len(sub.items) == 1 and isinstance(sub.items[0].context_expr, ast.Call):
                sub_name = self._call_name(sub.items[0].context_expr)
                opt_var = sub.items[0].optional_vars
                if sub_name == "case_pos":
                    if isinstance(opt_var, ast.Name):
                        pos_name = opt_var.id
                    for s in sub.body:
                        p = self._parse_proof_stmt(s)
                        if p is not None:
                            then_steps.append(p)
                elif sub_name == "case_neg":
                    if isinstance(opt_var, ast.Name):
                        neg_name = opt_var.id
                    for s in sub.body:
                        p = self._parse_proof_stmt(s)
                        if p is not None:
                            else_steps.append(p)
                else:
                    self._err("INVALID_CASE_BRANCH", f"Expected `case_pos()` or `case_neg()`, got `{sub_name}`.", sub)
            else:
                self._err("INVALID_CASE_BODY", "Inside `with case_split(...)`, use `with case_pos() as h:` and `with case_neg() as h:`.", sub)
        if goal is None and then_steps and isinstance(then_steps[-1], HaveStepAST):
            goal = then_steps[-1].prop
        return CaseSplitStepAST(
            condition=cond,
            pos_name=pos_name,
            neg_name=neg_name,
            then_steps=tuple(then_steps),
            else_steps=tuple(else_steps),
            goal=goal,
            result_name=self._fresh_name("h_cases"),
            span=self._span(stmt),
        )

    def _parse_induction_with(self, call: ast.Call, stmt: ast.With) -> InductionStepAST | None:
        if not call.args or not isinstance(call.args[0], ast.Name):
            self._err(
                "INVALID_INDUCTION",
                "`with induction(n):` requires a bound `Nat` variable name.",
                stmt,
            )
            return None
        target_var = call.args[0].id
        ind_var = "k"
        ih_name = "ih"
        goal: PropExpr | None = None
        for kw in call.keywords:
            if kw.arg == "proves":
                goal = self._parse_prop(kw.value)

        base_steps: list[ProofStepAST] = []
        step_steps: list[ProofStepAST] = []
        saw_base = False
        saw_step = False

        for sub in stmt.body:
            if isinstance(sub, ast.With) and len(sub.items) == 1 and isinstance(sub.items[0].context_expr, ast.Call):
                sub_call = sub.items[0].context_expr
                sub_name = self._call_name(sub_call)
                opt_var = sub.items[0].optional_vars
                if sub_name == "base_case":
                    saw_base = True
                    for s in sub.body:
                        p = self._parse_proof_stmt(s)
                        if p is not None:
                            base_steps.append(p)
                elif sub_name == "inductive_step":
                    saw_step = True
                    if isinstance(opt_var, ast.Tuple) and len(opt_var.elts) == 2:
                        if isinstance(opt_var.elts[0], ast.Name):
                            ind_var = opt_var.elts[0].id
                        if isinstance(opt_var.elts[1], ast.Name):
                            ih_name = opt_var.elts[1].id
                    elif isinstance(opt_var, ast.Name):
                        ind_var = opt_var.id
                    for s in sub.body:
                        p = self._parse_proof_stmt(s)
                        if p is not None:
                            step_steps.append(p)
                else:
                    self._err("INVALID_INDUCTION_BRANCH", f"Expected `base_case()` or `inductive_step()`, got `{sub_name}`.", sub)
            else:
                self._err(
                    "INVALID_INDUCTION_BODY",
                    "Inside `with induction(n):`, provide `with base_case():` and `with inductive_step() as (k, ih):`.",
                    sub,
                )

        if not saw_base or not saw_step:
            self._err(
                "INCOMPLETE_INDUCTION",
                "Induction proof must include both `base_case()` and `inductive_step()`.",
                stmt,
            )

        return InductionStepAST(
            var=target_var,
            ind_var=ind_var,
            ih_name=ih_name,
            base_steps=tuple(base_steps),
            step_steps=tuple(step_steps),
            goal=goal,
            result_name=self._fresh_name("h_ind"),
            span=self._span(stmt),
        )

    # ------------------------------------------------------------------
    # Expressions & Propositions
    # ------------------------------------------------------------------

    def _parse_expr(self, node: ast.AST) -> Expr | None:
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool):
                return BoolLit(node.value, span=self._span(node))
            if isinstance(node.value, int):
                return IntLit(node.value, span=self._span(node))
            if isinstance(node.value, float):
                self._err(
                    "FLOAT_IN_PROOF",
                    f"Floating-point literal `{node.value}` is forbidden in formal proofs; use exact integers or `Rat(p, q)`.",
                    node,
                    repair_hint="Replace floating-point literals with exact rational expressions like `Rat(1, 2)`.",
                )
                return None
            self._err("UNSUPPORTED_LITERAL", f"Unsupported constant `{node.value!r}`.", node)
            return None

        if isinstance(node, ast.Name):
            return Var(node.id, span=self._span(node))

        if isinstance(node, ast.UnaryOp):
            if isinstance(node.op, ast.USub):
                operand = self._parse_expr(node.operand)
                return UnaryOp("neg", operand, span=self._span(node)) if operand else None
            if isinstance(node.op, ast.UAdd):
                return self._parse_expr(node.operand)
            self._err("UNSUPPORTED_UNARY_OP", f"Unsupported unary operator `{type(node.op).__name__}`.", node)
            return None

        if isinstance(node, ast.BinOp):
            op_map = {
                ast.Add: "add",
                ast.Sub: "sub",
                ast.Mult: "mul",
                ast.Div: "div",
                ast.Pow: "pow",
            }
            op_name = op_map.get(type(node.op))
            if op_name is None:
                self._err(
                    "UNSUPPORTED_BINOP",
                    f"Unsupported arithmetic operator `{type(node.op).__name__}`.",
                    node,
                )
                return None
            left = self._parse_expr(node.left)
            right = self._parse_expr(node.right)
            if left is None or right is None:
                return None
            return BinOp(op_name, left, right, span=self._span(node))

        if isinstance(node, ast.Call):
            cname = self._call_name(node)
            if cname in {"Rat", "frac"}:
                if (
                    len(node.args) == 2
                    and isinstance(node.args[0], ast.Constant)
                    and isinstance(node.args[1], ast.Constant)
                    and isinstance(node.args[0].value, int)
                    and isinstance(node.args[1].value, int)
                ):
                    if node.args[1].value == 0:
                        self._err("ZERO_DENOMINATOR", "Rational literal cannot have denominator 0.", node)
                        return None
                    return RatLit(node.args[0].value, node.args[1].value, span=self._span(node))
                # Allow non-literal Rat(a, b) as a / b
                if len(node.args) == 2:
                    num = self._parse_expr(node.args[0])
                    den = self._parse_expr(node.args[1])
                    if num and den:
                        return BinOp("div", num, den, span=self._span(node))
                self._err("INVALID_RAT", "`Rat(p, q)` requires numerator and denominator.", node)
                return None

            if cname in {"fin_sum", "fin_sum_range"}:
                return self._parse_fin_sum(node, exclusive=(cname == "fin_sum_range"))

            if cname in ALLOWED_MATH_FUNCS or (cname is not None and cname in self._callable_vars):
                args: list[Expr] = []
                for a in node.args:
                    parsed = self._parse_expr(a)
                    if parsed is None:
                        return None
                    args.append(parsed)
                return CallExpr(cname, tuple(args), span=self._span(node))

            self._err(
                "UNSUPPORTED_OPERATION",
                f"Unsupported function call `{cname or '<expr>'}` in mathematical expression.",
                node,
                repair_hint="Use supported mathematical operations or declared function/operator variables.",
            )
            return None

        if isinstance(node, ast.Lambda):
            if len(node.args.args) != 1:
                self._err("INVALID_LAMBDA", "Mathematical lambdas must take exactly 1 argument.", node)
                return None
            body = self._parse_expr(node.body)
            return LambdaExpr(node.args.args[0].arg, body, span=self._span(node)) if body else None

        self._err("UNSUPPORTED_EXPR", f"Unsupported expression `{type(node).__name__}`.", node)
        return None

    def _parse_fin_sum(self, call: ast.Call, exclusive: bool = False) -> FinSumExpr | None:
        if len(call.args) == 2 and isinstance(call.args[1], ast.Lambda):
            lower: Expr = IntLit(0, span=self._span(call))
            upper = self._parse_expr(call.args[0])
            lam = call.args[1]
        elif len(call.args) == 3 and isinstance(call.args[2], ast.Lambda):
            lower = self._parse_expr(call.args[0])
            upper = self._parse_expr(call.args[1])
            lam = call.args[2]
        else:
            self._err(
                "INVALID_FIN_SUM",
                "`fin_sum` / `fin_sum_range` expects `(n, lambda i: body)` or `(lower, upper, lambda i: body)`.",
                call,
            )
            return None
        if lower is None or upper is None:
            return None
        if len(lam.args.args) != 1:
            self._err("INVALID_FIN_SUM", "`fin_sum` lambda must take exactly one index variable.", lam)
            return None
        idx_var = lam.args.args[0].arg
        body = self._parse_expr(lam.body)
        if body is None:
            return None
        return FinSumExpr(idx_var, lower, upper, body, exclusive_upper=exclusive, span=self._span(call))

    def _parse_prop(self, node: ast.AST) -> PropExpr | None:
        if isinstance(node, ast.Constant) and isinstance(node.value, bool):
            return PropLit(node.value, span=self._span(node))

        if isinstance(node, ast.Name):
            return PropVar(node.id, span=self._span(node))

        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            inner = self._parse_prop(node.operand)
            return NotProp(inner, span=self._span(node)) if inner else None

        if isinstance(node, ast.BoolOp):
            op_name = "and" if isinstance(node.op, ast.And) else "or"
            parsed = [self._parse_prop(v) for v in node.values]
            if any(p is None for p in parsed):
                return None
            acc = parsed[0]
            assert acc is not None
            for nxt in parsed[1:]:
                assert nxt is not None
                acc = LogicOp(op_name, acc, nxt, span=self._span(node))
            return acc

        if isinstance(node, ast.Compare):
            op_map = {
                ast.Eq: "eq",
                ast.NotEq: "ne",
                ast.Lt: "lt",
                ast.LtE: "le",
                ast.Gt: "gt",
                ast.GtE: "ge",
            }
            clauses: list[PropExpr] = []
            cur_left = self._parse_expr(node.left)
            if cur_left is None:
                return None
            for op, comp in zip(node.ops, node.comparators):
                right = self._parse_expr(comp)
                if right is None:
                    return None
                if isinstance(op, ast.In):
                    clauses.append(InSet(cur_left, right, span=self._span(node)))
                else:
                    op_name = op_map.get(type(op))
                    if op_name is None:
                        self._err("UNSUPPORTED_COMPARE", f"Unsupported comparison `{type(op).__name__}`.", node)
                        return None
                    clauses.append(Compare(op_name, cur_left, right, span=self._span(node)))
                cur_left = right
            acc = clauses[0]
            for nxt in clauses[1:]:
                acc = LogicOp("and", acc, nxt, span=self._span(node))
            return acc

        if isinstance(node, ast.Call):
            cname = self._call_name(node)
            if cname in {"implies", "iff", "and_", "or_"} and len(node.args) == 2:
                op_map = {"implies": "implies", "iff": "iff", "and_": "and", "or_": "or"}
                l = self._parse_prop(node.args[0])
                r = self._parse_prop(node.args[1])
                return LogicOp(op_map[cname], l, r, span=self._span(node)) if (l and r) else None
            if cname == "not_" and len(node.args) == 1:
                inner = self._parse_prop(node.args[0])
                return NotProp(inner, span=self._span(node)) if inner else None
            if cname == "in_set" and len(node.args) == 2:
                el = self._parse_expr(node.args[0])
                s = self._parse_expr(node.args[1])
                return InSet(el, s, span=self._span(node)) if (el and s) else None
            if cname in {"forall", "exists"}:
                return self._parse_quantifier_call(cname, node)
            if cname in {"all", "any"} and len(node.args) == 1 and isinstance(node.args[0], ast.GeneratorExp):
                # Pythonic quantifier syntax: `all(body for x in Int)` / `any(x + y == 0 for y in Int)`
                gen = node.args[0]
                if len(gen.generators) == 1 and isinstance(gen.generators[0].target, ast.Name):
                    qname = "forall" if cname == "all" else "exists"
                    vname = gen.generators[0].target.id
                    vty = self._parse_type(gen.generators[0].iter, node)
                    if vty is not None:
                        body_p = self._parse_prop(gen.elt)
                        if body_p is not None:
                            for cond_node in reversed(gen.generators[0].ifs):
                                cp = self._parse_prop(cond_node)
                                if cp is not None:
                                    body_p = LogicOp("implies", cp, body_p, span=self._span(node))
                            return Quantifier(qname, vname, vty, body_p, span=self._span(node))
            if cname in ALLOWED_PREDICATES:
                pargs: list[Expr] = []
                for a in node.args:
                    pe = self._parse_expr(a)
                    if pe is None:
                        return None
                    pargs.append(pe)
                return PredicateProp(cname, tuple(pargs), span=self._span(node))
            self._err("UNSUPPORTED_PROP_CALL", f"Unsupported proposition constructor `{cname}`.", node)
            return None

        self._err("UNSUPPORTED_PROP", f"Expected a mathematical proposition, got `{type(node).__name__}`.", node)
        return None

    def _parse_quantifier_call(self, quant: str, call: ast.Call) -> Quantifier | None:
        # Supported forms:
        #   forall("x", Int, lambda x: ...)
        #   forall(x, Int, body_using_x)
        #   forall("x", Int, body_using_x)
        if len(call.args) != 3:
            self._err(
                "INVALID_QUANTIFIER",
                f"`{quant}(var, Type, body)` expects exactly 3 arguments.",
                call,
            )
            return None
        var_arg = call.args[0]
        if isinstance(var_arg, ast.Name):
            var_name = var_arg.id
        elif isinstance(var_arg, ast.Constant) and isinstance(var_arg.value, str):
            var_name = var_arg.value
        else:
            self._err("INVALID_QUANTIFIER_VAR", "Quantifier variable must be a name or string.", var_arg)
            return None

        var_ty = self._parse_type(call.args[1], call)
        if var_ty is None:
            return None

        body_node = call.args[2]
        if isinstance(body_node, ast.Lambda):
            if len(body_node.args.args) == 1:
                var_name = body_node.args.args[0].arg
            body_prop = self._parse_prop(body_node.body)
        else:
            body_prop = self._parse_prop(body_node)
        if body_prop is None:
            return None
        return Quantifier(quant, var_name, var_ty, body_prop, span=self._span(call))


def parse_python_proof(source: str, filename: str = "<python>") -> ParseResult:
    """Parse a Python mathematical proof file into a `TheoremAST`."""
    return PythonMathParser(source, filename=filename).parse()
