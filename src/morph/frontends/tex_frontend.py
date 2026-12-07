"""Semantic mathematical TeX parser for MORPH.

TeX is a notation system, not intrinsically a complete formal language.
This frontend parses mathematical TeX statements into MORPH's unified AST while
enforcing strict disambiguation:
- Unbound variables without declared domains produce explicit AMBIGUOUS_TEX errors
- Ambiguous inline division (`a / b c`) produces explicit AMBIGUOUS_TEX errors
- Quantifiers without explicit domains produce explicit AMBIGUOUS_TEX errors
- Unknown TeX macros produce explicit UNSUPPORTED_TEX_MACRO errors
Never silently guesses a materially different theorem.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

from ..ast_nodes import (
    Assumption,
    BinOp,
    Binder,
    CallExpr,
    Compare,
    Expr,
    FinSumExpr,
    InSet,
    IntLit,
    LogicOp,
    NotProp,
    PropExpr,
    PropLit,
    PropVar,
    Quantifier,
    TheoremAST,
    UnaryOp,
    Var,
)
from ..diagnostics import Diagnostic, DiagnosticSeverity, SourceSpan
from ..types import (
    BOOL,
    INT,
    NAT,
    PROP,
    RAT,
    REAL,
    Mat2Type,
    MathType,
    SetType,
)


@dataclass(frozen=True)
class Tok:
    kind: str  # "CMD", "IDENT", "INT", "SYM", "EOF"
    value: str
    line: int
    col: int


class TexParseError(Exception):
    def __init__(self, code: str, message: str, line: int = 1, col: int = 1, hint: str | None = None):
        super().__init__(message)
        self.code = code
        self.message = message
        self.line = line
        self.col = col
        self.hint = hint


def tokenize_tex(src: str) -> list[Tok]:
    tokens: list[Tok] = []
    i = 0
    line = 1
    col = 1
    n = len(src)

    while i < n:
        ch = src[i]
        if ch == "%":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch in " \t\r":
            i += 1
            col += 1
            continue
        if ch == "\n":
            i += 1
            line += 1
            col = 1
            continue
        if ch == "$":
            i += 1
            col += 1
            continue
        if ch == "\\":
            start_col = col
            i += 1
            col += 1
            if i < n and src[i] in ",;:! ":
                # TeX spacing command like `\,`, `\;`, `\ `
                i += 1
                col += 1
                continue
            if i < n and not src[i].isalpha():
                sym = "\\" + src[i]
                i += 1
                col += 1
                tokens.append(Tok("CMD", sym, line, start_col))
                continue
            start = i
            while i < n and src[i].isalpha():
                i += 1
                col += 1
            cmd = "\\" + src[start:i]
            if cmd in {"\\left", "\\right", "\\displaystyle", "\\quad", "\\qquad"}:
                continue
            tokens.append(Tok("CMD", cmd, line, start_col))
            continue
        if ch.isdigit():
            start_col = col
            start = i
            while i < n and src[i].isdigit():
                i += 1
                col += 1
            if i < n and src[i] == ".":
                # Detect floating-point literal in TeX
                raise TexParseError(
                    "FLOAT_IN_TEX",
                    "Decimal floating-point literals are not permitted in exact theorem statements; use `\\frac{p}{q}`.",
                    line,
                    start_col,
                    hint="Replace decimal numbers with exact fractions like \\frac{1}{2}.",
                )
            tokens.append(Tok("INT", src[start:i], line, start_col))
            continue
        if ch.isalpha():
            start_col = col
            # In mathematical TeX, multi-letter runs like `ab` mean implicit multiplication `a * b`,
            # EXCEPT when followed by `_` subscript or when inside a known multi-letter identifier.
            # Keep single letters separate unless subscripted like `a_1` or `x_{1}`.
            ident = ch
            i += 1
            col += 1
            if i < n and src[i] == "_":
                # Peek subscript digits/letter like a_1 or a_{11}
                j = i + 1
                if j < n and src[j].isalnum():
                    ident += "_" + src[j]
                    col += 2
                    i = j + 1
                elif j < n and src[j] == "{":
                    k = j + 1
                    while k < n and src[k].isalnum():
                        k += 1
                    if k < n and src[k] == "}" and k > j + 1:
                        ident += "_" + src[j + 1 : k]
                        col += (k - i) + 1
                        i = k + 1
            tokens.append(Tok("IDENT", ident, line, start_col))
            continue
        if ch in "+-*/^_(){}[],:=<>!|":
            start_col = col
            # Two-char symbols <=, >=, !=, ->
            if i + 1 < n and src[i : i + 2] in {"<=", ">=", "!=", "->"}:
                tokens.append(Tok("SYM", src[i : i + 2], line, start_col))
                i += 2
                col += 2
            else:
                tokens.append(Tok("SYM", ch, line, start_col))
                i += 1
                col += 1
            continue
        raise TexParseError("UNEXPECTED_CHAR", f"Unexpected character `{ch}` in TeX.", line, col)

    tokens.append(Tok("EOF", "", line, col))
    return tokens


@dataclass
class TexParseResult:
    theorem: TheoremAST | None
    diagnostics: list[Diagnostic]


class TexParser:
    """Recursive-descent semantic parser for mathematical TeX."""

    def __init__(self, source: str, filename: str = "<tex>", default_name: str = "tex_theorem") -> None:
        self.source = source
        self.filename = filename
        self.default_name = default_name
        self.diagnostics: list[Diagnostic] = []
        self.tokens: list[Tok] = []
        self.pos = 0
        self._bound_vars: list[set[str]] = [set()]

    def _peek(self, offset: int = 0) -> Tok:
        idx = min(self.pos + offset, len(self.tokens) - 1)
        return self.tokens[idx]

    def _advance(self) -> Tok:
        tok = self._peek()
        if self.pos < len(self.tokens) - 1:
            self.pos += 1
        return tok

    def _match(self, kind: str, value: str | None = None) -> Tok | None:
        t = self._peek()
        if t.kind == kind and (value is None or t.value == value):
            return self._advance()
        return None

    def _expect(self, kind: str, value: str | None = None) -> Tok:
        t = self._peek()
        if t.kind == kind and (value is None or t.value == value):
            return self._advance()
        expected = f"`{value}`" if value else kind
        raise TexParseError(
            "TEX_SYNTAX_ERROR",
            f"Expected {expected}, found `{t.value or t.kind}`.",
            t.line,
            t.col,
        )

    def _span_at(self, tok: Tok) -> SourceSpan:
        return SourceSpan(
            file=self.filename,
            line=tok.line,
            col=tok.col,
            end_line=tok.line,
            end_col=tok.col + max(1, len(tok.value)),
            frontend="tex",
        )

    def _extract_theorem_body(self, text: str) -> tuple[str, str]:
        """Extract theorem name and inner mathematical body from optional LaTeX environment."""
        name = self.default_name
        m = re.search(
            r"\\begin\{(?:theorem|lemma|proposition)\}(?:\[([^\]]+)\])?(.*?)\\end\{(?:theorem|lemma|proposition)\}",
            text,
            flags=re.DOTALL,
        )
        if m:
            if m.group(1):
                raw_name = re.sub(r"[^A-Za-z0-9_]", "_", m.group(1).strip())
                if raw_name and raw_name[0].isalpha():
                    name = raw_name
            return name, m.group(2).strip()
        # Strip outer \[ ... \] if present
        cleaned = text.strip()
        if cleaned.startswith("\\[") and cleaned.endswith("\\]"):
            cleaned = cleaned[2:-2].strip()
        return name, cleaned

    def parse(self) -> TexParseResult:
        thm_name, body = self._extract_theorem_body(self.source)
        try:
            self.tokens = tokenize_tex(body)
            prop = self._parse_prop()
            if self._peek().kind != "EOF":
                t = self._peek()
                raise TexParseError(
                    "TEX_TRAILING_TOKENS",
                    f"Unexpected trailing token `{t.value}` in TeX theorem.",
                    t.line,
                    t.col,
                )
        except TexParseError as err:
            self.diagnostics.append(
                Diagnostic(
                    code=err.code,
                    severity=DiagnosticSeverity.ERROR,
                    message=err.message,
                    span=SourceSpan(
                        file=self.filename,
                        line=err.line,
                        col=err.col,
                        end_line=err.line,
                        end_col=err.col + 1,
                        frontend="tex",
                    ),
                    repair_hint=err.hint,
                )
            )
            return TexParseResult(None, self.diagnostics)

        # Unpack top-level universal quantifiers & top-level implications into TheoremAST
        binders: list[Binder] = []
        assumptions: list[Assumption] = []
        cur = prop
        while isinstance(cur, Quantifier) and cur.quant == "forall":
            binders.append(Binder(cur.var, cur.var_type, span=cur.span))
            cur = cur.body

        asm_idx = 0
        while isinstance(cur, LogicOp) and cur.op == "implies":
            asm_idx += 1
            assumptions.append(Assumption(f"h_{asm_idx}", cur.left, span=cur.span))
            cur = cur.right

        # Check for unbound free variables (strict anti-ambiguity check!)
        bound = {b.name for b in binders}
        free_vars = self._collect_free_vars_prop(prop, set())
        if free_vars:
            names = ", ".join(sorted(free_vars))
            self.diagnostics.append(
                Diagnostic(
                    code="AMBIGUOUS_TEX",
                    severity=DiagnosticSeverity.ERROR,
                    message=f"Ambiguous TeX statement: unbound variable(s) `{names}` have no declared mathematical domain.",
                    span=SourceSpan(file=self.filename, line=1, col=1, frontend="tex"),
                    repair_hint=f"Bind variables explicitly with quantifiers, e.g., `\\forall {sorted(free_vars)[0]} \\in \\mathbb{{R}}, ...`.",
                )
            )
            return TexParseResult(None, self.diagnostics)

        thm = TheoremAST(
            name=thm_name,
            binders=tuple(binders),
            assumptions=tuple(assumptions),
            conclusion=cur,
            steps=(),
            frontend="tex",
            source_text=self.source,
            span=SourceSpan(file=self.filename, line=1, col=1, frontend="tex"),
        )
        return TexParseResult(thm, self.diagnostics)

    def _collect_free_vars_expr(self, e: Expr, bound: set[str]) -> set[str]:
        if isinstance(e, Var):
            return set() if e.name in bound else {e.name}
        if isinstance(e, UnaryOp):
            return self._collect_free_vars_expr(e.operand, bound)
        if isinstance(e, BinOp):
            return self._collect_free_vars_expr(e.left, bound) | self._collect_free_vars_expr(e.right, bound)
        if isinstance(e, CallExpr):
            out: set[str] = set()
            for a in e.args:
                out |= self._collect_free_vars_expr(a, bound)
            return out
        if isinstance(e, FinSumExpr):
            return (
                self._collect_free_vars_expr(e.lower, bound)
                | self._collect_free_vars_expr(e.upper, bound)
                | self._collect_free_vars_expr(e.body, bound | {e.var})
            )
        return set()

    def _collect_free_vars_prop(self, p: PropExpr, bound: set[str]) -> set[str]:
        if isinstance(p, PropLit):
            return set()
        if isinstance(p, PropVar):
            return set() if p.name in bound else {p.name}
        if isinstance(p, Compare):
            return self._collect_free_vars_expr(p.left, bound) | self._collect_free_vars_expr(p.right, bound)
        if isinstance(p, InSet):
            return self._collect_free_vars_expr(p.element, bound) | self._collect_free_vars_expr(p.set_expr, bound)
        if isinstance(p, NotProp):
            return self._collect_free_vars_prop(p.operand, bound)
        if isinstance(p, LogicOp):
            return self._collect_free_vars_prop(p.left, bound) | self._collect_free_vars_prop(p.right, bound)
        if isinstance(p, Quantifier):
            return self._collect_free_vars_prop(p.body, bound | {p.var})
        return set()

    # ------------------------------------------------------------------
    # Grammar:
    #   prop := quantifier | iff_prop
    #   iff_prop := imp_prop ( (\iff|\Leftrightarrow) imp_prop )*
    #   imp_prop := or_prop ( (\implies|\Rightarrow|\to) imp_prop )?
    #   or_prop := and_prop ( \lor and_prop )*
    #   and_prop := not_prop ( \land not_prop )*
    #   not_prop := \neg not_prop | atom_prop
    # ------------------------------------------------------------------

    def _parse_prop(self) -> PropExpr:
        t = self._peek()
        if t.kind == "CMD" and t.value in {"\\forall", "\\exists"}:
            return self._parse_quantifier()
        return self._parse_iff()

    def _parse_quantifier(self) -> PropExpr:
        qtok = self._advance()
        quant = "forall" if qtok.value == "\\forall" else "exists"

        # Parse one or more comma-separated variables: `\forall a, b \in \mathbb{R}, ...`
        var_names: list[str] = []
        vtok = self._expect("IDENT")
        var_names.append(vtok.value)
        while self._match("SYM", ","):
            # Stop if the comma is the quantifier separator (e.g. `\forall x, ...` with missing domain!)
            nxt = self._peek()
            if nxt.kind == "IDENT" and self._peek(1).value in {",", "\\in", ":"}:
                var_names.append(self._advance().value)
            else:
                raise TexParseError(
                    "AMBIGUOUS_TEX",
                    f"Quantifier `{qtok.value} {', '.join(var_names)}` is missing an explicit mathematical domain (e.g., `\\in \\mathbb{{R}}`).",
                    qtok.line,
                    qtok.col,
                    hint="Specify the domain explicitly, e.g. `\\forall x \\in \\mathbb{Z}, ...`.",
                )

        if self._match("CMD", "\\in") or self._match("SYM", ":"):
            var_ty = self._parse_domain_type()
        else:
            raise TexParseError(
                "AMBIGUOUS_TEX",
                f"Quantifier `{qtok.value} {', '.join(var_names)}` omits its domain; MORPH never guesses domains.",
                qtok.line,
                qtok.col,
                hint="Add `\\in \\mathbb{N}`, `\\in \\mathbb{Z}`, `\\in \\mathbb{Q}`, `\\in \\mathbb{R}`, or `: Prop`.",
            )

        # Optional separator comma or colon or dot before body
        self._match("SYM", ",") or self._match("SYM", ":")

        body = self._parse_prop()
        res = body
        for vn in reversed(var_names):
            res = Quantifier(quant, vn, var_ty, res, span=self._span_at(qtok))
        return res

    def _parse_domain_type(self) -> MathType:
        t = self._peek()
        if t.kind == "CMD" and t.value == "\\mathbb":
            self._advance()
            self._expect("SYM", "{")
            sym = self._expect("IDENT").value
            self._expect("SYM", "}")
            mapping = {"N": NAT, "Z": INT, "Q": RAT, "R": REAL}
            if sym in mapping:
                return mapping[sym]
            raise TexParseError("UNKNOWN_DOMAIN", f"Unknown blackboard-bold domain `\\mathbb{{{sym}}}`.", t.line, t.col)

        if t.kind == "CMD" and t.value in {"\\mathrm", "\\text", "\\operatorname"}:
            self._advance()
            self._expect("SYM", "{")
            word = self._read_braced_word()
            if word in {"Prop", "Bool", "Nat", "Int", "Rat", "Real"}:
                return {"Prop": PROP, "Bool": BOOL, "Nat": NAT, "Int": INT, "Rat": RAT, "Real": REAL}[word]
            if word in {"Mat", "Mat2", "M"}:
                # Optional `_2` or `_{2}` followed by `(R)`
                if self._match("SYM", "_") or (self._peek().kind == "IDENT" and self._peek().value == "_2"):
                    pass
                # Parse optional subscript `_` already merged or `_{2}`
                if self._peek().kind == "SYM" and self._peek().value == "(":
                    self._advance()
                    inner = self._parse_domain_type()
                    self._expect("SYM", ")")
                    return Mat2Type(inner)
                raise TexParseError("AMBIGUOUS_TEX", "Matrix domain requires scalar type, e.g., `\\mathrm{Mat2}(\\mathbb{Z})`.", t.line, t.col)
            if word == "Set":
                self._expect("SYM", "(")
                inner = self._parse_domain_type()
                self._expect("SYM", ")")
                return SetType(inner)
            raise TexParseError("UNKNOWN_DOMAIN", f"Unknown domain `\\mathrm{{{word}}}`.", t.line, t.col)

        if t.kind == "IDENT":
            # Support `Prop`, `Nat`, `Int`, `Rat`, `Real`, `Mat2(Int)` (note tokenizer splits letters; check M a t 2 or Prop)
            # Reconstruct consecutive IDENT tokens when parsing a domain name
            word = self._read_ident_word()
            if word in {"Prop", "Bool", "Nat", "Int", "Rat", "Real"}:
                return {"Prop": PROP, "Bool": BOOL, "Nat": NAT, "Int": INT, "Rat": RAT, "Real": REAL}[word]
            if word in {"Mat2", "M_2"}:
                self._expect("SYM", "(")
                inner = self._parse_domain_type()
                self._expect("SYM", ")")
                return Mat2Type(inner)
            raise TexParseError("UNKNOWN_DOMAIN", f"Unknown mathematical domain `{word}`.", t.line, t.col)

        raise TexParseError("EXPECTED_DOMAIN", f"Expected mathematical domain, found `{t.value}`.", t.line, t.col)

    def _read_braced_word(self) -> str:
        parts: list[str] = []
        while self._peek().kind != "EOF" and not (self._peek().kind == "SYM" and self._peek().value == "}"):
            parts.append(self._advance().value)
        self._expect("SYM", "}")
        return "".join(parts)

    def _read_ident_word(self) -> str:
        parts: list[str] = []
        while self._peek().kind in {"IDENT", "INT"}:
            parts.append(self._advance().value)
        return "".join(parts)

    def _parse_iff(self) -> PropExpr:
        left = self._parse_implies()
        while self._peek().kind == "CMD" and self._peek().value in {"\\iff", "\\Leftrightarrow"}:
            tok = self._advance()
            right = self._parse_implies()
            left = LogicOp("iff", left, right, span=self._span_at(tok))
        return left

    def _parse_implies(self) -> PropExpr:
        left = self._parse_or()
        if (self._peek().kind == "CMD" and self._peek().value in {"\\implies", "\\Rightarrow", "\\to"}) or (
            self._peek().kind == "SYM" and self._peek().value == "->"
        ):
            tok = self._advance()
            right = self._parse_prop()
            return LogicOp("implies", left, right, span=self._span_at(tok))
        return left

    def _parse_or(self) -> PropExpr:
        left = self._parse_and()
        while self._peek().kind == "CMD" and self._peek().value == "\\lor":
            tok = self._advance()
            right = self._parse_and()
            left = LogicOp("or", left, right, span=self._span_at(tok))
        return left

    def _parse_and(self) -> PropExpr:
        left = self._parse_not()
        while self._peek().kind == "CMD" and self._peek().value == "\\land":
            tok = self._advance()
            right = self._parse_not()
            left = LogicOp("and", left, right, span=self._span_at(tok))
        return left

    def _parse_not(self) -> PropExpr:
        if self._peek().kind == "CMD" and self._peek().value == "\\neg":
            tok = self._advance()
            return NotProp(self._parse_not(), span=self._span_at(tok))
        return self._parse_atom_prop()

    def _parse_atom_prop(self) -> PropExpr:
        # Handle parenthesized proposition vs parenthesized arithmetic expression!
        if self._peek().kind == "SYM" and self._peek().value == "(":
            saved = self.pos
            try:
                self._advance()
                inner = self._parse_prop()
                self._expect("SYM", ")")
                # If followed by an arithmetic operator or comparison, backtrack and parse as expr comparison!
                nxt = self._peek()
                if nxt.value not in {
                    "+", "-", "*", "/", "^", "=", "!=", "<", "<=", ">", ">=",
                    "\\cdot", "\\times", "\\neq", "\\ne", "\\le", "\\leq", "\\ge", "\\geq", "\\in",
                }:
                    return inner
            except TexParseError:
                pass
            self.pos = saved

        if self._peek().kind == "CMD" and self._peek().value in {"\\forall", "\\exists"}:
            return self._parse_quantifier()

        if self._peek().kind == "CMD" and self._peek().value == "\\top":
            tok = self._advance()
            return PropLit(True, span=self._span_at(tok))
        if self._peek().kind == "CMD" and self._peek().value == "\\bot":
            tok = self._advance()
            return PropLit(False, span=self._span_at(tok))

        # Parse left expression; if followed by relation -> Compare / InSet, else single PropVar
        saved = self.pos
        left_expr = self._parse_expr()
        rel = self._match_relation()
        if rel is not None:
            rel_op, rtok = rel
            right_expr = self._parse_expr()
            if rel_op == "in":
                return InSet(left_expr, right_expr, span=self._span_at(rtok))
            return Compare(rel_op, left_expr, right_expr, span=self._span_at(rtok))

        # No relation followed -> must be a bare propositional variable like `P` or `Q`
        if isinstance(left_expr, Var):
            return PropVar(left_expr.name, span=left_expr.span)
        t = self._peek()
        raise TexParseError(
            "EXPECTED_RELATION",
            f"Expected a relation (`=`, `\\le`, `<`, etc.) after expression, found `{t.value or t.kind}`.",
            t.line,
            t.col,
        )

    def _match_relation(self) -> tuple[str, Tok] | None:
        t = self._peek()
        sym_map = {
            "=": "eq",
            "!=": "ne",
            "<": "lt",
            "<=": "le",
            ">": "gt",
            ">=": "ge",
        }
        cmd_map = {
            "\\neq": "ne",
            "\\ne": "ne",
            "\\le": "le",
            "\\leq": "le",
            "\\ge": "ge",
            "\\geq": "ge",
            "\\in": "in",
        }
        if t.kind == "SYM" and t.value in sym_map:
            return sym_map[t.value], self._advance()
        if t.kind == "CMD" and t.value in cmd_map:
            return cmd_map[t.value], self._advance()
        return None

    # ------------------------------------------------------------------
    # Expression Grammar
    # ------------------------------------------------------------------

    def _parse_expr(self) -> Expr:
        return self._parse_add()

    def _parse_add(self) -> Expr:
        left = self._parse_mul()
        while self._peek().kind == "SYM" and self._peek().value in {"+", "-"}:
            tok = self._advance()
            right = self._parse_mul()
            op = "add" if tok.value == "+" else "sub"
            left = BinOp(op, left, right, span=self._span_at(tok))
        return left

    def _can_start_implicit_mul(self) -> bool:
        t = self._peek()
        if t.kind == "IDENT":
            return True
        if t.kind == "SYM" and t.value == "(":
            return True
        if t.kind == "CMD" and t.value in {
            "\\frac",
            "\\sum",
            "\\det",
            "\\sin",
            "\\cos",
            "\\exp",
            "\\ln",
            "\\sqrt",
            "\\operatorname",
        }:
            return True
        return False

    def _parse_mul(self) -> Expr:
        left = self._parse_unary()
        while True:
            t = self._peek()
            if (t.kind == "SYM" and t.value == "*") or (t.kind == "CMD" and t.value in {"\\cdot", "\\times"}):
                tok = self._advance()
                right = self._parse_unary()
                left = BinOp("mul", left, right, span=self._span_at(tok))
            elif t.kind == "SYM" and t.value == "/":
                tok = self._advance()
                right = self._parse_unary()
                # Strict anti-ambiguity check: `a / b c` is ambiguous!
                if self._can_start_implicit_mul():
                    raise TexParseError(
                        "AMBIGUOUS_TEX",
                        "Ambiguous inline division followed by implicit multiplication (e.g., `a / b c`).",
                        tok.line,
                        tok.col,
                        hint="Use `\\frac{a}{bc}` or explicit parentheses `(a / b) * c`.",
                    )
                left = BinOp("div", left, right, span=self._span_at(tok))
            elif self._can_start_implicit_mul():
                right = self._parse_unary()
                left = BinOp("mul", left, right, span=right.span)
            else:
                break
        return left

    def _parse_unary(self) -> Expr:
        if self._peek().kind == "SYM" and self._peek().value == "-":
            tok = self._advance()
            return UnaryOp("neg", self._parse_unary(), span=self._span_at(tok))
        if self._peek().kind == "SYM" and self._peek().value == "+":
            self._advance()
            return self._parse_unary()
        return self._parse_pow()

    def _parse_pow(self) -> Expr:
        base = self._parse_primary()
        if self._peek().kind == "SYM" and self._peek().value == "^":
            tok = self._advance()
            if self._match("SYM", "{"):
                exp = self._parse_expr()
                self._expect("SYM", "}")
            else:
                exp = self._parse_primary()
            return BinOp("pow", base, exp, span=self._span_at(tok))
        return base

    def _parse_primary(self) -> Expr:
        t = self._peek()
        if t.kind == "INT":
            self._advance()
            return IntLit(int(t.value), span=self._span_at(t))
        if t.kind == "IDENT":
            self._advance()
            return Var(t.value, span=self._span_at(t))
        if t.kind == "SYM" and t.value == "(":
            self._advance()
            e = self._parse_expr()
            self._expect("SYM", ")")
            return e
        if t.kind == "SYM" and t.value == "{":
            self._advance()
            e = self._parse_expr()
            self._expect("SYM", "}")
            return e
        if t.kind == "CMD":
            if t.value == "\\frac":
                self._advance()
                self._expect("SYM", "{")
                num = self._parse_expr()
                self._expect("SYM", "}")
                self._expect("SYM", "{")
                den = self._parse_expr()
                self._expect("SYM", "}")
                return BinOp("div", num, den, span=self._span_at(t))
            if t.value == "\\sum":
                return self._parse_sum()
            if t.value in {"\\det", "\\sin", "\\cos", "\\exp", "\\ln", "\\sqrt"}:
                fn = t.value[1:]
                self._advance()
                arg = self._parse_func_arg()
                return CallExpr(fn, (arg,), span=self._span_at(t))
            if t.value == "\\operatorname":
                self._advance()
                self._expect("SYM", "{")
                fn_raw = self._read_braced_word()
                fn = "trace" if fn_raw in {"tr", "trace"} else fn_raw
                arg = self._parse_func_arg()
                return CallExpr(fn, (arg,), span=self._span_at(t))
            raise TexParseError(
                "UNSUPPORTED_TEX_MACRO",
                f"Unsupported TeX macro `{t.value}`.",
                t.line,
                t.col,
            )

        raise TexParseError(
            "TEX_EXPR_ERROR",
            f"Expected mathematical expression, found `{t.value or t.kind}`.",
            t.line,
            t.col,
        )

    def _parse_func_arg(self) -> Expr:
        if self._match("SYM", "("):
            e = self._parse_expr()
            self._expect("SYM", ")")
            return e
        if self._match("SYM", "{"):
            e = self._parse_expr()
            self._expect("SYM", "}")
            return e
        return self._parse_primary()

    def _parse_sum(self) -> FinSumExpr:
        stok = self._advance()  # \sum
        # Expect `_{i=0}^{n}` or `_{i=0}^n`
        # Note: `_` might be tokenized as SYM? Check our tokenizer: `_` wasn't in single-char syms unless handled!
        # Let's handle `_` in tokenizer too!
        self._expect("SYM", "_")
        self._expect("SYM", "{")
        idx_tok = self._expect("IDENT")
        self._expect("SYM", "=")
        lower = self._parse_expr()
        self._expect("SYM", "}")
        self._expect("SYM", "^")
        if self._match("SYM", "{"):
            upper = self._parse_expr()
            self._expect("SYM", "}")
        else:
            upper = self._parse_primary()
        body = self._parse_mul()
        return FinSumExpr(idx_tok.value, lower, upper, body, span=self._span_at(stok))


def parse_tex_statement(
    source: str, filename: str = "<tex>", default_name: str = "tex_theorem"
) -> TexParseResult:
    """Parse a mathematical TeX theorem statement into `TheoremAST`."""
    return TexParser(source, filename=filename, default_name=default_name).parse()
