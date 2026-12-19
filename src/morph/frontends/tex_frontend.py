"""Semantic mathematical TeX parser for MORPH.

TeX is a notation system, not intrinsically a complete formal language.
This frontend parses mathematical TeX statements into MORPH's unified AST while
enforcing strict disambiguation:
- Unbound variables without declared domains produce explicit AMBIGUOUS_TEX errors
- Ambiguous inline division (`a / b c`) produces explicit AMBIGUOUS_TEX errors
- Quantifiers without explicit domains produce explicit AMBIGUOUS_TEX errors
- Unknown TeX macros produce explicit UNSUPPORTED_TEX_MACRO errors
Never silently guesses a materially different theorem.

The frontend also accepts `proof` environments, in two shapes:

- *statement-plus-proof*: a theorem/lemma/proposition environment fixes the
  statement while the proof environment contributes proof steps only;
- *proof-document*: a lone proof environment whose body is a complete
  controlled mathematical discourse document with TeX mathematics inline.

Proof bodies are converted line by line into the controlled discourse grammar
and parsed by the shared discourse frontend.  Every unsupported structure is
rejected explicitly, a single unreadable proof line voids the whole proof,
and all diagnostics and proof-step spans are mapped back onto the original
TeX source lines.
"""

from __future__ import annotations

import io
import re
import tokenize
from dataclasses import dataclass, field, replace

from ..ast_nodes import (
    Assumption,
    BinOp,
    Binder,
    CallExpr,
    CaseSplitStepAST,
    Compare,
    Expr,
    FinSumExpr,
    InSet,
    InductionStepAST,
    ProofStepAST,
    format_prop,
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
    normalize_prop,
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

from .discourse_frontend import parse_discourse
from .discourse_frontend import parse_discourse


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


# ----------------------------------------------------------------------
# Proof-environment conversion: line-preserving TeX -> controlled discourse
#
# A `\begin{proof} ... \end{proof}` environment is converted line by line
# into controlled mathematical discourse and delegated to `parse_discourse`.
# The conversion is deliberately strict: every TeX macro outside the
# documented proof-line subset produces an explicit diagnostic, and every
# produced discourse line keeps the original source line number.
# ----------------------------------------------------------------------

_TEX_BB_MAP = {"N": "Nat", "Z": "Int", "Q": "Rat", "R": "Real"}
_TEX_DOMAIN_WORDS = frozenset({"Prop", "Bool", "Nat", "Int", "Rat", "Real"})
_TEX_REL_MAP = {
    "\\leq": "<=",
    "\\le": "<=",
    "\\geq": ">=",
    "\\ge": ">=",
    "\\neq": "!=",
    "\\ne": "!=",
    "\\cdot": "*",
    "\\times": "*",
    "\\wedge": " and ",
    "\\land": " and ",
    "\\vee": " or ",
    "\\lor": " or ",
    "\\neg": "not ",
    "\\in": " in ",
}
_TEX_IMPLICATION_CMDS = frozenset(
    {
        "\\to",
        "\\rightarrow",
        "\\Rightarrow",
        "\\Longrightarrow",
        "\\leftarrow",
        "\\Leftarrow",
        "\\iff",
        "\\Leftrightarrow",
        "\\implies",
        "\\impliedby",
    }
)
_TEX_DROP_CMDS = frozenset({"\\left", "\\right", "\\displaystyle", "\\quad", "\\qquad"})
_TEX_SPACING_CMDS = frozenset({"\\,", "\\;", "\\:", "\\!", "\\ "})
_TEX_FUNCS = frozenset({"\\det", "\\sin", "\\cos", "\\exp", "\\ln", "\\sqrt"})

_TEX_QUANT_RE = re.compile(
    r"\\(forall|exists)\s*"
    r"((?:[A-Za-z][A-Za-z0-9_]*\s*,\s*)*[A-Za-z][A-Za-z0-9_]*)\s*"
    r"(?:\\in|:)\s*"
    r"(?:\\mathbb\s*\{([NZQR])\}"
    r"|\\mathrm\s*\{([A-Za-z]+)\}"
    r"|\\text\s*\{([A-Za-z]+)\}"
    r"|([A-Za-z][A-Za-z0-9_]*))\s*"
    r"[,:]?\s*"
)


def _strip_tex_comment(raw: str) -> str:
    """Cut a TeX source line at its comment start, honouring `\\%` escapes."""
    i = 0
    n = len(raw)
    while i < n:
        if raw[i] == "\\" and i + 1 < n:
            i += 2
            continue
        if raw[i] == "%":
            return raw[:i]
        i += 1
    return raw


def _blank_comments(src: str) -> str:
    """Replace every comment region with spaces, preserving all offsets.

    Commented-out `\\begin{proof}` markers can therefore neither create nor
    destroy proof environments, while span offsets keep referring to the
    original source text.
    """
    out = list(src)
    i = 0
    n = len(src)
    while i < n:
        if src[i] == "\\" and i + 1 < n:
            i += 2
            continue
        if src[i] == "%":
            while i < n and src[i] != "\n":
                out[i] = " "
                i += 1
            continue
        i += 1
    return "".join(out)


def _scan_braced(text: str, i: int) -> tuple[str, int] | None:
    """If `text[i] == "{"`, return (inner_text, index_after_closing_brace)."""
    if i >= len(text) or text[i] != "{":
        return None
    depth = 0
    j = i
    while j < len(text):
        if text[j] == "{":
            depth += 1
        elif text[j] == "}":
            depth -= 1
            if depth == 0:
                return text[i + 1 : j], j + 1
        j += 1
    return None


def _tex_read_func_arg(text: str, i: int) -> tuple[str, str | None, int]:
    """Read one function argument at position `i`.

    Returns ("ok", inner_raw_tex, next_index) | ("missing", None, i)
    | ("unbalanced", None, i).  Accepted forms: `{...}`, `(...)`, or a
    single identifier/number primary (matching the statement grammar's
    `_parse_func_arg`).
    """
    n = len(text)
    if i >= n:
        return ("missing", None, i)
    ch = text[i]
    if ch == "{":
        scanned = _scan_braced(text, i)
        if scanned is None:
            return ("unbalanced", None, i)
        return ("ok", scanned[0], scanned[1])
    if ch == "(":
        depth = 0
        j = i
        while j < n:
            if text[j] == "(":
                depth += 1
            elif text[j] == ")":
                depth -= 1
                if depth == 0:
                    return ("ok", text[i + 1 : j], j + 1)
            j += 1
        return ("unbalanced", None, i)
    m = re.match(r"[A-Za-z][A-Za-z0-9_]*|\d+", text[i:])
    if m:
        return ("ok", m.group(0), i + m.end(0))
    return ("missing", None, i)


def _tex_convert_fragment(text: str, filename: str, line: int) -> tuple[str | None, list[Diagnostic]]:
    """Convert one proof-line TeX fragment into Python-parseable mathematics.

    The conversion never invents mathematical content: unsupported macros,
    subscripts, implication forms, and unbalanced groups all produce explicit
    diagnostics.  Multi-letter runs pass through verbatim (implicit
    multiplication is a statement-grammar feature only).
    """
    diags: list[Diagnostic] = []
    out: list[str] = []
    i = 0
    n = len(text)
    open_brace: int | None = None

    def err(code: str, message: str, pos: int, hint: str | None = None):
        diags.append(
            Diagnostic(
                code=code,
                severity=DiagnosticSeverity.ERROR,
                message=message,
                span=SourceSpan(
                    file=filename,
                    line=line,
                    col=pos + 1,
                    end_line=line,
                    end_col=pos + 2,
                    frontend="tex",
                ),
                repair_hint=hint,
            )
        )
        return None, diags

    while i < n:
        ch = text[i]
        if ch == "\\":
            j = i + 1
            if j < n and not text[j].isalpha():
                two = text[i : j + 1]
                if two in _TEX_SPACING_CMDS:
                    i = j + 1
                    continue
                return err(
                    "UNSUPPORTED_TEX_MACRO",
                    f"Unsupported TeX control sequence `{two}` in a proof line.",
                    i,
                    "Only the documented proof-line TeX subset is supported.",
                )
            while j < n and text[j].isalpha():
                j += 1
            cmd = text[i:j]
            if cmd == "\\mathbb":
                scanned = _scan_braced(text, j)
                if scanned is None:
                    return err(
                        "UNSUPPORTED_TEX_MACRO",
                        "Macro `\\mathbb` requires a braced single-letter argument.",
                        j,
                        "Write `\\mathbb{R}` for the real numbers.",
                    )
                letter, nxt = scanned
                if len(letter) != 1 or letter not in _TEX_BB_MAP:
                    return err(
                        "UNSUPPORTED_TEX_MACRO",
                        f"Blackboard-bold domain `\\mathbb{{{letter}}}` is not supported in this fragment.",
                        i,
                        "Supported domains: `\\mathbb{N}`, `\\mathbb{Z}`, `\\mathbb{Q}`, `\\mathbb{R}`.",
                    )
                out.append(_TEX_BB_MAP[letter])
                i = nxt
                continue
            if cmd == "\\frac":
                num = _scan_braced(text, j)
                if num is None:
                    return err(
                        "UNSUPPORTED_TEX_MACRO",
                        "Macro `\\frac` requires a braced numerator.",
                        j,
                        "Write `\\frac{p}{q}` with an exact integer numerator and denominator.",
                    )
                k = num[1]
                while k < n and text[k] in " \t":
                    k += 1
                den = _scan_braced(text, k)
                if den is None:
                    return err(
                        "UNSUPPORTED_TEX_MACRO",
                        "Macro `\\frac` requires a braced denominator.",
                        j,
                        "Write `\\frac{p}{q}`.",
                    )
                a, a_diags = _tex_convert_fragment(num[0], filename, line)
                if a is None:
                    diags.extend(a_diags)
                    return None, diags
                b, b_diags = _tex_convert_fragment(den[0], filename, line)
                if b is None:
                    diags.extend(b_diags)
                    return None, diags
                out.append(f"(({a})/({b}))")
                i = den[1]
                continue
            if cmd in _TEX_FUNCS:
                fn = cmd[1:]
                status, inner, nxt = _tex_read_func_arg(text, j)
                if status == "missing":
                    return err(
                        "TEX_FUNC_ARGUMENT_MISSING",
                        f"Macro `{cmd}` requires a mathematical argument.",
                        i,
                        f"Write `{cmd}{{...}}`, `{cmd}(...)`, or `{cmd} x`.",
                    )
                if status == "unbalanced":
                    return err(
                        "UNBALANCED_BRACES",
                        f"Unbalanced braces or parentheses in the argument of `{cmd}`.",
                        i,
                    )
                a, a_diags = _tex_convert_fragment(inner, filename, line)
                if a is None:
                    diags.extend(a_diags)
                    return None, diags
                out.append(f"{fn}({a})")
                i = nxt
                continue
            if cmd in {"\\mathrm", "\\text", "\\operatorname"}:
                scanned = _scan_braced(text, j)
                if scanned is None:
                    return err(
                        "UNSUPPORTED_TEX_MACRO",
                        f"Macro `{cmd}` requires a braced argument.",
                        j,
                    )
                word, nxt = scanned
                if word in _TEX_DOMAIN_WORDS:
                    out.append(word)
                elif word in {"tr", "trace"}:
                    out.append("trace")
                else:
                    return err(
                        "UNSUPPORTED_TEX_MACRO",
                        f"Roman word `{{{word}}}` after `{cmd}` is not a supported domain or operator name.",
                        i,
                        "Supported: Prop, Bool, Nat, Int, Rat, Real, tr/trace.",
                    )
                i = nxt
                continue
            if cmd in _TEX_REL_MAP:
                out.append(_TEX_REL_MAP[cmd])
                i = j
                continue
            if cmd in _TEX_IMPLICATION_CMDS:
                return err(
                    "UNSUPPORTED_PROPOSITION_FORM",
                    f"Implication macro `{cmd}` is not supported inside proof-line propositions.",
                    i,
                    "Introduce hypotheses with `Assume h: <prop>.` lines and cite them in `Since`/`By theorem` steps.",
                )
            if cmd in _TEX_DROP_CMDS:
                i = j
                continue
            if cmd == "\\sum":
                return err(
                    "UNSUPPORTED_TEX_MACRO",
                    "Finite sums `\\sum` in proof-line propositions are not supported in this fragment (statement-side only).",
                    i,
                    "State the sum identity at theorem level, or expand the sum into explicit addends.",
                )
            if cmd == "\\lvert":
                depth = 1
                j = i + len(cmd)
                inner_start = j
                while j < n and depth > 0:
                    if text.startswith("\\lvert", j) and (j + 6 == n or not text[j + 6].isalpha()):
                        depth += 1
                        j += 6
                    elif text.startswith("\\rvert", j) and (j + 6 == n or not text[j + 6].isalpha()):
                        depth -= 1
                        if depth == 0:
                            break
                        j += 6
                    else:
                        j += 1
                if depth != 0:
                    return err("AMBIGUOUS_TEX", "Unclosed `\\lvert` delimiter in TeX proof line.", i)
                inner_raw = text[inner_start:j].strip()
                if not inner_raw:
                    return err("AMBIGUOUS_TEX", "Empty `\\lvert \\rvert` absolute value in TeX proof line.", i)
                inner_conv, i_diags = _tex_convert_fragment(inner_raw, filename, line)
                if inner_conv is None:
                    diags.extend(i_diags)
                    return None, diags
                out.append(f"abs({inner_conv.strip()})")
                i = j + 6
                continue
            if cmd == "\\rvert":
                return err("AMBIGUOUS_TEX", "Unmatched `\\rvert` delimiter in TeX proof line.", i)
            if cmd in {"\\forall", "\\exists"}:
                qm = _TEX_QUANT_RE.match(text, i)
                if qm is None:
                    mb = re.match(
                        r"\\(?:forall|exists)((?:\s*[A-Za-z][A-Za-z0-9_]*\s*,)*\s*)\\mathbb\s*\{([A-Za-z]+)\}",
                        text[i:],
                    )
                    if mb is not None and mb.group(2) not in _TEX_BB_MAP:
                        return err(
                            "UNSUPPORTED_TEX_MACRO",
                            f"Blackboard-bold domain `\\mathbb{{{mb.group(2)}}}` is not supported in this fragment.",
                            i,
                            "Supported domains: `\\mathbb{N}`, `\\mathbb{Z}`, `\\mathbb{Q}`, `\\mathbb{R}`.",
                        )
                    return err(
                        "AMBIGUOUS_TEX",
                        f"Quantifier `{cmd}` is missing an explicit mathematical domain.",
                        i,
                        "Write `\\forall x \\in \\mathbb{R}, ...` or `\\forall x : Nat, ...`.",
                    )
                quant = qm.group(1)
                var_names = [v.strip() for v in qm.group(2).split(",") if v.strip()]
                if qm.group(3) is not None:
                    dom = _TEX_BB_MAP[qm.group(3)]
                else:
                    dom = qm.group(4) or qm.group(5) or qm.group(6)
                    if dom not in _TEX_DOMAIN_WORDS:
                        return err(
                            "UNKNOWN_TYPE",
                            f"Unknown mathematical domain `{dom}` in quantifier.",
                            i,
                            "Supported domains: Prop, Bool, Nat, Int, Rat, Real.",
                        )
                rest_start = qm.end(0)
                depth = 0
                body_end = n
                k = rest_start
                while k < n:
                    ck = text[k]
                    if ck == "(":
                        depth += 1
                    elif ck == ")":
                        if depth == 0:
                            body_end = k
                            break
                        depth -= 1
                    k += 1
                body_raw = text[rest_start:body_end].rstrip()
                if body_raw.endswith("."):
                    body_raw = body_raw[:-1]
                if not body_raw.strip():
                    return err(
                        "AMBIGUOUS_TEX",
                        f"Quantifier `{cmd}` has an empty body.",
                        i,
                        "Write `\\forall x \\in \\mathbb{R}, <proposition>`.",
                    )
                body, b_diags = _tex_convert_fragment(body_raw, filename, line)
                if body is None:
                    diags.extend(b_diags)
                    return None, diags
                built = body
                for v in reversed(var_names):
                    built = f"{quant}({v}, {dom}, {built})"
                out.append(built)
                i = body_end
                continue
            return err(
                "UNSUPPORTED_TEX_MACRO",
                f"Unsupported TeX macro `{cmd}` in a proof line.",
                i,
                "Only the documented proof-line TeX subset is supported.",
            )
        if ch == "_":
            if i + 1 < n and text[i + 1] == "{":
                scanned = _scan_braced(text, i + 1)
                if scanned is None:
                    return err("UNBALANCED_BRACES", "Unbalanced braces in a subscript.", i)
                sub, nxt = scanned
                if not sub or not sub.isalnum():
                    return err(
                        "UNSUPPORTED_SUBSCRIPT",
                        f"Subscript `{{{sub}}}` must be a non-empty alphanumeric run.",
                        i,
                        "Write `x_1` or `x_{11}`.",
                    )
                out.append(f"_{sub}")
                i = nxt
                continue
            if i + 1 < n and text[i + 1].isalnum():
                out.append(text[i : i + 2])
                i += 2
                continue
            return err(
                "UNSUPPORTED_SUBSCRIPT",
                "A bare `_` must be followed by an alphanumeric subscript.",
                i,
                "Write `x_1` or `x_{11}`.",
            )
        if ch == "^":
            if i + 1 < n and text[i + 1] == "{":
                scanned = _scan_braced(text, i + 1)
                if scanned is None:
                    return err("UNBALANCED_BRACES", "Unbalanced braces in an exponent.", i)
                expo, nxt = scanned
                e_conv, e_diags = _tex_convert_fragment(expo, filename, line)
                if e_conv is None:
                    diags.extend(e_diags)
                    return None, diags
                out.append(f"**({e_conv})")
                i = nxt
                continue
            out.append("^")
            i += 1
            continue
        if ch == "{":
            if open_brace is None:
                open_brace = i
            out.append("(")
            i += 1
            continue
        if ch == "}":
            return err(
                "UNBALANCED_BRACES",
                "Unbalanced `}` in a proof line: no matching `{`.",
                i,
            )
        if ch == "|":
            prev_text = "".join(out).rstrip()
            if prev_text and (prev_text[-1].isalnum() or prev_text[-1] in {")", "]"}):
                return err(
                    "AMBIGUOUS_TEX",
                    "Ambiguous vertical bar `|` after an expression; use `\\lvert ... \\rvert` or `abs(...)`.",
                    i,
                )
            j = i + 1
            pdepth = 0
            close_pos = -1
            while j < n:
                cj = text[j]
                if cj == "(":
                    pdepth += 1
                elif cj == ")":
                    pdepth -= 1
                elif cj == "|" and pdepth == 0:
                    close_pos = j
                    break
                j += 1
            if close_pos == -1:
                return err("AMBIGUOUS_TEX", "Unclosed vertical bar `|` in TeX proof line.", i)
            inner_raw = text[i + 1 : close_pos].strip()
            if not inner_raw or "|" in inner_raw:
                return err(
                    "AMBIGUOUS_TEX",
                    "Empty or nested vertical-bar `|...|` expression is ambiguous; use `\\lvert ... \\rvert` or `abs(...)`.",
                    i,
                )
            rest_after = text[close_pos + 1 :].lstrip()
            if rest_after.startswith("|"):
                return err(
                    "AMBIGUOUS_TEX",
                    "Adjacent `|...| |...|` without an explicit operator is ambiguous.",
                    close_pos,
                )
            inner_conv, i_diags = _tex_convert_fragment(inner_raw, filename, line)
            if inner_conv is None:
                diags.extend(i_diags)
                return None, diags
            out.append(f"abs({inner_conv.strip()})")
            i = close_pos + 1
            continue
        out.append(ch)
        i += 1
    if open_brace is not None:
        return err(
            "UNBALANCED_BRACES",
            "Unclosed `{` in a proof line: no matching `}`.",
            open_brace,
            "Close every mathematical group with `}`.",
        )
    return "".join(out), diags


def _expand_numeric_products(text: str, scalar_variables: frozenset[str]) -> str:
    """Expand an integer coefficient followed by unambiguous scalar names."""
    if not scalar_variables:
        return text
    try:
        tokens = list(tokenize.generate_tokens(io.StringIO(text).readline))
    except (IndentationError, tokenize.TokenError):
        return text

    parts: list[str] = []
    cursor = 0
    for number, name in zip(tokens, tokens[1:]):
        if number.type != tokenize.NUMBER or name.type != tokenize.NAME:
            continue
        if not number.string.isascii() or not number.string.isdecimal() or number.end != name.start:
            continue
        exact_name = name.string in scalar_variables
        separate_letters = len(name.string) > 1 and all(letter in scalar_variables for letter in name.string)
        if exact_name == separate_letters:
            continue
        product = name.string if exact_name else "*".join(name.string)
        parts.append(text[cursor:number.end[1]] + "*" + product)
        cursor = name.end[1]
    return "".join([*parts, text[cursor:]])


def _tex_line_to_discourse(
    raw: str, filename: str, abs_line: int, scalar_variables: frozenset[str] = frozenset(),
) -> tuple[str | None, list[Diagnostic]]:
    """Convert one raw proof-environment line into controlled discourse text."""
    s = _strip_tex_comment(raw)
    for delim in ("\\(", "\\)", "\\[", "\\]", "$"):
        s = s.replace(delim, " ")
    conv, diags = _tex_convert_fragment(s, filename, abs_line)
    if conv is None:
        return None, diags
    conv = re.sub(r"\s+\.$", ".", conv)
    return _expand_numeric_products(conv.strip(), scalar_variables), diags


def tex_proof_to_discourse(
    body: str, filename: str = "<tex>", line_base: int = 1, *,
    scalar_variables: frozenset[str] = frozenset(),
) -> tuple[str, list[Diagnostic]]:
    """Convert a `\\begin{proof}` body into line-preserving controlled discourse.

    Line `k` of the result (1-based) corresponds to source line
    `line_base + k - 1`, so discourse diagnostics can be remapped onto the
    original TeX lines exactly.  Blank and comment-only lines are preserved
    as empty lines; a line whose TeX conversion fails is reported through an
    explicit diagnostic and emitted as an empty line (no cascading errors).
    """
    diags: list[Diagnostic] = []
    out_lines: list[str] = []
    for idx, raw in enumerate(body.splitlines()):
        abs_line = line_base + idx
        stripped = raw.strip()
        if not stripped or stripped.startswith("%"):
            out_lines.append("")
            continue
        conv, ldiags = _tex_line_to_discourse(raw, filename, abs_line, scalar_variables)
        diags.extend(ldiags)
        out_lines.append(conv if conv is not None else "")
    return "\n".join(out_lines), diags


def _has_math_content(body: str) -> bool:
    """True when a statement fragment carries non-comment mathematical content."""
    for ln in body.splitlines():
        if _strip_tex_comment(ln).strip():
            return True
    return False


_PROOF_BEGIN_MARK = "\\begin{proof}"
_PROOF_END_MARK = "\\end{proof}"
_THM_ENV_BEGIN_RE = re.compile(r"\\begin\{(theorem|lemma|proposition)\}")
_TEX_STMT_LINE_RE = re.compile(r"^(Theorem|Let|Assume|Goal|Prove)\b")
_TEX_THM_DECL_RE = re.compile(r"^Theorem\s+[A-Za-z_][A-Za-z0-9_]*\s*:?\s*$", re.MULTILINE)


def _offset_to_linecol(src: str, offset: int) -> tuple[int, int]:
    """1-based (line, column) of a character offset in `src`."""
    line = src.count("\n", 0, offset) + 1
    line_start = src.rfind("\n", 0, offset) + 1
    return line, offset - line_start + 1


def _blank_span(source: str, start: int, end: int) -> str:
    """Replace a character span with spaces, preserving every offset and newline.

    Blanking the proof environment therefore keeps statement-side token
    offsets and line numbers identical to the original source.
    """
    out = list(source)
    for i in range(max(0, start), min(end, len(out))):
        if out[i] != "\n":
            out[i] = " "
    return "".join(out)


def _shift_span(span: SourceSpan, line_base: int, filename: str) -> SourceSpan:
    """Map a converted-document span back onto the original TeX source lines."""
    delta = line_base - 1
    return replace(
        span,
        file=filename,
        line=span.line + delta,
        end_line=span.end_line + delta,
        frontend="tex",
    )


def _remap_diag(diag: Diagnostic, line_base: int, filename: str) -> Diagnostic:
    """Remap one converted-document diagnostic onto original TeX source lines."""
    if diag.span is None:
        return diag
    return replace(diag, span=_shift_span(diag.span, line_base, filename))


def _remap_step_spans(
    steps: tuple[ProofStepAST, ...], line_base: int, filename: str
) -> list[ProofStepAST]:
    """Shift proof-step spans, including nested branch steps, onto source lines."""
    out: list[ProofStepAST] = []
    for step in steps:
        shifted = step
        if step.span is not None:
            shifted = replace(shifted, span=_shift_span(step.span, line_base, filename))
        if isinstance(shifted, CaseSplitStepAST):
            shifted = replace(
                shifted,
                then_steps=tuple(_remap_step_spans(shifted.then_steps, line_base, filename)),
                else_steps=tuple(_remap_step_spans(shifted.else_steps, line_base, filename)),
            )
        elif isinstance(shifted, InductionStepAST):
            shifted = replace(
                shifted,
                base_steps=tuple(_remap_step_spans(shifted.base_steps, line_base, filename)),
                step_steps=tuple(_remap_step_spans(shifted.step_steps, line_base, filename)),
            )
        out.append(shifted)
    return out


def _locate_proof_env(
    source: str, filename: str
) -> tuple[_TexProofEnv | None, list[Diagnostic]]:
    """Locate the single `\\begin{proof} ... \\end{proof}` environment, if any.

    Returns `(None, [])` for statement-only sources.  Every structural
    irregularity -- multiple or unclosed environments, stray ends, titled
    optional arguments, nesting inside a theorem environment, or ambiguous
    theorem association -- yields an explicit diagnostic and no environment,
    so callers must never fall back to statement-only parsing silently.
    Commented-out markers neither create nor destroy environments.
    """
    blanked = _blank_comments(source)
    begins = [m.start() for m in re.finditer(re.escape(_PROOF_BEGIN_MARK), blanked)]
    ends = [m.start() for m in re.finditer(re.escape(_PROOF_END_MARK), blanked)]
    diags: list[Diagnostic] = []

    def err(code: str, message: str, offset: int, hint: str | None = None) -> None:
        line, col = _offset_to_linecol(source, offset)
        diags.append(
            Diagnostic(
                code=code,
                severity=DiagnosticSeverity.ERROR,
                message=message,
                span=SourceSpan(
                    file=filename,
                    line=line,
                    col=col,
                    end_line=line,
                    end_col=col + 1,
                    frontend="tex",
                ),
                repair_hint=hint,
            )
        )

    if not begins and not ends:
        return None, []
    if len(begins) > 1:
        err(
            "TEX_ENV_STRUCTURE_ERROR",
            f"Found {len(begins)} `\\begin{{proof}}` environments; at most one proof environment is supported per file.",
            begins[1],
            "Keep exactly one `\\begin{proof} ... \\end{proof}` environment; nested or repeated proof environments are not supported.",
        )
        return None, diags
    if not begins:
        err(
            "TEX_ENV_STRUCTURE_ERROR",
            "Stray `\\end{proof}` without a matching `\\begin{proof}`.",
            ends[0],
            "Remove the unmatched `\\end{proof}`, or open the environment with `\\begin{proof}`.",
        )
        return None, diags
    begin = begins[0]
    if not ends:
        err(
            "TEX_ENV_STRUCTURE_ERROR",
            "Proof environment `\\begin{proof}` is never closed.",
            begin,
            "Close the environment with `\\end{proof}`.",
        )
        return None, diags
    end = ends[0]
    if end < begin:
        err(
            "TEX_ENV_STRUCTURE_ERROR",
            "Stray `\\end{proof}` precedes the only `\\begin{proof}`.",
            end,
            "Remove the unmatched `\\end{proof}`, or open the environment with `\\begin{proof}`.",
        )
        return None, diags
    if len(ends) > 1:
        err(
            "TEX_ENV_STRUCTURE_ERROR",
            f"Found {len(ends)} `\\end{{proof}}` markers for one `\\begin{{proof}}` environment.",
            ends[1],
            "Keep exactly one `\\end{proof}`.",
        )
        return None, diags
    titled = re.match(r"[ \t]*\[", source[begin + len(_PROOF_BEGIN_MARK):])
    if titled is not None:
        err(
            "UNSUPPORTED_TEX_ENV",
            "Titled proof environments `\\begin{proof}[Title]` are not supported.",
            begin + len(_PROOF_BEGIN_MARK) + titled.start(),
            "Write a bare `\\begin{proof}`; the theorem environment already names the result.",
        )
        return None, diags
    span_end = end + len(_PROOF_END_MARK)
    pre_text = _blank_span(blanked, begin, span_end)
    thm_spans: list[tuple[int, int]] = []
    for m in _THM_ENV_BEGIN_RE.finditer(pre_text):
        end_mark = f"\\end{{{m.group(1)}}}"
        end_idx = pre_text.find(end_mark, m.end())
        if end_idx != -1:
            thm_spans.append((m.start(), end_idx + len(end_mark)))
    for thm_begin, thm_end in thm_spans:
        if thm_begin < begin and span_end < thm_end:
            err(
                "TEX_ENV_STRUCTURE_ERROR",
                "Proof environment is nested inside a theorem/lemma/proposition environment.",
                thm_begin,
                "Place `\\begin{proof} ... \\end{proof}` after the closing `\\end{theorem}` (or the matching environment end).",
            )
            return None, diags
    if len(thm_spans) >= 2:
        err(
            "AMBIGUOUS_TEX",
            f"Found {len(thm_spans)} theorem/lemma/proposition environments with one proof environment; the proof cannot be associated with a unique statement.",
            thm_spans[1][0],
            "Keep a single theorem environment per proof file, or split the file into one statement-plus-proof document per theorem.",
        )
        return None, diags
    body_start = begin + len(_PROOF_BEGIN_MARK)
    body_line_base = _offset_to_linecol(source, body_start)[0]
    return (
        _TexProofEnv(
            text=source[body_start:end],
            body_line_base=body_line_base,
            span_start=begin,
            span_end=span_end,
        ),
        [],
    )


@dataclass(frozen=True)
class _TexProofEnv:
    """Locates one `\\begin{proof} ... \\end{proof}` environment in the source."""

    text: str  # raw body between the environment markers
    body_line_base: int  # 1-based source line of the body's first character
    span_start: int  # char offset of `\begin{proof}`
    span_end: int  # char offset just after `\end{proof}`


@dataclass
class TexParseResult:
    theorem: TheoremAST | None
    diagnostics: list[Diagnostic]
    tokens: list[Tok] = field(default_factory=list)
    statement_body: str = ""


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
        """Parse a mathematical TeX source.

        Three accepted shapes:

        - statement only (no `proof` environment): unchanged statement parsing;
        - theorem environment plus `proof` environment: the theorem environment
          uniquely fixes name, binders, hypotheses, and conclusion, while the
          proof environment contributes proof steps only (a `Goal:` line may
          restate the conclusion, but any deviation is rejected);
        - `proof` environment only: the body is a complete controlled
          mathematical discourse document with TeX mathematics inline.
        """
        env, env_diags = _locate_proof_env(self.source, self.filename)
        if env_diags:
            return TexParseResult(None, env_diags)
        if env is None:
            return self._parse_statement_source(self.source)
        pre_text = _blank_span(self.source, env.span_start, env.span_end)
        if _has_math_content(pre_text):
            return self._parse_statement_with_proof(pre_text, env)
        return self._parse_proof_document(env)

    def _parse_statement_source(self, text: str) -> TexParseResult:
        thm_name, body = self._extract_theorem_body(text)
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
            return TexParseResult(None, self.diagnostics, tokens=self.tokens, statement_body=body)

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
            return TexParseResult(None, self.diagnostics, tokens=self.tokens, statement_body=body)

        thm = TheoremAST(
            name=thm_name,
            binders=tuple(binders),
            assumptions=tuple(assumptions),
            conclusion=cur,
            steps=(),
            frontend="tex",
            source_text=text,
            span=SourceSpan(file=self.filename, line=1, col=1, frontend="tex"),
        )
        return TexParseResult(thm, self.diagnostics, tokens=self.tokens, statement_body=body)

    def _parse_statement_with_proof(self, pre_text: str, env: _TexProofEnv) -> TexParseResult:
        """Parse a theorem environment supplemented by a `proof` environment.

        The theorem environment uniquely fixes the statement; the proof body
        is converted line by line into controlled mathematical discourse and
        parsed by the shared discourse frontend.  `Theorem`/`Let`/`Assume`
        lines inside the proof environment are rejected because they would
        silently mutate the statement; a `Goal:`/`Prove:` line may restate
        the conclusion and is checked against it.  Any unreadable proof line
        voids the whole proof, and the proof must establish exactly the stated
        conclusion.
        """
        stmt_res = self._parse_statement_source(pre_text)
        stmt = stmt_res.theorem
        if stmt is None:
            return stmt_res
        scalar_variables = frozenset(binder.name for binder in stmt.binders if binder.ty in (NAT, INT, RAT, REAL))
        disc_text, conv_diags = tex_proof_to_discourse(
            env.text, self.filename, env.body_line_base, scalar_variables=scalar_variables,
        )
        if conv_diags:
            # A proof line whose mathematics cannot be interpreted voids the
            # whole proof: a partially readable proof is not a completed one.
            return TexParseResult(None, stmt_res.diagnostics + conv_diags)
        conflicts: list[Diagnostic] = []
        goal_lines = 0
        for idx, line in enumerate(disc_text.splitlines(), start=1):
            stripped = line.strip()
            if not stripped:
                continue
            m = _TEX_STMT_LINE_RE.match(stripped)
            if m is None:
                continue
            keyword = m.group(1)
            if keyword in ("Goal", "Prove"):
                # A goal line only restates the statement; consistency with
                # the theorem environment is enforced by the comparison below.
                goal_lines += 1
                continue
            abs_line = env.body_line_base + idx - 1
            conflicts.append(
                Diagnostic(
                    code="TEX_PROOF_STATEMENT_CONFLICT",
                    severity=DiagnosticSeverity.ERROR,
                    message=(
                        f"Statement-level `{keyword}` line inside the proof environment: "
                        "the theorem environment already fixes the statement."
                    ),
                    span=SourceSpan(
                        file=self.filename,
                        line=abs_line,
                        col=1,
                        end_line=abs_line,
                        end_col=len(stripped) + 1,
                        frontend="tex",
                    ),
                    repair_hint=(
                        f"Remove the `{keyword}` line from the proof environment; declare binders, "
                        "hypotheses, and the goal in the theorem environment (a single matching "
                        "`Goal:` restatement is allowed)."
                    ),
                )
            )
        if goal_lines > 1:
            conflicts.append(
                Diagnostic(
                    code="TEX_PROOF_STATEMENT_CONFLICT",
                    severity=DiagnosticSeverity.ERROR,
                    message=(
                        f"Found {goal_lines} `Goal:`/`Prove:` lines inside the proof environment; "
                        "the theorem environment fixes a single conclusion."
                    ),
                    span=SourceSpan(
                        file=self.filename,
                        line=env.body_line_base,
                        col=1,
                        end_line=env.body_line_base,
                        end_col=2,
                        frontend="tex",
                    ),
                    repair_hint="Keep exactly one matching `Goal:` line, or none.",
                )
            )
        if conflicts:
            return TexParseResult(None, stmt_res.diagnostics + conv_diags + conflicts)
        dres = parse_discourse(disc_text, self.filename)
        if dres.theorem is None:
            remapped = [_remap_diag(d, env.body_line_base, self.filename) for d in dres.diagnostics]
            return TexParseResult(None, stmt_res.diagnostics + conv_diags + remapped)
        inferred = dres.theorem.conclusion
        if normalize_prop(inferred) != normalize_prop(stmt.conclusion):
            last_span = dres.theorem.steps[-1].span if dres.theorem.steps else None
            anchor = (
                _shift_span(last_span, env.body_line_base, self.filename)
                if last_span is not None
                else SourceSpan(file=self.filename, line=1, col=1, end_line=1, end_col=2, frontend="tex")
            )
            mismatch = Diagnostic(
                code="TEX_PROOF_GOAL_MISMATCH",
                severity=DiagnosticSeverity.ERROR,
                message=(
                    f"The proof establishes `{format_prop(inferred)}` but the theorem statement "
                    f"concludes `{format_prop(stmt.conclusion)}`."
                ),
                span=anchor,
                repair_hint=(
                    "Make the final proof step (or the single `Goal:` restatement) establish "
                    "exactly the stated conclusion."
                ),
            )
            return TexParseResult(None, stmt_res.diagnostics + conv_diags + [mismatch])
        steps = tuple(_remap_step_spans(dres.theorem.steps, env.body_line_base, self.filename))
        merged = TheoremAST(
            name=stmt.name,
            binders=stmt.binders,
            assumptions=stmt.assumptions,
            conclusion=stmt.conclusion,
            steps=steps,
            frontend="tex",
            source_text=self.source,
            span=stmt.span,
        )
        return TexParseResult(
            merged,
            stmt_res.diagnostics + conv_diags,
            tokens=[],
            statement_body=stmt_res.statement_body,
        )

    def _parse_proof_document(self, env: _TexProofEnv) -> TexParseResult:
        """Parse a `proof`-environment-only source as a complete discourse document.

        The converted body must itself be controlled mathematical discourse
        (optional `Theorem` name line, `Let`, `Assume`, `Goal`, proof steps,
        `QED.`).  Without a `Theorem` line the frontend default name is used.
        Diagnostics and proof-step spans are mapped back onto the original
        TeX source lines.
        """
        disc_text, conv_diags = tex_proof_to_discourse(env.text, self.filename, env.body_line_base)
        if conv_diags:
            return TexParseResult(None, conv_diags)
        dres = parse_discourse(disc_text, self.filename)
        if dres.theorem is None:
            remapped = [_remap_diag(d, env.body_line_base, self.filename) for d in dres.diagnostics]
            return TexParseResult(None, conv_diags + remapped)
        thm = dres.theorem
        name = thm.name
        if _TEX_THM_DECL_RE.search(disc_text) is None:
            name = self.default_name
        steps = tuple(_remap_step_spans(thm.steps, env.body_line_base, self.filename))
        merged = TheoremAST(
            name=name,
            binders=thm.binders,
            assumptions=thm.assumptions,
            conclusion=thm.conclusion,
            steps=steps,
            frontend="tex",
            source_text=self.source,
            span=SourceSpan(file=self.filename, line=1, col=1, frontend="tex"),
        )
        return TexParseResult(merged, [], tokens=[], statement_body=disc_text)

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
        if t.kind == "SYM" and t.value == "|":
            if getattr(self, "_in_abs_bar", False):
                raise TexParseError(
                    "AMBIGUOUS_TEX",
                    "Nested or ambiguous vertical-bar `|...|` absolute value; use `\\lvert ... \\rvert` or `\\operatorname{abs}(...)`.",
                    t.line,
                    t.col,
                )
            self._advance()
            if self._peek().kind == "SYM" and self._peek().value == "|":
                raise TexParseError("AMBIGUOUS_TEX", "Empty `||` vertical-bar expression is invalid.", t.line, t.col)
            self._in_abs_bar = True
            try:
                inner = self._parse_expr()
            finally:
                self._in_abs_bar = False
            self._expect("SYM", "|")
            if self._peek().kind == "SYM" and self._peek().value == "|":
                raise TexParseError("AMBIGUOUS_TEX", "Adjacent vertical bars `|...||...|` without an operator are ambiguous.", t.line, t.col)
            return CallExpr("abs", (inner,), span=self._span_at(t))
        if t.kind == "CMD":
            if t.value == "\\lvert":
                self._advance()
                if self._peek().kind == "CMD" and self._peek().value == "\\rvert":
                    raise TexParseError("AMBIGUOUS_TEX", "Empty `\\lvert \\rvert` absolute value is invalid.", t.line, t.col)
                inner = self._parse_expr()
                self._expect("CMD", "\\rvert")
                return CallExpr("abs", (inner,), span=self._span_at(t))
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
