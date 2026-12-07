"""Noncommutative Lambek Categorial Grammar & Chart Parser for Mathematical Discourse.

Mirrors the formal Lean 4 calculus in `src/lean/MorphLambek.lean`:
- Atomic categories: Term, Prop, Binder, Hyp, ThmRef, Step, Block, TypeName, Role, Marker
- Directional slashes: `LDiv(A, B)` = `A \\ B` (seeks A on the left), `RDiv(A, B)` = `A / B` (seeks B on the right)
- Noncommutative product: `LProd(A, B)` = `A ⊗ B`

Unlike regex-only pattern matching, this module implements an actual CKY-style
type-logical chart parser using:
- Forward Application (`A / B, B => A`)
- Backward Application (`A, A \\ B => B`)
- Forward Composition (`A / B, B / C => A / C`)
- Backward Composition (`A \\ B, B \\ C => A \\ C`)

Every parse produces an explicit `LambekDerivation` tree pairing syntactic proof rules
with typed compositional semantic actions. If multiple distinct semantic derivations exist
for the same sentence, the parser reports explicit syntactic ambiguity rather than guessing.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any, Callable


# ---------------------------------------------------------------------------
# 1. Lambek Grammatical Categories
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LCat:
    """Base class for noncommutative Lambek categories."""

    def render(self) -> str:
        raise NotImplementedError


@dataclass(frozen=True)
class LAtom(LCat):
    name: str  # "Term" | "Prop" | "Binder" | "Hyp" | "ThmRef" | "Step" | "Block" | "TypeName" | "VarList" | "Anaphor"

    def render(self) -> str:
        return self.name


@dataclass(frozen=True)
class RDiv(LCat):
    """Right-seeking slash `A / B`: consumes `B` on the right to produce `A`."""

    result: LCat
    arg: LCat

    def render(self) -> str:
        return f"({self.result.render()} / {self.arg.render()})"


@dataclass(frozen=True)
class LDiv(LCat):
    """Left-seeking slash `A \\ B`: consumes `A` on the left to produce `B`."""

    arg: LCat
    result: LCat

    def render(self) -> str:
        return f"({self.arg.render()} \\ {self.result.render()})"


@dataclass(frozen=True)
class LProd(LCat):
    """Noncommutative tensor product `A ⊗ B`."""

    left: LCat
    right: LCat

    def render(self) -> str:
        return f"({self.left.render()} ⊗ {self.right.render()})"


# Standard atomic categories aligned with `MorphLambek.lean`
CAT_TERM = LAtom("Term")
CAT_PROP = LAtom("Prop")
CAT_BINDER = LAtom("Binder")
CAT_VARLIST = LAtom("VarList")
CAT_TYPENAME = LAtom("TypeName")
CAT_HYP = LAtom("Hyp")
CAT_HYPLIST = LAtom("HypList")
CAT_THMREF = LAtom("ThmRef")
CAT_STEP = LAtom("Step")
CAT_BLOCK = LAtom("Block")
CAT_ANAPHOR = LAtom("Anaphor")
CAT_LABEL = LAtom("Label")


# ---------------------------------------------------------------------------
# 2. Lexicon & Derivation Trees
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LexToken:
    """Typed lexical token produced by mathematical discourse segmentation."""

    surface: str
    categories: tuple[tuple[LCat, Any], ...]  # list of (LCat, semantic_value_or_combinator)


@dataclass(frozen=True)
class LexEntry:
    """Lexicon entry mapping a lexical surface token to a Lambek category & semantic action."""

    surface: str
    category: LCat
    sem: Any


@dataclass(frozen=True)
class LambekDerivation:
    """Proof-relevant Lambek derivation tree with compositional semantic evaluation."""

    category: LCat
    rule: str  # "lex" | "app_rdiv" | "app_ldiv" | "comp_rdiv" | "comp_ldiv"
    sem_value: Any
    span_tokens: tuple[str, ...]
    left: LambekDerivation | None = None
    right: LambekDerivation | None = None

    def semantic_fingerprint(self) -> str:
        val = self.sem_value
        if callable(val):
            return f"<fn:{self.category.render()}>"
        return repr(val)

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {
            "category": self.category.render(),
            "rule": self.rule,
            "tokens": list(self.span_tokens),
            "semantic_kind": (
                self.sem_value.get("kind")
                if isinstance(self.sem_value, dict)
                else ("callable" if callable(self.sem_value) else type(self.sem_value).__name__)
            ),
        }
        if self.left is not None:
            d["left"] = self.left.to_dict()
        if self.right is not None:
            d["right"] = self.right.to_dict()
        return d


@dataclass
class LambekParseResult:
    """Result of Lambek categorial parsing for a single discourse sentence."""

    sentence: str
    tokens: list[str]
    derivations: list[LambekDerivation] = field(default_factory=list)
    ambiguous: bool = False
    error: str | None = None

    @property
    def ok(self) -> bool:
        return len(self.derivations) > 0 and self.error is None

    @property
    def best(self) -> LambekDerivation | None:
        return self.derivations[0] if self.derivations else None

    def to_dict(self) -> dict[str, Any]:
        return {
            "sentence": self.sentence,
            "tokens": self.tokens,
            "num_derivations": len(self.derivations),
            "ambiguous": self.ambiguous,
            "error": self.error,
            "derivations": [d.to_dict() for d in self.derivations],
        }


# ---------------------------------------------------------------------------
# 3. CKY-Style Noncommutative Lambek Chart Parser
# ---------------------------------------------------------------------------


class LambekChartParser:
    """Exact noncommutative Lambek chart parser supporting directional slashes and composition.

    Inference rules:
      - `app_rdiv`:  (A / B) , B       => A       sem: f(b)
      - `app_ldiv`:  A       , (A \\ B) => B       sem: f(a)
      - `comp_rdiv`: (A / B) , (B / C) => (A / C) sem: λc. f(g(c))
      - `comp_ldiv`: (A \\ B), (B \\ C) => (A \\ C) sem: λa. g(f(a))
    """

    def parse_tokens(
        self,
        tokens: list[LexToken],
        target_categories: tuple[LCat, ...] = (CAT_STEP, CAT_BLOCK, CAT_BINDER, CAT_HYP, CAT_PROP),
        max_derivations_per_cell: int = 8,
    ) -> list[LambekDerivation]:
        n = len(tokens)
        if n == 0:
            return []

        # chart[i][j] holds derivations spanning tokens[i:j]
        chart: list[list[list[LambekDerivation]]] = [[[] for _ in range(n + 1)] for _ in range(n)]

        for i, tok in enumerate(tokens):
            seen: set[tuple[LCat, str]] = set()
            for cat, sem in tok.categories:
                deriv = LambekDerivation(
                    category=cat,
                    rule="lex",
                    sem_value=sem,
                    span_tokens=(tok.surface,),
                )
                key = (cat, deriv.semantic_fingerprint())
                if key not in seen:
                    seen.add(key)
                    chart[i][i + 1].append(deriv)

        for length in range(2, n + 1):
            for i in range(0, n - length + 1):
                j = i + length
                cell: list[LambekDerivation] = []
                seen_cell: set[tuple[LCat, str]] = set()

                for k in range(i + 1, j):
                    left_list = chart[i][k]
                    right_list = chart[k][j]
                    if not left_list or not right_list:
                        continue
                    for ld in left_list:
                        for rd in right_list:
                            for cand in self._combine(ld, rd):
                                key = (cand.category, cand.semantic_fingerprint())
                                if key not in seen_cell and len(cell) < max_derivations_per_cell:
                                    seen_cell.add(key)
                                    cell.append(cand)
                chart[i][j] = cell

        return [d for d in chart[0][n] if d.category in target_categories]

    def _combine(self, left: LambekDerivation, right: LambekDerivation) -> list[LambekDerivation]:
        results: list[LambekDerivation] = []
        span = left.span_tokens + right.span_tokens

        # Forward Application: (A / B) , B => A
        if isinstance(left.category, RDiv) and left.category.arg == right.category:
            if callable(left.sem_value):
                results.append(
                    LambekDerivation(
                        category=left.category.result,
                        rule="app_rdiv",
                        sem_value=left.sem_value(right.sem_value),
                        span_tokens=span,
                        left=left,
                        right=right,
                    )
                )

        # Backward Application: A , (A \ B) => B
        if isinstance(right.category, LDiv) and right.category.arg == left.category:
            if callable(right.sem_value):
                results.append(
                    LambekDerivation(
                        category=right.category.result,
                        rule="app_ldiv",
                        sem_value=right.sem_value(left.sem_value),
                        span_tokens=span,
                        left=left,
                        right=right,
                    )
                )

        # Forward Composition: (A / B) , (B / C) => (A / C)
        if (
            isinstance(left.category, RDiv)
            and isinstance(right.category, RDiv)
            and left.category.arg == right.category.result
            and callable(left.sem_value)
            and callable(right.sem_value)
        ):
            f = left.sem_value
            g = right.sem_value
            results.append(
                LambekDerivation(
                    category=RDiv(left.category.result, right.category.arg),
                    rule="comp_rdiv",
                    sem_value=lambda x, _f=f, _g=g: _f(_g(x)),
                    span_tokens=span,
                    left=left,
                    right=right,
                )
            )

        # Backward Composition: (A \ B) , (B \ C) => (A \ C)
        if (
            isinstance(left.category, LDiv)
            and isinstance(right.category, LDiv)
            and left.category.result == right.category.arg
            and callable(left.sem_value)
            and callable(right.sem_value)
        ):
            f = left.sem_value
            g = right.sem_value
            results.append(
                LambekDerivation(
                    category=LDiv(left.category.arg, right.category.result),
                    rule="comp_ldiv",
                    sem_value=lambda x, _f=f, _g=g: _g(_f(x)),
                    span_tokens=span,
                    left=left,
                    right=right,
                )
            )

        return results


# ---------------------------------------------------------------------------
# 4. Mathematical Discourse Lexicon & Tokenizer
# ---------------------------------------------------------------------------

_TYPE_ALIASES: dict[str, str] = {
    "real": "Real",
    "real number": "Real",
    "real numbers": "Real",
    "an arbitrary real number": "Real",
    "arbitrary real number": "Real",
    "arbitrary real numbers": "Real",
    "integer": "Int",
    "integers": "Int",
    "an integer": "Int",
    "an arbitrary integer": "Int",
    "arbitrary integer": "Int",
    "arbitrary integers": "Int",
    "int": "Int",
    "nat": "Nat",
    "natural": "Nat",
    "natural number": "Nat",
    "natural numbers": "Nat",
    "a natural number": "Nat",
    "an arbitrary natural number": "Nat",
    "rational": "Rat",
    "rational number": "Rat",
    "rational numbers": "Rat",
    "a rational number": "Rat",
    "rat": "Rat",
    "bool": "Bool",
    "boolean": "Bool",
    "prop": "Prop",
    "proposition": "Prop",
    "hilbert": "Hilbert",
    "hilbert space": "Hilbert",
    "a hilbert space": "Hilbert",
}

_ANAPHOR_PHRASES = (
    "the preceding inequality",
    "the previous inequality",
    "the previous assumption",
    "the preceding assumption",
    "the preceding lemma",
    "the previous lemma",
    "the preceding result",
    "the previous result",
    "the above decomposition",
    "the above identity",
    "the above inequality",
    "the same argument",
    "this operator",
    "this function",
    "this matrix",
    "this variable",
    "the complementary case",
    "in the second case",
)


def _normalize_type_phrase(phrase: str) -> str:
    low = re.sub(r"\s+", " ", phrase.strip().rstrip(".")).lower()
    if low in _TYPE_ALIASES:
        return _TYPE_ALIASES[low]
    return phrase.strip().rstrip(".")


def _segment_discourse_sentence(sentence: str) -> list[LexToken]:
    """Segment a controlled or semi-natural mathematical discourse sentence into Lambek-typed tokens.

    Assigns exact noncommutative Lambek categories (`RDiv`/`LDiv`/`LAtom`) so that
    `LambekChartParser` constructs a genuine grammatical proof tree rather than
    monolithic ad-hoc regex extraction.
    """
    s = sentence.strip()
    s_no_dot = s[:-1].strip() if s.endswith(".") else s

    # QED
    if s_no_dot.lower() == "qed":
        return [LexToken("QED", ((CAT_STEP, {"kind": "qed"}),))]

    # Theorem <name>:
    m = re.match(r"^Theorem\s+([A-Za-z_][A-Za-z0-9_]*)\s*:?$", s_no_dot)
    if m:
        return [
            LexToken("Theorem", ((RDiv(CAT_STEP, CAT_LABEL), lambda lbl: {"kind": "theorem", "name": lbl}),)),
            LexToken(m.group(1), ((CAT_LABEL, m.group(1)),)),
        ]

    # Binder introduction:
    #   "Let x, y in Real"
    #   "Let x, y : Real"
    #   "Let x be an arbitrary real number"
    #   "Let x, y be real numbers"
    m = re.match(r"^Let\s+(.+?)\s+(be|in|:)\s+(.+)$", s_no_dot, re.IGNORECASE)
    if m:
        vars_raw, copula, ty_raw = m.group(1).strip(), m.group(2).strip(), m.group(3).strip()
        # Distinguish "Let x = expr" from "Let x in/be Type"
        if "=" not in vars_raw:
            var_list = [v.strip() for v in re.split(r",|\band\b", vars_raw) if v.strip()]
            ty_norm = _normalize_type_phrase(ty_raw)
            return [
                LexToken(
                    "Let",
                    ((RDiv(CAT_BINDER, LProd(CAT_VARLIST, CAT_TYPENAME)), lambda vt: {"kind": "let_binders", "vars": vt[0], "type": vt[1]}),
                     (RDiv(CAT_BINDER, CAT_VARLIST), lambda vs: {"kind": "let_binders_partial", "vars": vs})),
                ),
                LexToken(vars_raw, ((CAT_VARLIST, var_list),)),
                LexToken(
                    copula,
                    ((RDiv(LDiv(CAT_BINDER, CAT_BINDER), CAT_TYPENAME), lambda ty: (lambda prev: {"kind": "let_binders", "vars": prev["vars"], "type": ty})),),
                ),
                LexToken(ty_raw, ((CAT_TYPENAME, ty_norm),)),
            ]

    # Local value definition: "Let d = expr" / "Define d = expr"
    m = re.match(r"^(?:Let|Define)\s+([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.+)$", s_no_dot, re.IGNORECASE)
    if m:
        vname, expr_txt = m.group(1).strip(), m.group(2).strip()
        return [
            LexToken("Define", ((RDiv(RDiv(CAT_STEP, CAT_TERM), CAT_LABEL), lambda lbl: (lambda ex: {"kind": "let_val", "var": lbl, "expr": ex})),)),
            LexToken(vname, ((CAT_LABEL, vname),)),
            LexToken(expr_txt, ((CAT_TERM, expr_txt),)),
        ]

    # Without loss of generality, assume ...
    m = re.match(r"^Without\s+loss\s+of\s+generality,?\s+(?:assume\s+)?(?:([A-Za-z_][A-Za-z0-9_]*)\s*:\s*)?(.+)$", s_no_dot, re.IGNORECASE)
    if m:
        lbl = m.group(1)
        prop_txt = m.group(2).strip()
        return [
            LexToken(
                "WLOG",
                ((RDiv(CAT_STEP, CAT_PROP), lambda p: {"kind": "wlog", "name": lbl, "prop": p}),),
            ),
            LexToken(prop_txt, ((CAT_PROP, prop_txt),)),
        ]

    # Passing to the limit, ...
    m = re.match(r"^Passing\s+to\s+the\s+limit,?\s+(?:we\s+(?:obtain|conclude|get)\s+(?:that\s+)?)?(?:([A-Za-z_][A-Za-z0-9_]*)\s*:\s*)?(.+)$", s_no_dot, re.IGNORECASE)
    if m:
        lbl = m.group(1)
        prop_txt = m.group(2).strip()
        return [
            LexToken(
                "Passing_to_limit",
                ((RDiv(CAT_STEP, CAT_PROP), lambda p: {"kind": "limit_passage", "name": lbl, "prop": p}),),
            ),
            LexToken(prop_txt, ((CAT_PROP, prop_txt),)),
        ]

    # For sufficiently large <n>, <prop>
    m = re.match(r"^For\s+sufficiently\s+large\s+([A-Za-z_][A-Za-z0-9_]*),?\s+(?:we\s+have\s+)?(.+)$", s_no_dot, re.IGNORECASE)
    if m:
        var_name, prop_txt = m.group(1).strip(), m.group(2).strip()
        return [
            LexToken(
                "For_sufficiently_large",
                ((RDiv(RDiv(CAT_STEP, CAT_PROP), CAT_LABEL), lambda v: (lambda p: {"kind": "eventually", "var": v, "prop": p})),),
            ),
            LexToken(var_name, ((CAT_LABEL, var_name),)),
            LexToken(prop_txt, ((CAT_PROP, prop_txt),)),
        ]

    # Assume / Suppose (that) [h:] <prop>
    m = re.match(r"^(?:Assume|Suppose(?:\s+that)?)\s+(?:([A-Za-z_][A-Za-z0-9_]*)\s*:\s*)?(.+)$", s_no_dot, re.IGNORECASE)
    if m:
        lbl, prop_txt = m.group(1), m.group(2).strip()
        return [
            LexToken(
                "Assume",
                ((RDiv(CAT_HYP, CAT_PROP), lambda p: {"kind": "assume", "name": lbl, "prop": p}),),
            ),
            LexToken(prop_txt, ((CAT_PROP, prop_txt),)),
        ]

    # Goal / Prove (that) / We want to prove (that)
    m = re.match(r"^(?:Goal\s*:|Prove\s*:|Prove\s+that|We\s+(?:want\s+to\s+|must\s+)?prove\s+(?:that\s+)?)\s*(.+)$", s_no_dot, re.IGNORECASE)
    if m:
        prop_txt = m.group(1).strip()
        return [
            LexToken("Goal", ((RDiv(CAT_STEP, CAT_PROP), lambda p: {"kind": "goal", "prop": p}),)),
            LexToken(prop_txt, ((CAT_PROP, prop_txt),)),
        ]

    # Consider two cases: <cond>
    m = re.match(r"^Consider\s+two\s+cases\s*:\s*(.+)$", s_no_dot, re.IGNORECASE)
    if m:
        cond_txt = m.group(1).strip()
        return [
            LexToken("Consider_cases", ((RDiv(CAT_BLOCK, CAT_PROP), lambda c: {"kind": "cases_start", "cond": c}),)),
            LexToken(cond_txt, ((CAT_PROP, cond_txt),)),
        ]

    # Case 1 (h): ... / Case 2 (h): ... / In the second case, ... / Consider the complementary case: ...
    m = re.match(r"^Case\s+([12])(?:\s*\(([A-Za-z_][A-Za-z0-9_]*)\))?\s*:(.*)$", s_no_dot, re.IGNORECASE)
    if m:
        idx, hname, rest = m.group(1), m.group(2), m.group(3).strip()
        return [
            LexToken(
                f"Case_{idx}",
                ((CAT_BLOCK, {"kind": "case_branch", "branch": int(idx), "hyp_name": hname, "inline_prop": rest or None}),),
            )
        ]

    m = re.match(r"^(?:In\s+the\s+second\s+case|Consider\s+the\s+complementary\s+case)(?:\s*\(([A-Za-z_][A-Za-z0-9_]*)\))?[,:]?\s*(.*)$", s_no_dot, re.IGNORECASE)
    if m:
        hname, rest = m.group(1), m.group(2).strip()
        return [
            LexToken(
                "Complementary_case",
                ((CAT_BLOCK, {"kind": "case_branch", "branch": 2, "hyp_name": hname, "inline_prop": rest or None, "anaphor": "the complementary case"}),),
            )
        ]

    # By induction on <n>:
    m = re.match(r"^By\s+induction\s+on\s+([A-Za-z_][A-Za-z0-9_]*)\s*:?$", s_no_dot, re.IGNORECASE)
    if m:
        vname = m.group(1)
        return [
            LexToken("By_induction", ((RDiv(CAT_BLOCK, CAT_LABEL), lambda v: {"kind": "induction_start", "var": v}),)),
            LexToken(vname, ((CAT_LABEL, vname),)),
        ]

    m = re.match(r"^Base\s+case\s*:(.*)$", s_no_dot, re.IGNORECASE)
    if m:
        return [LexToken("Base_case", ((CAT_BLOCK, {"kind": "ind_base", "inline_prop": m.group(1).strip() or None}),))]

    m = re.match(
        r"^Inductive\s+step(?:\s*\(([A-Za-z_][A-Za-z0-9_]*)\s*,\s*([A-Za-z_][A-Za-z0-9_]*)\))?\s*:(.*)$",
        s_no_dot,
        re.IGNORECASE,
    )
    if m:
        return [
            LexToken(
                "Inductive_step",
                ((CAT_BLOCK, {"kind": "ind_step", "ind_var": m.group(1) or "k", "ih_name": m.group(2) or "ih", "inline_prop": m.group(3).strip() or None}),),
            )
        ]

    # Anaphoric inference sentences:
    #   "By the preceding inequality, h: <prop>"
    #   "From the previous assumption, we obtain <prop>"
    #   "Applying the preceding lemma, <prop>"
    #   "By the same argument, h: <prop>"
    #   "By the above decomposition, <prop>"
    anaphor_alt = "|".join(re.escape(p) for p in _ANAPHOR_PHRASES)
    m = re.match(
        rf"^(?:By|From|Applying|Using|Since)\s+({anaphor_alt}),?\s+(?:we\s+(?:obtain|conclude|have|deduce|get)\s+(?:that\s+)?)?(?:([A-Za-z_][A-Za-z0-9_]*)\s*:\s*)?(.+)$",
        s_no_dot,
        re.IGNORECASE,
    )
    if m:
        anaph_phrase = m.group(1).lower()
        lbl = m.group(2)
        prop_txt = m.group(3).strip()
        return [
            LexToken(
                "By_anaphor",
                ((RDiv(RDiv(CAT_STEP, CAT_PROP), CAT_ANAPHOR), lambda a: (lambda p: {"kind": "anaphor_step", "anaphor": a, "name": lbl, "prop": p})),),
            ),
            LexToken(anaph_phrase, ((CAT_ANAPHOR, anaph_phrase),)),
            LexToken(prop_txt, ((CAT_PROP, prop_txt),)),
        ]

    # By theorem <name>(<args>), <h>: <prop>
    m = re.match(
        r"^By\s+theorem\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(([^)]*)\)\s*,\s*(?:([A-Za-z_][A-Za-z0-9_]*)\s*:\s*)?(.+)$",
        s_no_dot,
        re.IGNORECASE,
    )
    if m:
        thm_ref = m.group(1).strip()
        args = [a.strip() for a in m.group(2).split(",") if a.strip()]
        lbl = m.group(3)
        prop_txt = m.group(4).strip()
        return [
            LexToken(
                "By_theorem",
                ((RDiv(RDiv(CAT_STEP, CAT_PROP), CAT_THMREF), lambda tr: (lambda p: {"kind": "theorem_step", "theorem_ref": tr["name"], "args": tr["args"], "name": lbl, "prop": p})),),
            ),
            LexToken(f"{thm_ref}({m.group(2)})", ((CAT_THMREF, {"name": thm_ref, "args": args}),)),
            LexToken(prop_txt, ((CAT_PROP, prop_txt),)),
        ]

    # Have <h>: <prop>   (explicit local assertion; mirrors the forward discourse frontend)
    m = re.match(r"^Have\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+)$", s_no_dot, re.IGNORECASE)
    if m:
        lbl = m.group(1).strip()
        prop_txt = m.group(2).strip()
        return [
            LexToken("Have", ((RDiv(CAT_STEP, CAT_PROP), lambda p: {"kind": "have_step", "name": lbl, "prop": p}),)),
            LexToken(prop_txt, ((CAT_PROP, prop_txt),)),
        ]

    # Since h1, h2, h3: <prop>   (or "Since h1, h2, we have <prop>")
    m = re.match(r"^Since\s+(.+?)\s*,\s*([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+)$", s_no_dot, re.IGNORECASE)
    if m:
        deps = [d.strip() for d in m.group(1).split(",") if d.strip()]
        lbl = m.group(2).strip()
        prop_txt = m.group(3).strip()
        return [
            LexToken(
                "Since",
                ((RDiv(RDiv(CAT_STEP, CAT_PROP), CAT_HYPLIST), lambda ds: (lambda p: {"kind": "since_step", "deps": ds, "name": lbl, "prop": p})),),
            ),
            LexToken(m.group(1), ((CAT_HYPLIST, deps),)),
            LexToken(prop_txt, ((CAT_PROP, prop_txt),)),
        ]

    # Contradiction from h1, h2
    m = re.match(r"^Contradiction\s+from\s+(.+)$", s_no_dot, re.IGNORECASE)
    if m:
        deps = [d.strip() for d in m.group(1).split(",") if d.strip()]
        return [
            LexToken("Contradiction", ((RDiv(CAT_STEP, CAT_HYPLIST), lambda ds: {"kind": "contradiction", "deps": ds}),)),
            LexToken(m.group(1), ((CAT_HYPLIST, deps),)),
        ]

    # Certify [h:] <prop>
    m = re.match(r"^Certify\s+(?:([A-Za-z_][A-Za-z0-9_]*)\s*:\s*)?(.+)$", s_no_dot, re.IGNORECASE)
    if m:
        lbl, prop_txt = m.group(1), m.group(2).strip()
        return [
            LexToken("Certify", ((RDiv(CAT_STEP, CAT_PROP), lambda p: {"kind": "certify", "name": lbl, "prop": p}),)),
            LexToken(prop_txt, ((CAT_PROP, prop_txt),)),
        ]

    # Therefore / Hence / Thus / Conclude [h:] <prop>
    m = re.match(r"^(?:Therefore|Hence|Thus|Conclude(?:\s+that)?)\s*,?\s*(?:([A-Za-z_][A-Za-z0-9_]*)\s*:\s*)?(.+)$", s_no_dot, re.IGNORECASE)
    if m:
        lbl, prop_txt = m.group(1), m.group(2).strip()
        return [
            LexToken("Therefore", ((RDiv(CAT_STEP, CAT_PROP), lambda p: {"kind": "therefore", "name": lbl, "prop": p}),)),
            LexToken(prop_txt, ((CAT_PROP, prop_txt),)),
        ]

    # Ambiguous attachment demonstration: "<prop1> and <prop2> implies <prop3>" without parentheses
    if re.search(r"\band\b.+\bimplies\b|\bor\b.+\band\b", s_no_dot, re.IGNORECASE) and "(" not in s_no_dot:
        # Provide two genuine Lambek categorial readings to surface syntactic ambiguity
        parts = re.split(r"\s+(and|or|implies)\s+", s_no_dot, flags=re.IGNORECASE)
        if len(parts) == 5:
            p1, c1, p2, c2, p3 = parts
            # Binary infix connective has category (Prop \ Prop) / Prop
            def mk_conn(op: str) -> Callable[[Any], Callable[[Any], Any]]:
                return lambda rhs: (lambda lhs: {"kind": "binary_prop", "op": op.lower(), "left": lhs, "right": rhs})

            return [
                LexToken(p1, ((CAT_PROP, p1.strip()),)),
                LexToken(c1, ((RDiv(LDiv(CAT_PROP, CAT_PROP), CAT_PROP), mk_conn(c1)),)),
                LexToken(p2, ((CAT_PROP, p2.strip()),)),
                LexToken(c2, ((RDiv(LDiv(CAT_PROP, CAT_PROP), CAT_PROP), mk_conn(c2)),)),
                LexToken(p3, ((CAT_PROP, p3.strip()),)),
            ]

    return []


_SHARED_PARSER = LambekChartParser()


def parse_discourse_sentence_lambek(sentence: str) -> LambekParseResult:
    """Parse a single mathematical discourse sentence using the noncommutative Lambek chart parser."""
    tokens = _segment_discourse_sentence(sentence)
    if not tokens:
        return LambekParseResult(
            sentence=sentence,
            tokens=[],
            derivations=[],
            ambiguous=False,
            error=f"No Lambek lexical segmentation matched sentence: `{sentence}`",
        )
    derivs = _SHARED_PARSER.parse_tokens(tokens)
    if not derivs:
        return LambekParseResult(
            sentence=sentence,
            tokens=[t.surface for t in tokens],
            derivations=[],
            ambiguous=False,
            error=f"Lambek categorial derivation failed for token sequence {[t.surface for t in tokens]}",
        )
    return LambekParseResult(
        sentence=sentence,
        tokens=[t.surface for t in tokens],
        derivations=derivs,
        ambiguous=len(derivs) > 1,
        error=None,
    )
