"""MORPH Round 4 Mathematical Linguistics subsystem.

Provides:
- Noncommutative Lambek categorial grammar & chart parser (`lambek_grammar`)
- Typed Montague compositional semantics & scope-ambiguity enumerator (`compositional_semantics`)
- Multi-paragraph Discourse Representation Theory & anaphora resolution (`discourse_context`)
"""

from .compositional_semantics import (
    CompositionalSemanticsReport,
    QuantifierReading,
    SemApp,
    SemConnective,
    SemConst,
    SemLam,
    SemQuant,
    SemTerm,
    SemType,
    SemVar,
    ast_to_semterm,
    beta_reduce,
    detect_quantifier_ambiguity,
    semantic_normal_form,
    verify_compositionality,
)
from .discourse_context import (
    AnaphorResolution,
    DRSEntity,
    DRSFact,
    DRSHypothesis,
    DRSScope,
    DiscourseAnalysisReport,
    DiscourseRepresentation,
    parse_rich_discourse,
)
from .lambek_grammar import (
    LAtom,
    LCat,
    LDiv,
    LProd,
    LambekChartParser,
    LambekDerivation,
    LambekParseResult,
    LexEntry,
    RDiv,
    parse_discourse_sentence_lambek,
)

__all__ = [
    "LCat",
    "LAtom",
    "LDiv",
    "RDiv",
    "LProd",
    "LexEntry",
    "LambekDerivation",
    "LambekParseResult",
    "LambekChartParser",
    "parse_discourse_sentence_lambek",
    "SemType",
    "SemTerm",
    "SemVar",
    "SemConst",
    "SemLam",
    "SemApp",
    "SemQuant",
    "SemConnective",
    "QuantifierReading",
    "CompositionalSemanticsReport",
    "ast_to_semterm",
    "beta_reduce",
    "detect_quantifier_ambiguity",
    "semantic_normal_form",
    "verify_compositionality",
    "DRSEntity",
    "DRSHypothesis",
    "DRSFact",
    "DRSScope",
    "AnaphorResolution",
    "DiscourseRepresentation",
    "DiscourseAnalysisReport",
    "parse_rich_discourse",
]
