"""MORPH Round 4 Attribute Grammar & Certified Tree Transducer subsystem."""

from .attribute_constraints import (
    AttributeEvalResult,
    NodeAttributes,
    evaluate_ir_attributes,
)
from .tree_transducer import (
    DBExpr,
    DBProp,
    FrontendTransducerCertificate,
    build_frontend_transducer_certificate,
    expr_to_debruijn,
    prop_to_debruijn,
    transduce_db_expr,
    transduce_db_prop,
)

__all__ = [
    "NodeAttributes",
    "AttributeEvalResult",
    "evaluate_ir_attributes",
    "DBExpr",
    "DBProp",
    "FrontendTransducerCertificate",
    "expr_to_debruijn",
    "prop_to_debruijn",
    "transduce_db_expr",
    "transduce_db_prop",
    "build_frontend_transducer_certificate",
]
