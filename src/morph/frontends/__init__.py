"""Frontends for Python, TeX, and Controlled Mathematical Discourse."""

from .discourse_frontend import parse_discourse
from .python_frontend import parse_python_proof
from .tex_frontend import parse_tex_statement

__all__ = [
    "parse_discourse",
    "parse_python_proof",
    "parse_tex_statement",
]
