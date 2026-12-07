"""MORPH Round 5 Exposition, Compression, PRISM Audit, Document Generation & Synchronization."""

from .exposition_metrics import (
    HumanExpositionMetrics,
    PRISMExpositionAudit,
    audit_exposition_prism,
)
from .proof_compression import CompressionResult, compress_derivation
from .tex_emitter import emit_exposition_tex
from .markdown_emitter import emit_exposition_markdown

__all__ = [
    "CompressionResult",
    "compress_derivation",
    "HumanExpositionMetrics",
    "PRISMExpositionAudit",
    "audit_exposition_prism",
    "emit_exposition_tex",
    "emit_exposition_markdown",
]
