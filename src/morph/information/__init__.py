"""MORPH Round 4 Information Theory, Representation Complexity & Semantic Compression."""

from .metrics import (
    ProofComplexityProfile,
    compute_dependency_depth_width,
    compute_peak_live_context,
    compute_proof_complexity,
    shannon_empirical_bits,
)
from .semantic_compression import (
    COMPACT_MORPH_SPEC,
    DAGCompressionStats,
    compress_proof_dag,
    estimate_tokens,
)

__all__ = [
    "ProofComplexityProfile",
    "compute_peak_live_context",
    "compute_dependency_depth_width",
    "shannon_empirical_bits",
    "compute_proof_complexity",
    "DAGCompressionStats",
    "compress_proof_dag",
    "COMPACT_MORPH_SPEC",
    "estimate_tokens",
]
