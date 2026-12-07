"""Explicit Verification Status Lattice & Provenance Model for Reverse Compilation.

Strictly separates:
- Source Lean kernel verification (`LEAN_KERNEL_VERIFIED`)
- Elaborated statement extraction (`STATEMENT_EXTRACTED`)
- Independent statement semantic certification (`STATEMENT_SEMANTICALLY_CERTIFIED`)
- Proof-term extraction (`PROOF_TERM_EXTRACTED`)
- Scoped derivation reconstruction & certification (`DERIVATION_RECONSTRUCTED`, `DERIVATION_CERTIFIED`)
- Controlled discourse & exposition certification (`CONTROLLED_DISCOURSE_GENERATED`, `EXPOSITION_SEMANTICALLY_CERTIFIED`)
- Full round-trip Lean verification (`ROUND_TRIP_VERIFIED`)
- Partial/opaque/unsupported states (`PARTIAL_EXPOSITION`, `OPAQUE_THEOREM_REFERENCE`, `UNSUPPORTED`)

Never collapses source verification and exposition correctness into a single flag.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Any


class ReverseStatus(str, Enum):
    LEAN_KERNEL_VERIFIED = "LEAN_KERNEL_VERIFIED"
    STATEMENT_EXTRACTED = "STATEMENT_EXTRACTED"
    STATEMENT_SEMANTICALLY_CERTIFIED = "STATEMENT_SEMANTICALLY_CERTIFIED"
    PROOF_TERM_EXTRACTED = "PROOF_TERM_EXTRACTED"
    DERIVATION_RECONSTRUCTED = "DERIVATION_RECONSTRUCTED"
    DERIVATION_CERTIFIED = "DERIVATION_CERTIFIED"
    CONTROLLED_DISCOURSE_GENERATED = "CONTROLLED_DISCOURSE_GENERATED"
    EXPOSITION_SEMANTICALLY_CERTIFIED = "EXPOSITION_SEMANTICALLY_CERTIFIED"
    ROUND_TRIP_VERIFIED = "ROUND_TRIP_VERIFIED"
    PARTIAL_EXPOSITION = "PARTIAL_EXPOSITION"
    OPAQUE_THEOREM_REFERENCE = "OPAQUE_THEOREM_REFERENCE"
    UNSUPPORTED = "UNSUPPORTED"


class ReconstructionKind(str, Enum):
    EXACT_TRACE_RECONSTRUCTION = "EXACT_TRACE_RECONSTRUCTION"
    CERTIFIED_ALTERNATIVE_DERIVATION = "CERTIFIED_ALTERNATIVE_DERIVATION"
    VERIFIED_THEOREM_REFERENCE = "VERIFIED_THEOREM_REFERENCE"
    COMPUTATIONAL_CERTIFICATE = "COMPUTATIONAL_CERTIFICATE"
    PARTIAL_EXPLANATION = "PARTIAL_EXPLANATION"
    UNSUPPORTED = "UNSUPPORTED"


@dataclass
class ReverseTrustLedger:
    """Explicit multi-stage verification flags (no conflation of source vs exposition)."""

    lean_kernel_verified: bool = False
    clean_axioms: bool = False
    statement_extracted: bool = False
    statement_semantically_certified: bool = False
    proof_term_extracted: bool = False
    derivation_reconstructed: bool = False
    derivation_certified: bool = False
    controlled_discourse_generated: bool = False
    exposition_semantically_certified: bool = False
    round_trip_verified: bool = False
    opaque_terms: list[str] = field(default_factory=list)
    unresolved_obligations: list[str] = field(default_factory=list)

    def highest_status(self) -> ReverseStatus:
        if not self.statement_extracted:
            return ReverseStatus.UNSUPPORTED
        if self.round_trip_verified and self.exposition_semantically_certified:
            return ReverseStatus.ROUND_TRIP_VERIFIED
        if self.exposition_semantically_certified:
            return ReverseStatus.EXPOSITION_SEMANTICALLY_CERTIFIED
        if self.controlled_discourse_generated and not self.opaque_terms and not self.unresolved_obligations:
            return ReverseStatus.CONTROLLED_DISCOURSE_GENERATED
        if self.derivation_certified:
            return ReverseStatus.DERIVATION_CERTIFIED
        if self.derivation_reconstructed and (self.opaque_terms or self.unresolved_obligations):
            return ReverseStatus.PARTIAL_EXPOSITION
        if self.derivation_reconstructed:
            return ReverseStatus.DERIVATION_RECONSTRUCTED
        if self.statement_semantically_certified and not self.proof_term_extracted:
            return ReverseStatus.OPAQUE_THEOREM_REFERENCE
        if self.statement_semantically_certified:
            return ReverseStatus.STATEMENT_SEMANTICALLY_CERTIFIED
        if self.opaque_terms:
            return ReverseStatus.PARTIAL_EXPOSITION
        return ReverseStatus.STATEMENT_EXTRACTED

    def to_dict(self) -> dict[str, Any]:
        return {
            "highest_status": self.highest_status().value,
            "lean_kernel_verified": self.lean_kernel_verified,
            "clean_axioms": self.clean_axioms,
            "statement_extracted": self.statement_extracted,
            "statement_semantically_certified": self.statement_semantically_certified,
            "proof_term_extracted": self.proof_term_extracted,
            "derivation_reconstructed": self.derivation_reconstructed,
            "derivation_certified": self.derivation_certified,
            "controlled_discourse_generated": self.controlled_discourse_generated,
            "exposition_semantically_certified": self.exposition_semantically_certified,
            "round_trip_verified": self.round_trip_verified,
            "opaque_terms": list(self.opaque_terms),
            "unresolved_obligations": list(self.unresolved_obligations),
        }
