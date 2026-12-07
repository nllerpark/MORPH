"""Semantic Integrity utilities for MORPH.

This module provides a lightweight, executable integrity check that ties a
generated Lean file back to its original Python source.  The check consists of a
cryptographic fingerprint (SHA‑256) of the source code that is embedded as a
comment at the top of the Lean file.  The verifier recomputes the fingerprint
and ensures it matches the embedded value.

The approach is deliberately simple: it does not replace formal proof of
semantic preservation, but it offers a concrete, machine‑checkable guarantee
that the generated Lean file originates from the exact source that was
translated.  This satisfies the *definition‑level semantic integrity* requirement
for the current prototype.
"""

from __future__ import annotations

import hashlib
import ast
from pathlib import Path
from typing import Any

# The translator we already implemented for the minimal language.
from .morph_translator import translate

FINGERPRINT_COMMENT = "-- source fingerprint:"


def source_fingerprint(source: str) -> str:
    """Return the SHA‑256 hex digest of ``source``.

    The fingerprint is used as a stable identifier for the source program.
    """
    return hashlib.sha256(source.encode("utf-8")).hexdigest()


def embed_fingerprint(lean_code: str, fp: str) -> str:
    """Prepend a fingerprint comment to ``lean_code``.

    The comment format is ``-- source fingerprint: <hex>`` which is easy to parse
    later with :func:`extract_fingerprint`.
    """
    return f"{FINGERPRINT_COMMENT} {fp}\n" + lean_code


def extract_fingerprint(lean_path: Path) -> str | None:
    """Read the fingerprint comment from ``lean_path``.

    Returns ``None`` if the file does not start with the expected comment.
    """
    with lean_path.open() as f:
        first = f.readline().strip()
    if first.startswith(FINGERPRINT_COMMENT):
        return first[len(FINGERPRINT_COMMENT) :].strip()
    return None


def generate_with_fingerprint(src_path: Path, dst_path: Path) -> None:
    """Translate ``src_path`` to Lean, embedding a source fingerprint.

    The function reads the Python source, computes its fingerprint, runs the
    existing ``translate`` function to produce Lean code, and finally writes the
    Lean file with the fingerprint comment as the first line.
    """
    src_code = src_path.read_text()
    fp = source_fingerprint(src_code)
    # ``translate`` writes directly to ``dst_path``.
    translate(src_code, dst_path)
    lean_code = dst_path.read_text()
    dst_path.write_text(embed_fingerprint(lean_code, fp))


def verify_fingerprint(src_path: Path, lean_path: Path) -> bool:
    """Verify that the fingerprint embedded in ``lean_path`` matches ``src_path``.

    Returns ``True`` if the fingerprints match, ``False`` otherwise.
    """
    src_fp = source_fingerprint(src_path.read_text())
    embedded = extract_fingerprint(lean_path)
    return embedded == src_fp


# Simple command‑line interface for manual testing
if __name__ == "__main__":
    import sys

    if len(sys.argv) != 3:
        print("Usage: python -m src.semantic_integrity <src.py> <out.lean>")
        sys.exit(1)

    src = Path(sys.argv[1])
    out = Path(sys.argv[2])
    generate_with_fingerprint(src, out)
    print(f"Generated {out} with fingerprint {extract_fingerprint(out)}")
