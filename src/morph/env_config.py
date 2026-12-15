"""Backend profile configuration for `lean-core` and `lean-mathlib`.

Preserves the standalone `lean-core` profile (Lean 4.36.0 + Init/Std + MorphRuntime)
while adding `lean-mathlib` reusing a compatible existing prebuilt local Mathlib
installation without downloading or rebuilding Mathlib.
"""

from __future__ import annotations

import os
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Any


PROFILE_CORE = "lean-core"
PROFILE_MATHLIB = "lean-mathlib"

# Backwards-compatible profile aliases.
PROFILE_ALIASES = {
    "lean4-std": PROFILE_CORE,
    "core": PROFILE_CORE,
    "std": PROFILE_CORE,
    "lean-core": PROFILE_CORE,
    "mathlib": PROFILE_MATHLIB,
    "lean-mathlib": PROFILE_MATHLIB,
}


@dataclass(frozen=True)
class LeanEnvironmentInfo:
    profile: str
    workspace_dir: Path
    lean_toolchain: str
    mathlib_available: bool
    mathlib_dir: Path | None = None
    mathlib_commit: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "profile": self.profile,
            "workspace_dir": str(self.workspace_dir),
            "lean_toolchain": self.lean_toolchain,
            "mathlib_available": self.mathlib_available,
            "mathlib_dir": str(self.mathlib_dir) if self.mathlib_dir else None,
            "mathlib_commit": self.mathlib_commit,
        }


def normalize_profile_name(profile: str | None) -> str:
    if not profile:
        return PROFILE_CORE
    norm = PROFILE_ALIASES.get(profile.strip().lower())
    if norm is None:
        raise ValueError(
            f"Unknown MORPH backend profile `{profile}`. Expected `lean-core` or `lean-mathlib`."
        )
    return norm


def _read_toolchain(workspace: Path) -> str:
    tc = workspace / "lean-toolchain"
    if tc.exists():
        return tc.read_text(encoding="utf-8").strip()
    try:
        proc = subprocess.run(
            ["lean", "--version"],
            cwd=str(workspace),
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            return proc.stdout.strip().splitlines()[0]
    except Exception:
        pass
    return "unknown"


def _git_short_rev(repo_dir: Path) -> str | None:
    try:
        proc = subprocess.run(
            ["git", "-C", str(repo_dir), "rev-parse", "--short", "HEAD"],
            capture_output=True,
            text=True,
            timeout=5,
            check=False,
        )
        if proc.returncode == 0:
            return proc.stdout.strip()
    except Exception:
        pass
    return None


def _has_prebuilt_mathlib(workspace: Path) -> Path | None:
    pkg = workspace / ".lake" / "packages" / "mathlib"
    olean = pkg / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean"
    if olean.exists():
        return pkg
    tactic_olean = pkg / ".lake" / "build" / "lib" / "lean" / "Mathlib" / "Tactic.olean"
    if tactic_olean.exists():
        return pkg
    # A standalone, pinned Mathlib checkout is also a complete Lake workspace;
    # accepting it lets isolated tools reuse its own build without a consumer
    # workspace or a symlink into another project.
    direct_olean = workspace / ".lake" / "build" / "lib" / "lean" / "Mathlib.olean"
    if (workspace / "Mathlib").is_dir() and direct_olean.exists():
        return workspace
    return None


def discover_mathlib_workspace(repo_root: Path) -> tuple[Path, Path] | None:
    """Locate an existing compatible prebuilt local Mathlib workspace without downloading."""
    candidates: list[Path] = []
    env_dir = os.environ.get("MORPH_MATHLIB_DIR")
    if env_dir:
        candidates.append(Path(env_dir).expanduser().resolve())

    # 1. Check inside MORPH itself
    candidates.append(repo_root.resolve())
    candidates.append((repo_root / "mathlib-env").resolve())

    # 1b. Explicit additional workspaces (os.pathsep-separated), e.g. MORPH_WORKSPACES=/path/to/ws1:/path/to/ws2
    ws_env = os.environ.get("MORPH_WORKSPACES")
    if ws_env:
        for part in ws_env.split(os.pathsep):
            part = part.strip()
            if part:
                candidates.append(Path(part).expanduser().resolve())

    # 2. Check immediate sibling prebuilt Lean/Mathlib workspaces.
    parent = repo_root.resolve().parent
    try:
        candidates.extend(sorted(p for p in parent.iterdir() if p.is_dir()))
    except OSError:
        pass

    for cand in candidates:
        if not cand.exists() or not cand.is_dir():
            continue
        pkg = _has_prebuilt_mathlib(cand)
        if pkg is not None:
            return cand, pkg

    return None


def resolve_environment(
    repo_root: Path,
    profile: str | None = None,
) -> LeanEnvironmentInfo:
    """Resolve concrete Lean workspace, toolchain, and Mathlib metadata for `profile`."""
    prof = normalize_profile_name(profile)
    repo_root = repo_root.resolve()

    if prof == PROFILE_CORE:
        return LeanEnvironmentInfo(
            profile=PROFILE_CORE,
            workspace_dir=repo_root,
            lean_toolchain=_read_toolchain(repo_root),
            mathlib_available=False,
            mathlib_dir=None,
            mathlib_commit=None,
        )

    found = discover_mathlib_workspace(repo_root)
    if found is None:
        return LeanEnvironmentInfo(
            profile=PROFILE_MATHLIB,
            workspace_dir=repo_root,
            lean_toolchain=_read_toolchain(repo_root),
            mathlib_available=False,
            mathlib_dir=None,
            mathlib_commit=None,
        )

    ws_dir, mathlib_pkg = found
    return LeanEnvironmentInfo(
        profile=PROFILE_MATHLIB,
        workspace_dir=ws_dir,
        lean_toolchain=_read_toolchain(ws_dir),
        mathlib_available=True,
        mathlib_dir=mathlib_pkg,
        mathlib_commit=_git_short_rev(mathlib_pkg),
    )
