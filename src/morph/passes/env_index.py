"""Persistent environment-backed theorem index for the `lean-mathlib` profile.

: the live-resolution path used to try a small
domain-mapped candidate import set, so genuine Mathlib names reachable only
through other imports failed honestly (UNKNOWN_THEOREM). This module builds a
one-time indexed scan of the *actual* installed Lean/Mathlib environment:

    every `.thmInfo` constant  ->  (exact declaring module,
                                   conclusion relation symbol,
                                   instance-binder typeclass heads,
                                   explicit binder arity)

The scan runs once per (profile, toolchain, mathlib commit, schema version)
key and is stored gzipped under `.morph_cache/env_index/<key-hash>/`, giving
version-aware invalidation for free: any toolchain or Mathlib revision change
produces a new key and a fresh scan. Retrieval is pure Python over the loaded
index (no repeated environment loads); signature elaboration stays on-demand
in `EnvironmentLinker`.

Honesty guarantees:
- Every row is read back from the real `Lean.Environment` of the pinned
  workspace; nothing is curated, guessed, or fabricated.
- Names rejected by the safe-identifier filter are counted (`skipped`), never
  silently dropped.
- A failed or absent build returns `None`; callers fall back to the legacy
  per-query Lean scan. The index can widen resolution, never fake it.
"""

from __future__ import annotations

import gzip
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time
from contextlib import suppress
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from ..env_config import LeanEnvironmentInfo, PROFILE_MATHLIB

# v2: conclusion relation and typeclass heads use head-constant extraction.
# The v1 fold matched only bare `.const` heads, so applied heads such as
# `Eq.{1} Nat (...) (...)` yielded relation "?" everywhere.
INDEX_SCHEMA_VERSION = 2

# Index-name safety: Lean identifiers made of alphanumerics plus `'`, `_`, `.`.
# (Names with quotes/spaces/unicode are counted as skipped, never indexed.)
_SAFE_NAME_RE = re.compile(r"^[A-Za-z0-9_'.]+$")
_SAFE_PATH_RE = re.compile(r"^[A-Za-z0-9_./-]+$")

# Lean build script: import Mathlib once, fold `.thmInfo` constants, write TSV.
_LEAN_INDEX_BUILD = r"""
import Lean
import Mathlib
open Lean

def _morphSafeName (s : String) : Bool :=
  s.toList.all fun c => c.isAlphanum || c == '\'' || c == '_' || c == '.'

def _morphPeel (e : Expr) : Expr :=
  match e with
  | .forallE _ _ b _ => _morphPeel b
  | _ => e

def _morphHeadConst (e : Expr) : Option Name :=
  match e with
  | .app f _ => _morphHeadConst f
  | .const n _ => some n
  | _ => none

def _morphRel (e : Expr) : String :=
  match _morphHeadConst (_morphPeel e) with
  | some n =>
      match n with
      | ``Eq => "="
      | ``Iff => "↔"
      | ``And => "∧"
      | ``Or => "∨"
      | ``Not => "¬"
      | ``LE.le => "≤"
      | ``LT.lt => "<"
      | ``GE.ge => "≥"
      | ``GT.gt => ">"
      | _ => n.toString
  | none => "?"

def _morphTcs (e : Expr) : String :=
  let rec go (e : Expr) (acc : Array Name) : Array Name :=
    match e with
    | .forallE _ d b info =>
        let acc := if acc.size < 8 && info.isInstImplicit then
          match _morphHeadConst d with
          | some n => acc.push n
          | none => acc
        else acc
        go b acc
    | _ => acc
  String.intercalate "," ((go e #[]).toList.map Name.toString)

def _morphArity (e : Expr) : Nat :=
  let rec go (e : Expr) (acc : Nat) : Nat :=
    match e with
    | .forallE _ _ b info => go b (if info.isExplicit then acc + 1 else acc)
    | _ => acc
  go e 0

#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  let env ← importModules #[{module := `Mathlib}] {}
  let t1 ← IO.monoMsNow
  let lines := env.constants.fold (init := #[]) fun acc n c =>
    match c with
    | .thmInfo ti =>
        let nm := n.toString
        if !_morphSafeName nm then
          acc
        else
          let mod := match env.getModuleIdxFor? n with
            | some idx => env.header.moduleNames[idx.toNat]!.toString
            | none => "?"
          acc.push s!"{nm}\t{mod}\t{_morphRel ti.type}\t{_morphTcs ti.type}\t{_morphArity ti.type}"
    | _ => acc
  let t2 ← IO.monoMsNow
  let (nconst, nthm_all) := env.constants.fold (init := (0, 0)) fun (a, b) _ c =>
    match c with
    | .thmInfo _ => (a + 1, b + 1)
    | _ => (a + 1, b)
  IO.println s!"MORPH_INDEX_STATS|import_ms={t1 - t0}|fold_ms={t2 - t1}|constants={nconst}|theorems={lines.size}|skipped={nthm_all - lines.size}|modules={env.header.moduleNames.size}"
  IO.FS.writeFile "__OUT_PATH__" (String.intercalate "\n" lines.toList)
"""


@dataclass(frozen=True, slots=True)
class IndexRow:
    """One indexed theorem: exact name, declaring module, structure summary."""

    name: str
    module: str
    relation: str
    typeclasses: tuple[str, ...]
    arity: int


@dataclass(frozen=True)
class SearchHit:
    row: IndexRow
    score: float


@dataclass
class IndexMeta:
    key: str
    schema_version: int
    profile: str
    lean_toolchain: str
    mathlib_commit: str | None
    built_at_utc: str
    constants_scanned: int
    theorems_indexed: int
    rows_skipped_unsafe_name: int
    rows_malformed: int
    modules: int
    tsv_bytes: int
    gz_bytes: int
    tsv_sha256: str
    lean_import_ms: int
    structfold_ms: int
    build_wall_ms: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "key": self.key,
            "schema_version": self.schema_version,
            "profile": self.profile,
            "lean_toolchain": self.lean_toolchain,
            "mathlib_commit": self.mathlib_commit,
            "built_at_utc": self.built_at_utc,
            "constants_scanned": self.constants_scanned,
            "theorems_indexed": self.theorems_indexed,
            "rows_skipped_unsafe_name": self.rows_skipped_unsafe_name,
            "rows_malformed": self.rows_malformed,
            "modules": self.modules,
            "tsv_bytes": self.tsv_bytes,
            "gz_bytes": self.gz_bytes,
            "tsv_sha256": self.tsv_sha256,
            "lean_import_ms": self.lean_import_ms,
            "structfold_ms": self.structfold_ms,
            "build_wall_ms": self.build_wall_ms,
        }


class TheoremIndex:
    """Persistent, version-keyed theorem index over the live Lean/Mathlib environment."""

    # Process-wide cache so repeated compiler constructions share one load.
    _LOADED: dict[str, "TheoremIndex"] = {}

    def __init__(self, meta: IndexMeta, rows: dict[str, IndexRow]) -> None:
        self.meta = meta
        self._rows = rows
        self._names: list[str] = list(rows.keys())
        self._low: list[str] = [n.lower() for n in self._names]
        self._row_list: list[IndexRow] = list(rows.values())
        self.load_wall_ms: float = 0.0
        self.last_search_ms: float = 0.0
        self.n_searches: int = 0

    # ------------------------------------------------------------------ keys

    @staticmethod
    def key_for(env_info: LeanEnvironmentInfo) -> str:
        return (
            f"v{INDEX_SCHEMA_VERSION}|{env_info.profile}|{env_info.lean_toolchain}"
            f"|{env_info.mathlib_commit or 'none'}"
        )

    @staticmethod
    def dir_for(env_info: LeanEnvironmentInfo, cache_dir: Path) -> Path:
        key = TheoremIndex.key_for(env_info)
        digest = hashlib.sha256(key.encode("utf-8")).hexdigest()[:16]
        return Path(cache_dir) / "env_index" / digest

    # ------------------------------------------------------------- build/load

    @classmethod
    def get_or_build(
        cls,
        env_info: LeanEnvironmentInfo,
        cache_dir: Path,
        *,
        timeout: int = 900,
        force_rebuild: bool = False,
    ) -> "TheoremIndex | None":
        """Return the index for `env_info`, building it once if absent or stale.

        Returns `None` (never raises) when the profile is not `lean-mathlib`,
        the workspace is unavailable, or the build fails; callers must then
        fall back to the legacy per-query Lean scan.
        """
        if env_info.profile != PROFILE_MATHLIB or not env_info.mathlib_available:
            return None
        cache_key = f"{cache_dir}|{cls.key_for(env_info)}"
        if not force_rebuild and cache_key in cls._LOADED:
            return cls._LOADED[cache_key]
        idx = cls.load(env_info, cache_dir)
        if idx is None or force_rebuild:
            ok = cls._build(env_info, Path(cache_dir), timeout=timeout)
            if not ok:
                return None
            idx = cls.load(env_info, cache_dir)
            if idx is None:
                return None
        cls._LOADED[cache_key] = idx
        return idx

    @classmethod
    def load(cls, env_info: LeanEnvironmentInfo, cache_dir: Path) -> "TheoremIndex | None":
        d = cls.dir_for(env_info, Path(cache_dir))
        meta_file = d / "meta.json"
        gz_file = d / "theorems.tsv.gz"
        if not meta_file.exists() or not gz_file.exists():
            return None
        try:
            meta_raw = json.loads(meta_file.read_text(encoding="utf-8"))
            meta = IndexMeta(**meta_raw)
        except Exception:
            return None
        if meta.key != cls.key_for(env_info) or meta.schema_version != INDEX_SCHEMA_VERSION:
            return None
        t0 = time.perf_counter()
        try:
            rows: dict[str, IndexRow] = {}
            malformed = 0
            with gzip.open(gz_file, "rt", encoding="utf-8") as f:
                for line in f:
                    line = line.rstrip("\n")
                    if not line:
                        continue
                    parts = line.split("\t")
                    if len(parts) != 5:
                        malformed += 1
                        continue
                    name, module, relation, tcs, arity_s = parts
                    if not _SAFE_NAME_RE.match(name):
                        malformed += 1
                        continue
                    try:
                        arity = int(arity_s)
                    except ValueError:
                        malformed += 1
                        continue
                    rows[name] = IndexRow(
                        name=name,
                        module=sys.intern(module if module != "?" else ""),
                        relation=sys.intern(relation),
                        typeclasses=tuple(sys.intern(t) for t in tcs.split(",") if t),
                        arity=arity,
                    )
        except Exception:
            return None
        idx = cls(meta, rows)
        idx.load_wall_ms = (time.perf_counter() - t0) * 1000.0
        return idx

    @classmethod
    def _build(cls, env_info: LeanEnvironmentInfo, cache_dir: Path, *, timeout: int) -> bool:
        d = cls.dir_for(env_info, cache_dir)
        try:
            d.mkdir(parents=True, exist_ok=True)
        except Exception:
            return False
        raw = d / "theorems.tsv"
        out_path = str(raw.resolve())
        if not _SAFE_PATH_RE.match(out_path):
            return False
        script = _LEAN_INDEX_BUILD.replace("__OUT_PATH__", out_path)
        t0 = time.perf_counter()
        separate_process_group = os.name == "posix"
        try:
            with subprocess.Popen(
                ["lake", "env", "lean", "--stdin"],
                cwd=str(env_info.workspace_dir),
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                start_new_session=separate_process_group,
            ) as proc:
                try:
                    output, _ = proc.communicate(script, timeout=timeout)
                except subprocess.TimeoutExpired:
                    # Lake can leave Lean running after Lake itself exits or is killed.
                    if separate_process_group:
                        with suppress(ProcessLookupError):
                            os.killpg(proc.pid, signal.SIGKILL)
                    else:
                        proc.kill()
                    proc.communicate()
                    return False
        except Exception:
            return False
        wall_ms = int((time.perf_counter() - t0) * 1000)
        if proc.returncode != 0 or not raw.exists():
            return False
        stats: dict[str, int] = {}
        for line in output.splitlines():
            if line.startswith("MORPH_INDEX_STATS|"):
                for part in line.split("|")[1:]:
                    if "=" in part:
                        k, _, v = part.partition("=")
                        try:
                            stats[k] = int(v)
                        except ValueError:
                            pass
                break
        if "theorems" not in stats:
            return False
        tsv_bytes = raw.stat().st_size
        sha = hashlib.sha256()
        with open(raw, "rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                sha.update(chunk)
        gz_tmp = d / "theorems.tsv.gz.tmp"
        gz_file = d / "theorems.tsv.gz"
        try:
            with gzip.open(gz_tmp, "wb", compresslevel=6) as out_f, open(raw, "rb") as in_f:
                shutil.copyfileobj(in_f, out_f, length=1 << 20)
            os.replace(gz_tmp, gz_file)
        except Exception:
            return False
        finally:
            try:
                raw.unlink(missing_ok=True)
            except Exception:
                pass
        meta = IndexMeta(
            key=cls.key_for(env_info),
            schema_version=INDEX_SCHEMA_VERSION,
            profile=env_info.profile,
            lean_toolchain=env_info.lean_toolchain,
            mathlib_commit=env_info.mathlib_commit,
            built_at_utc=datetime.now(timezone.utc).isoformat(timespec="seconds"),
            constants_scanned=stats.get("constants", 0),
            theorems_indexed=stats.get("theorems", 0),
            rows_skipped_unsafe_name=stats.get("skipped", 0),
            rows_malformed=0,
            modules=stats.get("modules", 0),
            tsv_bytes=tsv_bytes,
            gz_bytes=gz_file.stat().st_size,
            tsv_sha256=sha.hexdigest(),
            lean_import_ms=stats.get("import_ms", 0),
            structfold_ms=stats.get("fold_ms", 0),
            build_wall_ms=wall_ms,
        )
        meta_tmp = d / "meta.json.tmp"
        meta_file = d / "meta.json"
        try:
            meta_tmp.write_text(json.dumps(meta.to_dict(), indent=2), encoding="utf-8")
            os.replace(meta_tmp, meta_file)
        except Exception:
            return False
        return True

    # -------------------------------------------------------------- retrieval

    def lookup(self, name: str) -> IndexRow | None:
        """Exact-name retrieval. Every returned row came from the live environment."""
        return self._rows.get(name)

    def __contains__(self, name: str) -> bool:
        return name in self._rows

    @property
    def n_rows(self) -> int:
        return len(self._rows)

    def search(
        self,
        tokens: tuple[str, ...] | list[str],
        *,
        relation: str = "",
        namespaces: tuple[str, ...] = (),
        typeclasses: tuple[str, ...] = (),
        limit: int = 64,
    ) -> list[SearchHit]:
        """Name-token retrieval across the whole indexed environment.

        Mirrors the legacy Lean-side filter semantics: all (up to 3) tokens
        must occur as case-insensitive substrings; when namespaces are given,
        names must start with one of them; `._`/`_aux` internals are excluded.
        Scoring mirrors `_score_candidate`'s name/namespace/relation/typeclass
        components (signature-dependent terms are added later by the linker
        after on-demand elaboration).
        """
        t0 = time.perf_counter()
        clean = [t for t in tokens if t]
        if not clean:
            return []
        lows = [t.lower() for t in clean]
        match_tokens = lows[:3]
        hits: list[SearchHit] = []
        for low, name, row in zip(self._low, self._names, self._row_list):
            if not all(t in low for t in match_tokens):
                continue
            if namespaces and not any(name.startswith(ns) for ns in namespaces):
                continue
            if "._" in name or "_aux" in low:
                continue
            score = 0.0
            for t in lows:
                if t in low:
                    score += 3.0
            for ns in namespaces:
                if name.startswith(ns):
                    score += 2.5
            if relation and row.relation == relation:
                score += 2.0
            for req in typeclasses:
                if any(req in tc for tc in row.typeclasses):
                    score += 1.5
            if "private" in low:
                score -= 5.0
            score -= 0.02 * len(name)
            hits.append(SearchHit(row=row, score=score))
        hits.sort(key=lambda h: (-h.score, h.row.name))
        self.n_searches += 1
        self.last_search_ms = (time.perf_counter() - t0) * 1000.0
        return hits[:limit]

    def stats(self) -> dict[str, Any]:
        return {
            "key": self.meta.key,
            "schema_version": self.meta.schema_version,
            "theorems_indexed": self.meta.theorems_indexed,
            "constants_scanned": self.meta.constants_scanned,
            "modules": self.meta.modules,
            "tsv_bytes": self.meta.tsv_bytes,
            "gz_bytes": self.meta.gz_bytes,
            "lean_import_ms": self.meta.lean_import_ms,
            "structfold_ms": self.meta.structfold_ms,
            "build_wall_ms": self.meta.build_wall_ms,
            "load_wall_ms": round(self.load_wall_ms, 1),
            "n_searches": self.n_searches,
            "last_search_ms": round(self.last_search_ms, 1),
        }
