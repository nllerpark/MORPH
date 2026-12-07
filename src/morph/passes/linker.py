"""Environment-backed Lean / Mathlib theorem linker.

Queries the live Lean 4 environment (`Lean.Environment` + `Lean.Meta.ppExpr`)
to discover, rank, verify applicability, and cache theorem declarations without
ever fabricating declaration names or hardcoding stale Mathlib names.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from ..env_config import LeanEnvironmentInfo, PROFILE_MATHLIB


SAFE_IMPORT_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_.]*$")
SAFE_TOKEN_RE = re.compile(r"^[A-Za-z0-9_.]+$")


@dataclass(frozen=True)
class LinkedCandidate:
    lean_name: str
    signature: str
    namespace: str
    typeclasses: tuple[str, ...]
    score: float
    verified_in_env: bool = True
    import_module: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "lean_name": self.lean_name,
            "signature": self.signature,
            "namespace": self.namespace,
            "typeclasses": list(self.typeclasses),
            "score": round(self.score, 4),
            "verified_in_env": self.verified_in_env,
            "import_module": self.import_module,
        }


@dataclass
class LinkerQuery:
    """Semantic query derived from proposition structure & mathematical types."""

    concepts: tuple[str, ...]
    relation: str = ""  # "=" | "≤" | "<" | "Continuous" | "Tendsto" | ...
    namespaces: tuple[str, ...] = ()
    imports: tuple[str, ...] = ()
    required_typeclasses: tuple[str, ...] = ()
    max_results: int = 12


def _extract_typeclasses(signature: str) -> tuple[str, ...]:
    found = re.findall(r"\[[^\]]*?:\s*([A-Za-z0-9_.]+)", signature)
    # Also catch anonymous `[CommRing R]` style
    found2 = re.findall(r"\[([A-Z][A-Za-z0-9_.]+)\s", signature)
    seen: list[str] = []
    for item in found + found2:
        if item not in seen:
            seen.append(item)
    return tuple(seen)


def _namespace_of(lean_name: str) -> str:
    if "." not in lean_name:
        return ""
    return lean_name.rsplit(".", 1)[0]


def _score_candidate(
    lean_name: str,
    signature: str,
    query: LinkerQuery,
) -> float:
    score = 0.0
    low_name = lean_name.lower()
    low_sig = signature.lower()
    ns = _namespace_of(lean_name)

    # 1. Concept match in declaration name and signature
    for concept in query.concepts:
        c = concept.lower()
        if c in low_name:
            score += 3.0
        if c in low_sig:
            score += 1.5

    # 2. Namespace match
    for qns in query.namespaces:
        if ns == qns or ns.startswith(qns + ".") or lean_name.startswith(qns + "."):
            score += 2.5

    # 3. Relation / conclusion head match
    if query.relation:
        # Look at the conclusion after the last `:` or `,` or `→`
        tail = signature.split("→")[-1]
        if query.relation in tail:
            score += 2.0
        elif query.relation in signature:
            score += 0.5

    # 4. Typeclass match
    tcs = _extract_typeclasses(signature)
    for req in query.required_typeclasses:
        if any(req in tc for tc in tcs):
            score += 1.5

    # 5. Prefer cleaner, non-internal, shorter names (avoid `_aux`, `._`, `.eq_1`, `Private`)
    if "._" in lean_name or "_aux" in low_name or "private" in low_name:
        score -= 5.0
    score -= 0.02 * len(lean_name)
    return score


class EnvironmentLinker:
    """Queries the active Lean environment (`lean-core` or `lean-mathlib`) with disk caching."""

    def __init__(self, env_info: LeanEnvironmentInfo, cache_dir: Path | None = None) -> None:
        self.env_info = env_info
        self.cache_dir = cache_dir or (Path.cwd() / ".morph_cache")
        self.cache_file = self.cache_dir / "linker_cache.json"
        self._cache: dict[str, Any] = self._load_cache()

    def _env_key(self) -> str:
        return f"{self.env_info.profile}|{self.env_info.lean_toolchain}|{self.env_info.mathlib_commit or 'none'}"

    def _load_cache(self) -> dict[str, Any]:
        if self.cache_file.exists():
            try:
                return json.loads(self.cache_file.read_text(encoding="utf-8"))
            except Exception:
                return {}
        return {}

    def _save_cache(self) -> None:
        try:
            self.cache_dir.mkdir(parents=True, exist_ok=True)
            self.cache_file.write_text(json.dumps(self._cache, indent=2), encoding="utf-8")
        except Exception:
            pass

    def _validate_imports(self, imports: tuple[str, ...]) -> list[str]:
        valid: list[str] = []
        for imp in imports:
            if not SAFE_IMPORT_RE.match(imp):
                raise ValueError(f"Unsafe or invalid Lean import name: `{imp}`")
            valid.append(imp)
        return valid

    def _run_meta_script(self, script: str, timeout: int = 40) -> tuple[int, str, str]:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            cwd=str(self.env_info.workspace_dir),
            input=script,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        return proc.returncode, proc.stdout, proc.stderr

    def verify_declaration_exists(
        self,
        lean_name: str,
        imports: tuple[str, ...],
    ) -> LinkedCandidate | None:
        """Check against the live Lean environment that `lean_name` actually exists and return its real signature."""
        if not SAFE_TOKEN_RE.match(lean_name):
            return None
        clean_imports = self._validate_imports(imports)
        cache_key = hashlib.sha256(
            f"exists|{self._env_key()}|{','.join(clean_imports)}|{lean_name}".encode("utf-8")
        ).hexdigest()

        if cache_key in self._cache:
            entry = self._cache[cache_key]
            if entry is None:
                return None
            return LinkedCandidate(
                lean_name=entry["lean_name"],
                signature=entry["signature"],
                namespace=entry["namespace"],
                typeclasses=tuple(entry["typeclasses"]),
                score=float(entry.get("score", 1.0)),
                verified_in_env=True,
                import_module=entry.get("import_module", ""),
            )

        imp_lines = "\n".join(f"import {m}" for m in (["Lean"] + clean_imports))
        script = f"""{imp_lines}
open Lean Meta
#eval show MetaM Unit from do
  let env ← getEnv
  match env.find? `{lean_name} with
  | some cinfo =>
    let tyStr ← ppExpr cinfo.type
    IO.println s!"FOUND|{lean_name}|{{tyStr.pretty.replace "\\n" " "}}"
  | none =>
    IO.println "NOT_FOUND"
"""
        rc, stdout, _ = self._run_meta_script(script)
        if rc != 0:
            return None

        for line in stdout.splitlines():
            if line.startswith("FOUND|"):
                parts = line.split("|", 2)
                if len(parts) == 3:
                    sig = parts[2].strip()
                    cand = LinkedCandidate(
                        lean_name=lean_name,
                        signature=sig,
                        namespace=_namespace_of(lean_name),
                        typeclasses=_extract_typeclasses(sig),
                        score=10.0,
                        verified_in_env=True,
                        import_module=clean_imports[0] if clean_imports else "",
                    )
                    self._cache[cache_key] = cand.to_dict()
                    self._save_cache()
                    return cand

        self._cache[cache_key] = None
        self._save_cache()
        return None

    def search_candidates(self, query: LinkerQuery) -> list[LinkedCandidate]:
        """Search the live Lean environment for theorem declarations matching `query`, ranked by applicability."""
        clean_imports = self._validate_imports(query.imports)
        clean_concepts = [c for c in query.concepts if SAFE_TOKEN_RE.match(c)]
        if not clean_concepts:
            return []

        cache_payload = json.dumps(
            {
                "env": self._env_key(),
                "imports": clean_imports,
                "concepts": clean_concepts,
                "namespaces": list(query.namespaces),
                "relation": query.relation,
                "tcs": list(query.required_typeclasses),
            },
            sort_keys=True,
        )
        cache_key = hashlib.sha256(cache_payload.encode("utf-8")).hexdigest()
        if cache_key in self._cache:
            raw_list = self._cache[cache_key]
            return [
                LinkedCandidate(
                    lean_name=item["lean_name"],
                    signature=item["signature"],
                    namespace=item["namespace"],
                    typeclasses=tuple(item["typeclasses"]),
                    score=float(item["score"]),
                    verified_in_env=True,
                    import_module=item.get("import_module", ""),
                )
                for item in raw_list
            ]

        imp_lines = "\n".join(f"import {m}" for m in (["Lean"] + clean_imports))
        # Build safe substring match predicate in Lean
        checks = " && ".join(f'(hasSub low "{c.lower()}")' for c in clean_concepts[:3])
        ns_filter = ""
        if query.namespaces:
            ns_checks = " || ".join(f'(s.startsWith "{ns}")' for ns in query.namespaces)
            ns_filter = f" && ({ns_checks})"

        script = f"""{imp_lines}
open Lean Meta
def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
#eval show MetaM Unit from do
  let env ← getEnv
  let matchesArr := env.constants.fold (init := #[]) fun acc n c =>
    match c with
    | .thmInfo _ =>
      let s := n.toString
      let low := s.toLower
      if ({checks}){ns_filter} && !(hasSub s "._") && !(hasSub low "_aux") then
        acc.push (n, c)
      else acc
    | _ => acc
  let mut printed := 0
  for (n, c) in matchesArr do
    if printed < 40 then
      let tyStr ← ppExpr c.type
      IO.println s!"CAND|{{n}}|{{tyStr.pretty.replace "\\n" " "}}"
      printed := printed + 1
"""
        rc, stdout, _ = self._run_meta_script(script)
        if rc != 0:
            return []

        candidates: list[LinkedCandidate] = []
        for line in stdout.splitlines():
            if not line.startswith("CAND|"):
                continue
            parts = line.split("|", 2)
            if len(parts) != 3:
                continue
            lname = parts[1].strip()
            sig = parts[2].strip()
            sc = _score_candidate(lname, sig, query)
            candidates.append(
                LinkedCandidate(
                    lean_name=lname,
                    signature=sig,
                    namespace=_namespace_of(lname),
                    typeclasses=_extract_typeclasses(sig),
                    score=sc,
                    verified_in_env=True,
                    import_module=clean_imports[0] if clean_imports else "",
                )
            )

        candidates.sort(key=lambda c: (-c.score, c.lean_name))
        top = candidates[: query.max_results]
        self._cache[cache_key] = [c.to_dict() for c in top]
        self._save_cache()
        return top

    def check_applicability(
        self,
        candidate: LinkedCandidate,
        imports: tuple[str, ...],
        binders_lean: str,
        goal_lean: str,
        apply_args: str = "",
    ) -> bool:
        """Test in the live Lean elaborator whether `candidate` closes `goal_lean` under `binders_lean`."""
        clean_imports = self._validate_imports(imports)
        imp_lines = "\n".join(f"import {m}" for m in clean_imports)
        app = f"{candidate.lean_name} {apply_args}".strip()
        script = f"""{imp_lines}
example {binders_lean} : {goal_lean} := by
  first
  | exact {app}
  | simpa using ({app})
  | apply {candidate.lean_name}
"""
        rc, _, _ = self._run_meta_script(script, timeout=30)
        return rc == 0
