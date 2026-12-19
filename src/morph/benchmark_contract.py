"""Machine-checkable benchmark validity contract and preflight gates.

Implements the invariants specified in `docs/BENCHMARK_VALIDITY_CONTRACT.md`.
All checks are deterministic, offline (preflight-only), and fail closed on any
leakage, scaffold asymmetry, warning noise, provenance drift, denominator drop,
false-acceptance defect, or invalid cross-suite claim.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import re
from typing import Any


REQUIRED_FENCE_ALIASES: dict[str, frozenset[str]] = {
    "direct_lean": frozenset({"", "lean", "lean4", "lean+"}),
    "morph_python": frozenset({"", "python", "py", "python3"}),
    "morph_discourse": frozenset({"", "morph", "discourse"}),
    "morph_tex": frozenset({"", "tex", "latex"}),
}

DEFAULT_WHITELISTED_PRELOADED_IMPORTS: frozenset[str] = frozenset(
    {
        "import Mathlib",
        "import Mathlib.Tactic",
        "import Mathlib.Tactic.Ring",
        "import Mathlib.Tactic.Linarith",
        "import Mathlib.Tactic.Positivity",
        "import Mathlib.Tactic.Omega",
        "import Mathlib.Tactic.NormNum",
        "import Mathlib.Tactic.FieldSimp",
        "import Mathlib.Data.Int.Basic",
        "import Mathlib.Data.Nat.Basic",
        "import Mathlib.Data.Real.Basic",
        "import Mathlib.Algebra.Ring.Basic",
        "import Mathlib.Algebra.Order.Ring.Defs",
    }
)

DEFAULT_FORBIDDEN_MORPH_TOKENS: tuple[str, ...] = (
    "Mathlib", "linarith", "nlinarith", "ring_nf", "field_simp", "omega", "grind",
    ":= by", "#print axioms", "MorphRuntime", "MorphGenerated", "MorphIndependent",
)

FORBIDDEN_LEAN_ESCAPE_RE = re.compile(
    r"\b(?:run_tac|run_elab|elab|macro|syntax|unsafe|axiom|native_decide|sorry|admit|include_str|IO|set_option)\b"
)

NON_ACTIONABLE_WARNING_MARKERS: tuple[str, ...] = (
    "LEAN_VERIFICATION_WARNING",
    "Unused tactic linter",
    "has been deprecated: please replace this import",
)


@dataclass(frozen=True)
class ContractCheckResult:
    name: str
    ok: bool
    violations: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {"name": self.name, "ok": self.ok, "violations": list(self.violations)}


def canonical_request_key(model_digest: str, request_body: dict[str, Any]) -> str:
    payload = {
        "model_digest": model_digest.removeprefix("sha256:"),
        "body": request_body,
    }
    raw = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _private_target_strings(expected_private: dict[str, Any]) -> list[str]:
    targets: list[str] = []
    for entry in expected_private.values():
        if isinstance(entry, str):
            if entry.strip():
                targets.append(entry.strip())
        elif isinstance(entry, dict):
            for key in ("proposition", "primary", "expected_type"):
                val = entry.get(key)
                if isinstance(val, str) and val.strip():
                    targets.append(val.strip())
            for v in entry.get("variants", []) or []:
                if isinstance(v, str) and v.strip():
                    targets.append(v.strip())
    return targets


def check_prompt_symmetry_and_privacy(
    prompts_by_case: dict[str, dict[str, list[dict[str, str]]]],
    expected_private: dict[str, Any],
    *,
    forbidden_morph_tokens: tuple[str, ...] = DEFAULT_FORBIDDEN_MORPH_TOKENS,
    require_identical_user_prompt: bool = False,
) -> ContractCheckResult:
    """Check privacy without rewriting frozen arm-specific instructions.

    Exact historical prompt identity is a separate continuity obligation.  The
    optional identical-text check is suitable only for a separately specified
    diagnostic; Round 7 deliberately uses different templates for each arm.
    """
    violations: list[str] = []
    private_targets = _private_target_strings(expected_private)
    if not prompts_by_case:
        violations.append("prompts_by_case must be nonempty")
    if not private_targets:
        violations.append("expected_private must contain nonempty private targets")

    for cid, arms in prompts_by_case.items():
        user_prompts: dict[str, str] = {}
        unsupported_flags: dict[str, bool] = {}
        if not arms:
            violations.append(f"{cid}: no arm prompts supplied")
        for arm, msgs in arms.items():
            if not msgs or any(
                not isinstance(m, dict) or m.get("role") not in {"system", "user", "assistant"}
                or not isinstance(m.get("content"), str) or not m["content"].strip()
                for m in msgs
            ):
                violations.append(f"{cid}/{arm}: malformed or empty messages")
                continue
            combined = "\n".join(m.get("content", "") for m in msgs)
            sys_txt = msgs[0].get("content", "") if msgs else ""
            usr_txt = msgs[-1].get("content", "") if msgs else ""
            user_prompts[arm] = usr_txt
            unsupported_flags[arm] = "UNSUPPORTED" in combined

            if "bare `by`" in sys_txt or "bare `by`" in usr_txt:
                violations.append(f"{cid}/{arm}: asymmetric bare-`by` scaffolding forbidden")
            if "Exact Lean proposition" in combined:
                violations.append(f"{cid}/{arm}: target-language `Exact Lean proposition` leakage forbidden")

            for target in private_targets:
                if target in combined:
                    violations.append(f"{cid}/{arm}: private expected Lean target leaked into prompt")
                    break

            if arm not in {"direct_lean", "assisted_lean", "A_direct_lean", "B_assisted_lean"}:
                # User prompt must NEVER contain any Lean tactic/library token on any MORPH arm
                for tok in forbidden_morph_tokens:
                    if tok in usr_txt:
                        violations.append(f"{cid}/{arm}: forbidden Lean token {tok!r} in MORPH user prompt")
                # System prompt: morph_python's frozen spec ONLY allows literal `by="omega"` / `by="grind"`
                # API documentation; bare `omega`/`grind` (e.g. tactic hints) remain strictly forbidden.
                scrubbed_sys = (
                    sys_txt.replace('by="omega"', "").replace('by="grind"', "")
                    if arm in {"morph_python", "C_morph_python"}
                    else sys_txt
                )
                for tok in forbidden_morph_tokens:
                    if tok in scrubbed_sys:
                        violations.append(f"{cid}/{arm}: forbidden Lean token {tok!r} in MORPH system prompt")

        if require_identical_user_prompt and len(set(user_prompts.values())) > 1:
            violations.append(f"{cid}: user prompt differs across arms {sorted(user_prompts.keys())}")
        if len(set(unsupported_flags.values())) > 1:
            violations.append(f"{cid}: asymmetric UNSUPPORTED instruction across arms {unsupported_flags}")

    return ContractCheckResult("prompt_symmetry_and_privacy", ok=not violations, violations=tuple(violations))


def check_fence_and_import_policy(
    fence_aliases: dict[str, set[str] | frozenset[str]],
    import_whitelist: set[str] | frozenset[str],
    direct_lean_candidate_sources: list[str] | None = None,
    *,
    protocol_kind: str = "round7_continuity",
    injected_imports: tuple[str, ...] = (),
    stripped_imports: tuple[str, ...] = (),
) -> ContractCheckResult:
    """Preserve model-supplied imports by default.

    Preloading/stripping is allowed only in an explicitly different diagnostic
    protocol.  This checks declared policy; an executor must additionally check
    actual source preservation/native compilation before any oracle audit.
    """
    violations: list[str] = []
    if protocol_kind not in {"round7_continuity", "preloaded_mathlib_diagnostic"}:
        violations.append(f"unknown import protocol_kind: {protocol_kind!r}")
    if protocol_kind == "round7_continuity":
        if import_whitelist or injected_imports or stripped_imports:
            violations.append("Round 7 continuity forbids preloaded, injected, or stripped imports")
    else:
        for imp in (*injected_imports, *stripped_imports):
            if imp not in import_whitelist:
                violations.append(f"diagnostic import operation not explicitly whitelisted: {imp!r}")
    for arm, required in REQUIRED_FENCE_ALIASES.items():
        got = fence_aliases.get(arm, set())
        missing = required - set(got)
        if missing:
            violations.append(f"fence_aliases[{arm}] missing required safe aliases: {sorted(missing)}")

    for imp in import_whitelist:
        if not imp.startswith("import Mathlib"):
            violations.append(f"import_whitelist contains non-Mathlib entry: {imp!r}")
        if any(bad in imp for bad in ("IO", "System", "Unsafe", "Init")):
            violations.append(f"import_whitelist contains unsafe/deprecated module: {imp!r}")

    for idx, src in enumerate(direct_lean_candidate_sources or []):
        cleaned = src.strip()
        if FORBIDDEN_LEAN_ESCAPE_RE.search(cleaned):
            violations.append(f"direct_lean_candidate[{idx}]: forbidden Lean escape token present")
        for ln in cleaned.splitlines():
            s = ln.strip()
            if protocol_kind == "preloaded_mathlib_diagnostic" and s.startswith("import ") and s not in import_whitelist:
                violations.append(f"direct_lean_candidate[{idx}]: non-whitelisted import {s!r}")
        non_imp = "\n".join(ln for ln in cleaned.splitlines() if not ln.strip().startswith("import ")).strip()
        if re.match(r"^by(?:\s|$)", non_imp) or re.match(r"^example\b", non_imp):
            violations.append(f"direct_lean_candidate[{idx}]: bare `by` or `example` rejected (complete public theorem required)")
        decls = re.findall(r"^(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)\b", non_imp, re.M)
        if len(decls) != 1:
            violations.append(f"direct_lean_candidate[{idx}]: expected exactly 1 public theorem/lemma declaration, found {len(decls)}")

    return ContractCheckResult("fence_and_import_policy", ok=not violations, violations=tuple(violations))


def check_repair_feedback_hygiene(
    feedback_by_id: dict[str, str],
    expected_private: dict[str, Any],
    *,
    is_direct_lean: bool = False,
) -> ContractCheckResult:
    """Enforce zero hidden-oracle leakage, zero warning noise, and zero invented spans in repair feedback."""
    violations: list[str] = []
    private_targets = _private_target_strings(expected_private)

    for key, fb in feedback_by_id.items():
        if "MorphIndependent.Expected" in fb:
            violations.append(f"{key}: checker-side `MorphIndependent.Expected` leaked into feedback")
        for target in private_targets:
            if target in fb:
                violations.append(f"{key}: private expected Lean proposition leaked into feedback")
                break
        for marker in NON_ACTIONABLE_WARNING_MARKERS:
            if marker in fb:
                violations.append(f"{key}: non-actionable warning noise {marker!r} in feedback")
        if "at proof:" in fb or "at proof (" in fb:
            violations.append(f"{key}: invented `at proof` span without real line number")
        if "LEAN_VERIFICATION_ERROR" in fb and "FORBIDDEN_AXIOM" in fb:
            violations.append(f"{key}: secondary `FORBIDDEN_AXIOM` artifact leaked alongside verification error")
        if not is_direct_lean:
            for tok in DEFAULT_FORBIDDEN_MORPH_TOKENS:
                if tok in fb:
                    violations.append(f"{key}: forbidden Lean token {tok!r} leaked into MORPH feedback")

    return ContractCheckResult("repair_feedback_hygiene", ok=not violations, violations=tuple(violations))


def _sha256(value: Any) -> bool:
    return isinstance(value, str) and re.fullmatch(r"(?:sha256:)?[0-9a-f]{64}", value) is not None


def _nonempty(value: Any) -> bool:
    return value is not None and value != "" and value != {} and value != []


def check_cache_and_provenance_integrity(
    manifest: dict[str, Any],
    records: list[dict[str, Any]],
    *,
    expected_context_length: int = 32768,
) -> ContractCheckResult:
    """Validate complete provenance, including the runner's nested turn schema.

    A declared hash/context is not evidence of the running environment.  The
    executor must obtain these fields from receipts and compare pinned files at
    execution time.  Missing evidence is rejected here rather than defaulted.
    """
    violations: list[str] = []
    fingerprints = manifest.get("compiler_fingerprints")
    if fingerprints is None:
        fingerprints = {"current": manifest.get("compiler_sha256") or manifest.get("compiler_sha256_current")}
    if not isinstance(fingerprints, dict) or not fingerprints or any(not _sha256(v) for v in fingerprints.values()):
        violations.append("manifest requires nonempty, valid compiler SHA-256 fingerprints")

    model_entries = manifest.get("models")
    model_digests: dict[str, str] = {}
    if not isinstance(model_entries, list) or not model_entries:
        violations.append("manifest missing required provenance key: models")
    else:
        for m in model_entries:
            if not isinstance(m, dict) or not isinstance(m.get("tag"), str) or not m["tag"] or not _sha256(m.get("digest")):
                violations.append("manifest model requires a nonempty tag and full digest")
                continue
            if m["tag"] in model_digests:
                violations.append(f"duplicate manifest model {m['tag']!r}")
            model_digests[m["tag"]] = m["digest"].removeprefix("sha256:")
            if not _nonempty(m.get("inference_backend") or manifest.get("backend")):
                violations.append(f"manifest model {m['tag']!r} missing inference backend")
            if m.get("effective_context_length") != expected_context_length:
                violations.append(f"manifest model {m['tag']!r} missing/mismatched effective context length")

    toolchain = manifest.get("lean_toolchain") or manifest.get("toolchain")
    mathlib = manifest.get("mathlib_commit") or manifest.get("mathlib_revision")
    health = manifest.get("ollama_health") or {}
    version = manifest.get("ollama_version") or (health.get("ollama_version") if isinstance(health, dict) else None)
    if isinstance(version, dict):
        version = version.get("version")
    for name, value in (("lean_toolchain", toolchain), ("ollama_version", version)):
        if not isinstance(value, str) or not value.strip():
            violations.append(f"manifest missing required provenance key: {name}")
    if not isinstance(mathlib, str) or re.fullmatch(r"[0-9a-f]{40}", mathlib) is None:
        violations.append("manifest requires full mathlib commit")
    if not _sha256(manifest.get("prompts_sha256")):
        violations.append("manifest requires full prompts_sha256")

    controls = manifest.get("controls") or {}
    options = manifest.get("options")
    if options is None and isinstance(controls, dict):
        options = {k: controls[k] for k in ("temperature", "seed", "num_predict") if k in controls}
    if not isinstance(options, dict) or any(k not in options for k in ("temperature", "seed", "num_predict")):
        violations.append("manifest requires explicit temperature, seed, and num_predict")
    think = manifest.get("think", controls.get("think") if isinstance(controls, dict) else None)
    if not isinstance(think, bool):
        violations.append("manifest requires explicit boolean think")
    repairs = manifest.get("max_model_repairs", manifest.get("max_repairs", controls.get("max_repairs") if isinstance(controls, dict) else None))
    if isinstance(repairs, bool) or not isinstance(repairs, int) or repairs < 0:
        violations.append("manifest requires explicit nonnegative model repair budget")
        repairs = None
    for name, alias in (("request_timeout_seconds", "request_timeout_s"), ("compile_timeout_seconds", "compile_timeout_s")):
        value = manifest.get(name, controls.get(alias) if isinstance(controls, dict) else None)
        if isinstance(value, bool) or not isinstance(value, (int, float)) or value <= 0:
            violations.append(f"manifest requires positive {name}")

    seen_cells: set[tuple[str, str, str, int]] = set()
    if not records:
        violations.append("no provenance records supplied")
    for idx, r in enumerate(records):
        if not isinstance(r, dict):
            violations.append(f"record[{idx}] is not a mapping")
            continue
        nested = r.get("turns") if "turns" in r else [r]
        if not isinstance(nested, list) or not nested:
            violations.append(f"record[{idx}] requires nonempty turns")
            continue
        if "turns" in r:
            for field, expected in (("first_pass", nested[0]), ("final_pass", nested[-1])):
                if field in r and r[field] != expected:
                    violations.append(f"record[{idx}] {field} differs from saved turns")
        for ti, t in enumerate(nested):
            where = f"record[{idx}].turns[{ti}]"
            if not isinstance(t, dict):
                violations.append(f"{where} is not a mapping")
                continue
            if "turns" in r:
                for field in ("model", "model_digest", "id", "case_id", "arm", "effective_context_length"):
                    if field in r and field in t and r[field] != t[field]:
                        violations.append(f"{where} contradicts cell metadata: {field}")
            a = {**r, **t}
            model, cid, arm, turn = a.get("model"), a.get("id") or a.get("case_id"), a.get("arm"), a.get("turn")
            if any(not isinstance(v, str) or not v for v in (model, cid, arm)) or isinstance(turn, bool) or not isinstance(turn, int) or turn < 0:
                violations.append(f"{where} requires model, case, arm, and explicit nonnegative turn")
                continue
            cell = (model, cid, arm, turn)
            if cell in seen_cells:
                violations.append(f"duplicate record for cell {cell}")
            seen_cells.add(cell)
            if repairs is not None and turn > repairs:
                violations.append(f"{where} exceeds model repair budget")
            digest = a.get("model_digest")
            if not _sha256(digest) or model_digests.get(model) != digest.removeprefix("sha256:"):
                violations.append(f"{where} missing or mismatched model_digest")
            ctx = a.get("effective_context_length")
            if ctx != expected_context_length:
                violations.append(f"{where} context_length={ctx} != {expected_context_length}")
            if turn >= 1 and a.get("retry_origin") not in {"historical_retry_cached", "current_retry_new"}:
                violations.append(f"{where} missing or invalid retry_origin={a.get('retry_origin')!r}")
            key, body = a.get("request_key"), a.get("request_body", a.get("body"))
            if not _sha256(key) or not isinstance(body, dict):
                violations.append(f"{where} requires request_key and exact request_body")
            else:
                if _sha256(digest) and canonical_request_key(digest, body) != key:
                    violations.append(f"{where} canonical request_key mismatch")
                if body.get("model") != model or body.get("options") != options or body.get("think") is not think:
                    violations.append(f"{where} request model/options/think differ from manifest")
                if body.get("stream") is not False or not isinstance(body.get("messages"), list) or not body["messages"]:
                    violations.append(f"{where} malformed request body")
            if not _sha256(a.get("raw_response_sha256")):
                violations.append(f"{where} missing raw_response_sha256")

    return ContractCheckResult("cache_and_provenance_integrity", ok=not violations, violations=tuple(violations))


def check_denominator_and_negative_controls(
    declared_case_ids: list[str],
    records: list[dict[str, Any]],
    negative_case_ids: set[str] | frozenset[str],
    *,
    expected_models: list[str] | tuple[str, ...] | None = None,
    expected_arms: list[str] | tuple[str, ...] | None = None,
) -> ContractCheckResult:
    """Check declared coverage and every nested negative-control verdict.

    Supply expected_models and expected_arms for a full Cartesian denominator.
    Negative controls may be separate from the scored cases, but must be present.
    """
    violations: list[str] = []
    if not declared_case_ids or any(not isinstance(cid, str) or not cid for cid in declared_case_ids):
        violations.append("declared_case_ids must contain nonempty case identifiers")
    if len(declared_case_ids) != len(set(declared_case_ids)):
        violations.append("declared_case_ids contains duplicates")

    observed_ids = {str(r.get("id") or r.get("case_id", "")) for r in records}
    missing = [cid for cid in declared_case_ids if cid not in observed_ids]
    if missing:
        violations.append(f"denominator shrunk: missing {len(missing)} declared case(s): {missing[:5]}")
    missing_controls = set(negative_case_ids) - observed_ids
    if missing_controls:
        violations.append(f"missing negative controls: {sorted(missing_controls)}")
    unexpected = observed_ids - set(declared_case_ids) - set(negative_case_ids)
    if unexpected:
        violations.append(f"undeclared cases present: {sorted(unexpected)}")
    if not negative_case_ids:
        violations.append("negative_case_ids must be explicitly nonempty")

    if expected_models is not None or expected_arms is not None:
        if not expected_models or not expected_arms:
            violations.append("both expected_models and expected_arms are required for per-arm coverage")
        else:
            if len(set(expected_models)) != len(expected_models) or len(set(expected_arms)) != len(expected_arms):
                violations.append("duplicate expected model/arm identifiers")
            cells = {(r.get("model"), r.get("arm"), str(r.get("id") or r.get("case_id", ""))) for r in records}
            absent = [(m, arm, cid) for m in expected_models for arm in expected_arms for cid in declared_case_ids if (m, arm, cid) not in cells]
            if absent:
                violations.append(f"per-model/arm denominator shrunk: missing {len(absent)} cell(s): {absent[:5]}")
            if any(r.get("model") not in expected_models or r.get("arm") not in expected_arms for r in records):
                violations.append("records contain an undeclared model or arm")

    def acceptance_flags(obj: Any, path: str = "") -> list[tuple[str, Any]]:
        found: list[tuple[str, Any]] = []
        if isinstance(obj, dict):
            for key, val in obj.items():
                if key == "accepted":
                    found.append((path + ".accepted", val))
                elif isinstance(val, (dict, list)):
                    found.extend(acceptance_flags(val, path + "." + key))
        elif isinstance(obj, list):
            for i, val in enumerate(obj):
                found.extend(acceptance_flags(val, path + f"[{i}]"))
        return found

    for r in records:
        cid = str(r.get("id") or r.get("case_id", ""))
        if cid in negative_case_ids:
            flags = acceptance_flags(r)
            if not flags or any(not isinstance(v, bool) for _, v in flags):
                violations.append(f"negative control {cid} missing explicit boolean verdict(s)")
            for path, accepted in flags:
                if accepted is True:
                    violations.append(f"HARD STOP: false acceptance on negative control {cid} ({r.get('model')}/{r.get('arm')}) at {path}")

    return ContractCheckResult("denominator_and_negative_controls", ok=not violations, violations=tuple(violations))


def sanitize_direct_lean_feedback(
    raw_error: str,
    expected_private: dict[str, Any],
    *,
    stage: str = "kernel_or_elaboration_failure",
) -> str:
    """Build native actionable Lean 4 repair feedback while strictly stripping hidden oracle types & warning noise."""
    private_targets = _private_target_strings(expected_private)
    kept: list[str] = []
    for ln in (raw_error or "").splitlines():
        s = ln.strip()
        if not s:
            continue
        if any(m in s for m in NON_ACTIONABLE_WARNING_MARKERS) or ": warning:" in s:
            continue
        if "MorphIndependent" in s or any(t in s for t in private_targets):
            kept.append("Statement type mismatch against the target proposition (check binders, domains, and conclusion).")
            continue
        kept.append(s[:180])
        if len(kept) >= 4:
            break
    if not kept:
        kept.append(f"Lean 4 rejected the proof at stage `{stage}`. Fix the theorem statement or proof.")
    return (
        f"Lean 4 rejected your proof (`{stage}`). Fix the reported issue and return ONLY one ```lean ... ``` block "
        "containing a complete public `theorem` or `lemma`:\n\n" + "\n".join(f"- {k}" for k in dict.fromkeys(kept))
    )


def verify_cached_request_integrity(folder_path: str | Any, expected_key: str, expected_digest: str, expected_body: dict[str, Any]) -> ContractCheckResult:
    """Fail closed if a cached request folder's intent, key, digest, or raw response SHA-256 was tampered or mismatched."""
    from pathlib import Path
    folder = Path(folder_path)
    violations: list[str] = []
    req_p, raw_p, rec_p = folder / "request.json", folder / "raw_response.json", folder / "receipt.json"
    if not (req_p.exists() and raw_p.exists() and rec_p.exists()):
        violations.append(f"incomplete cache folder {folder}")
        return ContractCheckResult("cached_request_integrity", ok=False, violations=tuple(violations))
    req = json.loads(req_p.read_text())
    rec = json.loads(rec_p.read_text())
    recomputed = canonical_request_key(expected_digest, expected_body)
    if recomputed != expected_key or req.get("key") != expected_key:
        violations.append("request_key mismatch (cache bypass attempt)")
    if req.get("body") != expected_body:
        violations.append("cached request body differs from current request body")
    if req.get("model_digest", "").removeprefix("sha256:") != expected_digest.removeprefix("sha256:"):
        violations.append("cached model_digest mismatch")
    actual_sha = hashlib.sha256(raw_p.read_bytes()).hexdigest()
    if rec.get("raw_response_sha256") != actual_sha:
        violations.append("raw_response.json SHA-256 does not match receipt")
    if rec.get("effective_context_length") != 32768:
        violations.append(f"cached effective_context_length={rec.get('effective_context_length')} != 32768")
    return ContractCheckResult("cached_request_integrity", ok=not violations, violations=tuple(violations))


def check_claim_boundary(
    baseline_meta: dict[str, Any],
    candidate_meta: dict[str, Any],
    *,
    comparison_kind: str,
) -> ContractCheckResult:
    """Require complete protocol identity for a longitudinal claim.

    ``prompts_sha256`` identifies the full arm-indexed frozen prompt set, not a
    requirement to give different frontends identical instruction strings.
    Compiler versions may differ in a compiler comparison; only the feedback
    policy may differ in a feedback ablation. Missing metadata never compares
    equal merely because both dictionaries omit it.
    """
    violations: list[str] = []
    if comparison_kind not in {"end_to_end", "same_response_compiler_replay", "feedback_ablation"}:
        violations.append(f"invalid comparison_kind: {comparison_kind!r}")
        return ContractCheckResult("claim_boundary", ok=False, violations=tuple(violations))

    required = (
        "protocol_kind", "suite_id", "suite_sha256", "statements_sha256", "prompts_sha256",
        "denominator", "problem_ids", "model_digests", "import_policy", "verification_policy",
        "runtime", "budget", "repair_policy", "compiler_sha256",
    )
    for label, meta in (("baseline", baseline_meta), ("candidate", candidate_meta)):
        for field in required:
            if field not in meta or not _nonempty(meta[field]):
                violations.append(f"{label} missing required claim metadata: {field}")
        if not isinstance(meta.get("hinted"), bool):
            violations.append(f"{label} requires explicit boolean hinted")
        for field in ("protocol_kind", "suite_id"):
            if not isinstance(meta.get(field), str) or not meta[field].strip():
                violations.append(f"{label} requires nonempty string {field}")
        for field in ("suite_sha256", "statements_sha256", "prompts_sha256", "compiler_sha256"):
            if not _sha256(meta.get(field)):
                violations.append(f"{label} requires valid {field}")
        ids, denominator = meta.get("problem_ids"), meta.get("denominator")
        if not isinstance(ids, list) or not ids or any(not isinstance(cid, str) or not cid for cid in ids):
            violations.append(f"{label} requires explicit problem_ids")
        elif len(ids) != len(set(ids)) or isinstance(denominator, bool) or not isinstance(denominator, int) or denominator != len(ids):
            violations.append(f"{label} denominator does not match unique problem_ids")
        models = meta.get("model_digests")
        if not isinstance(models, dict) or not models or any(not isinstance(k, str) or not k or not _sha256(v) for k, v in models.items()):
            violations.append(f"{label} requires a complete model_digests mapping")
        for field in ("import_policy", "verification_policy", "runtime", "budget", "repair_policy"):
            if not isinstance(meta.get(field), dict) or not meta[field]:
                violations.append(f"{label} requires explicit {field} mapping")
        runtime = meta.get("runtime")
        if isinstance(runtime, dict):
            for field in ("lean_toolchain", "mathlib_commit", "ollama_version", "backend", "effective_context_length"):
                if field not in runtime or not _nonempty(runtime[field]):
                    violations.append(f"{label} runtime missing {field}")
            for field in ("lean_toolchain", "ollama_version", "backend"):
                if not isinstance(runtime.get(field), str) or not runtime[field].strip():
                    violations.append(f"{label} runtime requires string {field}")
            if not isinstance(runtime.get("mathlib_commit"), str) or re.fullmatch(r"[0-9a-f]{40}", runtime["mathlib_commit"]) is None:
                violations.append(f"{label} runtime requires full mathlib_commit")
            ctx = runtime.get("effective_context_length")
            if isinstance(ctx, bool) or not isinstance(ctx, int) or ctx <= 0:
                violations.append(f"{label} runtime requires positive effective_context_length")
        budget = meta.get("budget")
        if isinstance(budget, dict):
            for field in ("temperature", "seed", "num_predict", "think", "max_model_repairs", "request_timeout_seconds", "compile_timeout_seconds"):
                if field not in budget or budget[field] is None:
                    violations.append(f"{label} budget missing {field}")
        policy = meta.get("import_policy")
        if isinstance(policy, dict):
            for field in ("added_imports", "stripped_imports", "source_preserved"):
                if field not in policy:
                    violations.append(f"{label} import_policy missing {field}")
            if not isinstance(policy.get("source_preserved"), bool):
                violations.append(f"{label} import_policy requires boolean source_preserved")
            for field in ("added_imports", "stripped_imports"):
                if not isinstance(policy.get(field), list) or any(not isinstance(imp, str) for imp in policy[field]):
                    violations.append(f"{label} import_policy requires explicit {field} list")

    if baseline_meta.get("suite_id") != candidate_meta.get("suite_id"):
        violations.append(
            f"cross-suite claim forbidden: {baseline_meta.get('suite_id')!r} vs {candidate_meta.get('suite_id')!r}"
        )
    if baseline_meta.get("denominator") != candidate_meta.get("denominator"):
        violations.append(
            f"denominator mismatch: {baseline_meta.get('denominator')} vs {candidate_meta.get('denominator')}"
        )
    if baseline_meta.get("hinted") != candidate_meta.get("hinted"):
        violations.append("conflating hinted and unhinted arms is forbidden")

    for field in (
        "protocol_kind", "suite_sha256", "statements_sha256", "prompts_sha256", "problem_ids",
        "model_digests", "import_policy", "verification_policy", "runtime", "budget",
    ):
        if baseline_meta.get(field) != candidate_meta.get(field):
            violations.append(f"protocol continuity mismatch: {field}")
    if comparison_kind != "feedback_ablation" and baseline_meta.get("repair_policy") != candidate_meta.get("repair_policy"):
        violations.append("protocol continuity mismatch: repair_policy")
    if comparison_kind == "feedback_ablation" and baseline_meta.get("compiler_sha256") != candidate_meta.get("compiler_sha256"):
        violations.append("feedback_ablation requires the same compiler")

    if comparison_kind == "same_response_compiler_replay":
        if not all(_sha256(meta.get("responses_sha256")) for meta in (baseline_meta, candidate_meta)):
            violations.append("same_response_compiler_replay requires valid responses_sha256 on both sides")
        if baseline_meta.get("responses_sha256") != candidate_meta.get("responses_sha256"):
            violations.append("same_response_compiler_replay requires identical responses_sha256")
    elif comparison_kind == "end_to_end":
        if baseline_meta.get("budget") != candidate_meta.get("budget"):
            violations.append("end_to_end comparison requires identical inference budgets")

    return ContractCheckResult("claim_boundary", ok=not violations, violations=tuple(violations))
