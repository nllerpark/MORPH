"""Run the release benchmark against exact, locally installed Ollama models.

This runner is intentionally loopback-only, does not pull models, and stores no
generated response text. It records per-case outcomes and resource counters.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import functools
import resource
import re
import os
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
BASE = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
OLLAMA = "http://127.0.0.1:11434"
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
LEAN_WORKSPACE = Path(os.environ.get("MORPH_LEAN_WORKSPACE", str(ROOT))).resolve()
PINNED_MATHLIB_COMMIT = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def request_json(url: str, body: dict[str, Any] | None = None, timeout: int = 10) -> dict[str, Any]:
    data = None if body is None else json.dumps(body).encode()
    req = urllib.request.Request(url, data=data, headers={"Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as response:
        return json.loads(response.read())


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_frozen_inputs(suite_path: Path, manifest_path: Path, runner_path: Path, lock_path: Path,
                         source_spec_path: Path | None = None) -> dict[str, Any]:
    lock = json.loads(lock_path.read_text())
    observed = {
        "cases_sha256": sha256(suite_path),
        "models_sha256": sha256(manifest_path),
        "runner_sha256": sha256(runner_path),
    }
    if source_spec_path is not None:
        observed["source_spec_sha256"] = sha256(source_spec_path)
    if any(observed[key] != lock.get(key) for key in observed):
        raise ValueError("frozen benchmark inputs changed; refusing evaluation")
    return lock


def validate_suite(suite: dict[str, Any], expected_status: str) -> None:
    if suite.get("status") != expected_status:
        raise ValueError(f"suite status must be {expected_status!r}; refusing mislabeled evaluation")
    cases = suite.get("cases")
    if not isinstance(cases, list) or not cases:
        raise ValueError("benchmark suite must contain at least one case")
    required = {"id", "domain", "name", "problem", "expected_type", "retrieval"}
    ids: set[str] = set()
    for case in cases:
        if not isinstance(case, dict) or not required <= case.keys():
            raise ValueError("benchmark case is missing required fields")
        if any(not isinstance(case[field], str) or not case[field].strip() for field in required):
            raise ValueError("benchmark case fields must be nonempty strings")
        if case["id"] in ids:
            raise ValueError("benchmark case ids must be unique")
        ids.add(case["id"])
        probes = case.get("support_probes", {})
        if not isinstance(probes, dict) or set(probes) - {"python", "discourse", "tex"}:
            raise ValueError("benchmark frontend probes are malformed")
        if any(not isinstance(source, str) or not source.strip() for source in probes.values()):
            raise ValueError("benchmark frontend probes must be nonempty source strings")
        imports = case.get("checker_imports", ["Mathlib"])
        if not isinstance(imports, list) or any(
            not isinstance(module, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", module)
            for module in imports
        ):
            raise ValueError("checker imports must be a list of Lean module names")
    for control in suite.get("controls", []):
        if not isinstance(control, dict) or set(control) != {"case_id", "arm", "source"}:
            raise ValueError("deterministic controls must name a case, arm, and source")
        if control["case_id"] not in ids or control["arm"] not in {
            "direct_lean", "search_assisted_lean", "morph_python", "morph_discourse", "morph_tex"
        } or not isinstance(control["source"], str) or not control["source"].strip():
            raise ValueError("deterministic source control is malformed")


def installed_models(manifest: dict[str, Any]) -> list[dict[str, Any]]:
    tags = request_json(f"{OLLAMA}/api/tags")
    observed = {m.get("name"): m for m in tags.get("models", [])}
    ps = request_json(f"{OLLAMA}/api/ps")
    resident = {m.get("name"): m for m in ps.get("models", [])}
    verified = []
    for model in manifest["models"]:
        tag = model["tag"]
        item = observed.get(tag)
        if not item:
            raise RuntimeError(f"required local model tag is not installed: {tag}")
        digest = str(item.get("digest", "")).removeprefix("sha256:")
        if digest != model["digest"]:
            raise RuntimeError(f"model digest mismatch for {tag}")
        if item.get("remote_host") or tag.endswith(":cloud") or ":cloud-" in tag:
            raise RuntimeError(f"remote/cloud model rejected: {tag}")
        live = resident.get(tag) or {}
        verified.append({
            **model,
            "installed_api": {
                "name": item.get("name"),
                "digest": digest,
                "size_bytes": item.get("size"),
                "modified_at": item.get("modified_at"),
                "details": item.get("details", {}),
            },
            "runtime_state": {
                "loaded": bool(live),
                "context_length": live.get("context_length"),
                "size_vram_bytes": live.get("size_vram"),
                "expires_at": live.get("expires_at"),
            },
        })
    return verified


def local_retrieval(case: dict[str, str], cases: list[dict[str, str]]) -> str:
    """Return the frozen target-specific hint, matching the historical protocol."""
    return case.get("retrieval", "").strip()


def prompt_for(case: dict[str, Any], arm: str, cases: list[dict[str, Any]]) -> list[dict[str, str]]:
    title = case.get("title", case["id"])
    if arm in {"direct_lean", "search_assisted_lean"}:
        imports = case.get("checker_imports", ["Mathlib"])
        environment = (
            f"The checker preloads {', '.join(imports)}." if imports
            else "The checker starts with Lean's default prelude."
        )
        guidance = (
            "Write one public Lean 4 theorem for the exact proposition. "
            "Do not use sorry, admit, or custom axioms. Output one lean code block. "
            "Include an import only if the proof requires it."
        )
        problem = f"Prove {title} in Lean 4.\nProposition: {case['expected_type']}"
        if arm == "search_assisted_lean":
            hint = local_retrieval(case, cases) or "No local index result."
            problem += f"\nRetrieved Mathlib/Lean hint: {hint}"
        return [
            {"role": "system", "content": f"{guidance}\n{environment}"},
            {"role": "user", "content": problem},
        ]
    heading, fence = {
        "morph_python": ("Python proof descriptions", "python"),
        "morph_discourse": ("Controlled mathematical discourse", "morph"),
        "morph_tex": ("TeX proof subset", "tex"),
    }[arm]
    spec = (ROOT / "docs" / "MORPH_SOURCE_SPEC.md").read_text(encoding="utf-8")
    section = re.search(rf"^## {re.escape(heading)}\n(.*?)(?=^## |\Z)", spec, re.M | re.S)
    if not section:
        raise ValueError(f"MORPH source specification is missing {heading!r}")
    statement = case.get("statement_source", case["expected_type"])
    guidance = f"Follow the MORPH source language rules below. Output one {fence} code block."
    problem = (
        f"{case['problem']}\nProposition: {statement}\n"
        f"Name the theorem `{case['name']}` and preserve every binder and assumption."
    )
    return [
        {"role": "system", "content": f"{guidance}\n\n{section.group(1).strip()}"},
        {"role": "user", "content": problem},
    ]


def extract_source(text: str, arm: str) -> dict[str, str]:
    """Extract one response body and reject ambiguous or wrong-language fences."""
    fences = list(re.finditer(r"```([A-Za-z0-9_+.-]*)[ \t]*\n(.*?)```", text, re.I | re.S))
    if not fences:
        if "```" in text:
            return {"source": "", "status": "malformed_fence", "language": ""}
        return {"source": text.strip(), "status": "raw_source", "language": ""}
    if len(fences) != 1:
        return {"source": "", "status": "ambiguous_fenced_output", "language": ""}
    match = fences[0]
    label = match.group(1).lower()
    accepted = {
        "direct_lean": {"", "lean", "lean4"},
        "search_assisted_lean": {"", "lean", "lean4"},
        "morph_python": {"", "python", "py"},
        "morph_discourse": {"", "morph", "discourse"},
        "morph_tex": {"", "tex", "latex"},
    }[arm]
    return {
        "source": match.group(2).strip(),
        "status": "fenced_source" if label in accepted else "language_mismatch",
        "language": label,
    }


class OllamaRSSSampler:
    def __init__(self) -> None:
        self.peak_bytes = 0
        self.sample_attempts = 0
        self.sample_errors = 0
        self.done = threading.Event()
        self.thread = threading.Thread(target=self._sample, daemon=True)

    def _sample(self) -> None:
        while not self.done.is_set():
            try:
                self.sample_attempts += 1
                proc = subprocess.run(["ps", "-axo", "comm=,rss="], capture_output=True, text=True, timeout=2)
                if proc.returncode:
                    self.sample_errors += 1
                for line in proc.stdout.splitlines():
                    if "ollama" in line.lower():
                        match = re.search(r"\s(\d+)\s*$", line)
                        if match:
                            self.peak_bytes = max(self.peak_bytes, int(match.group(1)) * 1024)
            except Exception:
                self.sample_errors += 1
            self.done.wait(0.25)

    def __enter__(self) -> "OllamaRSSSampler":
        self.thread.start()
        return self

    def __exit__(self, *_: object) -> None:
        self.done.set()
        self.thread.join(timeout=2)


def infer(model: str, messages: list[dict[str, str]], options: dict[str, Any]) -> tuple[str, int, int, float, int, int, int, int | None, str | None]:
    body = {
        "model": model,
        "messages": messages,
        "stream": False,
        "options": {
            "temperature": options["temperature"],
            "seed": options["seed"],
            "num_predict": options["max_tokens_per_pass"],
            "num_ctx": options["num_ctx"],
        },
    }
    if options.get("thinking_mode_by_model", {}).get(model) == "disabled":
        body["think"] = False
    start = time.perf_counter()
    with OllamaRSSSampler() as sampler:
        result = request_json(f"{OLLAMA}/api/chat", body, options["request_timeout_seconds"])
    elapsed = time.perf_counter() - start
    api_size_vram = None
    api_memory_error = None
    try:
        ps_data = request_json(f"{OLLAMA}/api/ps", timeout=5)
        resident = next((row for row in ps_data.get("models", []) if row.get("name") == model), None)
        if resident:
            value = resident.get("size_vram")
            api_size_vram = int(value) if value is not None else None
    except (urllib.error.URLError, urllib.error.HTTPError, OSError, TimeoutError) as exc:
        api_memory_error = type(exc).__name__
    return (
        str(result.get("message", {}).get("content", "")),
        int(result.get("prompt_eval_count", 0)),
        int(result.get("eval_count", 0)),
        elapsed,
        sampler.peak_bytes,
        sampler.sample_attempts,
        sampler.sample_errors,
        api_size_vram,
        api_memory_error,
    )


def _generated_declaration(source: str, expected_name: str | None) -> tuple[str | None, str]:
    """Resolve one Lean theorem, or the exact requested name for MORPH output."""
    scopes: list[tuple[str, str]] = []
    declarations: list[tuple[str, str, bool]] = []
    for raw_line in source.splitlines():
        line = raw_line.split("--", 1)[0].strip()
        if not line:
            continue
        ns = re.fullmatch(r"namespace\s+((?:[A-Za-z_][A-Za-z0-9_']*\.)*[A-Za-z_][A-Za-z0-9_']*)", line)
        if ns:
            scopes.extend(("namespace", part) for part in ns.group(1).split("."))
            continue
        section = re.fullmatch(r"section(?:\s+([A-Za-z_][A-Za-z0-9_']*))?", line)
        if section:
            scopes.append(("section", section.group(1) or ""))
            continue
        end = re.fullmatch(r"end(?:\s+((?:[A-Za-z_][A-Za-z0-9_']*\.)*[A-Za-z_][A-Za-z0-9_']*))?", line)
        if end:
            if not scopes:
                return None, "unbalanced_scope"
            if end.group(1):
                ending = end.group(1).split(".")
                if len(ending) == 1 and scopes[-1][0] == "section" and scopes[-1][1] == ending[0]:
                    scopes.pop()
                    continue
                trailing = [name for kind, name in scopes if kind == "namespace"][-len(ending):]
                if trailing != ending:
                    return None, "mismatched_scope_end"
                for _ in ending:
                    scopes.pop()
            else:
                scopes.pop()
            continue
        decl = re.search(r"\b(private\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)", line)
        if decl:
            namespace = [name for kind, name in scopes if kind == "namespace"]
            declarations.append((".".join([*namespace, decl.group(2)]), decl.group(2), bool(decl.group(1))))
    if scopes:
        return None, "unclosed_scope"
    if expected_name is not None:
        matches = [decl for decl in declarations if decl[1] == expected_name]
        if not matches:
            return None, "expected_theorem_name_missing"
        if len(matches) != 1:
            return None, "ambiguous_target_declaration"
        if matches[0][2]:
            return None, "private_target_declaration"
        return matches[0][0], "resolved"
    if not declarations:
        return None, "expected_theorem_name_missing"
    if len(declarations) != 1:
        return None, "ambiguous_target_declaration"
    if declarations[0][2]:
        return None, "private_target_declaration"
    return declarations[0][0], "resolved"


def _lean_failure_stage(output: str, expected_check_line: int | None = None) -> str:
    first_error = re.search(r"^(?:.*?:(\d+):\d+:\s*)?error:\s*([^\n]*)", output, re.M)
    if not first_error:
        return "lean_elaboration_or_kernel_rejection"
    line, message = first_error.groups()
    if re.search(r"unknown module prefix|object file .*does not exist|invalid import", message, re.I):
        return "lean_import_rejection"
    if re.search(r"unexpected token|expected command|parser error|syntax error", message, re.I):
        return "lean_parse_rejection"
    if line and int(line) == expected_check_line and re.search(r"type mismatch", message, re.I):
        return "exact_statement_mismatch"
    return "lean_elaboration_or_kernel_rejection"


def _move_leading_imports(source: str) -> tuple[list[str], str]:
    """Move the source's initial imports ahead of the checker-owned command."""
    lines = source.splitlines(keepends=True)
    imports: list[str] = []
    retained: list[str] = []
    at_prelude = True
    for line in lines:
        stripped = line.strip()
        if at_prelude and (not stripped or stripped.startswith("--")):
            retained.append(line)
            continue
        if at_prelude and re.fullmatch(r"import\s+[A-Za-z0-9_'. ]+", stripped):
            imports.append(stripped)
            retained.append("\n" if line.endswith("\n") else "")
            continue
        at_prelude = False
        retained.append(line)
    return imports, "".join(retained)


def lean_check(source: str, case: dict[str, str], timeout: int = 45, *, expected_name: str | None = None,
               include_diagnostic: bool = False) -> dict[str, Any]:
    qualified_name, name_status = _generated_declaration(source, expected_name)
    if not qualified_name:
        return {
            "elaborated": False, "kernel_verified": False, "accepted": False,
            "axiom_audit_clean": False, "error_category": name_status,
            "failure_stage": "theorem_name_resolution",
        }
    # Exact expected-type check; generated theorem names and statements cannot
    # alter the proposition used by the verifier. Elaborate the expected target
    # before parsing generated commands so local syntax and notation cannot
    # change the checker-side proposition.
    source_imports, source_body = _move_leading_imports(source)
    checker_imports = [f"import {module}" for module in case.get("checker_imports", ["Mathlib"])]
    ordered_imports = list(dict.fromkeys([*checker_imports, *source_imports]))
    import_prefix = "\n".join(ordered_imports)
    if import_prefix:
        import_prefix += "\n"
    wrapped_prefix = (
        import_prefix
        + "namespace MorphBenchmarkGuard\n"
        + f"abbrev Expected : Prop := ({case['expected_type']})\n"
        + "end MorphBenchmarkGuard\n"
        + source_body + "\n"
    )
    expected_check_line = wrapped_prefix.count("\n") + 1
    wrapped = (
        wrapped_prefix
        + f"example : MorphBenchmarkGuard.Expected := by exact {qualified_name}\n"
        + f"#print axioms {qualified_name}\n"
    )
    started = time.perf_counter()
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"], cwd=LEAN_WORKSPACE, input=wrapped,
            text=True, capture_output=True, timeout=timeout, check=False,
        )
    except subprocess.TimeoutExpired:
        return {"elaborated": False, "kernel_verified": False, "accepted": False, "axiom_audit_clean": False, "error_category": "timeout", "failure_stage": "lean_timeout", "lean_seconds": round(time.perf_counter() - started, 3)}
    except OSError:
        return {"elaborated": False, "kernel_verified": False, "accepted": False, "axiom_audit_clean": False, "error_category": "lean_process_error", "failure_stage": "lean_process_error", "lean_seconds": round(time.perf_counter() - started, 3)}
    output = proc.stdout + proc.stderr
    axiom_match = re.search(r"(?:uses|depends on) axioms:\s*\[([^]]*)\]", output)
    axioms = set() if not axiom_match else {a.strip() for a in axiom_match.group(1).split(",") if a.strip()}
    axiom_output_found = bool(axiom_match) or "does not depend on any axioms" in output
    axiom_clean = axiom_output_found and (not axioms or axioms <= ALLOWED_AXIOMS)
    error_digest = hashlib.sha256(output.encode()).hexdigest() if proc.returncode else None
    failure_stage = "accepted" if proc.returncode == 0 and axiom_clean else (
        "axiom_audit" if proc.returncode == 0 else _lean_failure_stage(output, expected_check_line)
    )
    result = {
        "elaborated": proc.returncode == 0,
        "kernel_verified": proc.returncode == 0,
        "accepted": proc.returncode == 0 and axiom_clean,
        "axiom_audit_clean": axiom_clean,
        "axiom_names": sorted(axioms),
        "verified_declaration_name": qualified_name,
        "error_category": "none" if failure_stage == "accepted" else failure_stage,
        "failure_stage": failure_stage,
        "error_digest": error_digest,
        "lean_exit_code": proc.returncode,
        "lean_seconds": round(time.perf_counter() - started, 3),
    }
    if include_diagnostic and proc.returncode:
        result["_private_diagnostic"] = output
    return result


def lean_statement_support(case: dict[str, Any]) -> dict[str, Any]:
    """Check that the exact target elaborates as a proposition in pinned Lean."""
    checker_imports = [f"import {module}" for module in case.get("checker_imports", ["Mathlib"])]
    prefix = "\n".join(checker_imports)
    source = (prefix + "\n" if prefix else "") + f"#check (show Prop from ({case['expected_type']}))\n"
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"], cwd=LEAN_WORKSPACE,
            input=source, text=True, capture_output=True, timeout=45, check=False,
        )
    except subprocess.TimeoutExpired:
        return {"supported": False, "category": "type_elaboration_timeout"}
    except OSError:
        return {"supported": False, "category": "type_elaboration_process_error"}
    category = "supported"
    if proc.returncode:
        failure = _lean_failure_stage(proc.stdout + proc.stderr)
        category = "type_elaboration_import_error" if failure == "lean_import_rejection" else "target_type_not_elaborated"
    return {
        "supported": proc.returncode == 0,
        "category": category,
        "lean_exit_code": proc.returncode,
    }


def frontend_support(case: dict[str, Any], arm: str) -> dict[str, Any]:
    """Preflight each exact case/frontend pair before asking a model to solve it."""
    if arm in {"direct_lean", "search_assisted_lean"}:
        result = lean_statement_support(case)
        status = "supported" if result["supported"] else (
            "preflight_error" if result["category"].endswith(("timeout", "_error")) else "unsupported"
        )
        return {**result, "status": status}
    frontend = {"morph_python": "python", "morph_discourse": "discourse", "morph_tex": "tex"}[arm]
    probe = case.get("support_probes", {}).get(frontend)
    if not probe:
        return {"supported": False, "status": "unprobed", "category": "no_exact_frontend_probe"}
    try:
        result = morph_check(probe, frontend, case)
    except Exception as exc:
        return {"supported": False, "status": "preflight_error", "category": f"preflight_{type(exc).__name__}"}
    failure = result.get("failure_stage") or result.get("error_category") or "frontend_preflight_rejected"
    environment_errors = {"timeout", "lean_import_rejection", "lean_process_error", "compiler_process_error"}
    if result.get("error_category") in environment_errors or "VERIFICATION_TIMEOUT" in result.get("diagnostic_codes", ()):
        status = "preflight_error"
    else:
        status = "supported" if result.get("accepted") else "unsupported"
    return {
        "supported": bool(result.get("accepted")),
        "status": status,
        "category": "supported" if result.get("accepted") else failure,
    }


def morph_check(source: str, frontend: str, case: dict[str, str], *, timeout: int = 45,
                include_diagnostic: bool = False) -> dict[str, Any]:
    from src.morph.pipeline import MorphCompiler

    compiler = MorphCompiler(ROOT, profile="lean-mathlib")
    extension = {"python": "py", "discourse": "morph", "tex": "tex"}[frontend]
    compiler_started = time.perf_counter()
    result = compiler.compile_and_verify(
        proof_source=source,
        proof_frontend=frontend,
        proof_filename=f"benchmark.{extension}",
        verify=True,
    )
    compiler_seconds = time.perf_counter() - compiler_started
    trust = result.trust_stages
    emitted = getattr(result, "lean_code", None) or ""
    exact_check = lean_check(emitted, case, timeout=timeout, expected_name=case["name"],
                             include_diagnostic=include_diagnostic) if result.status.value == "PROVED" else {
        "elaborated": False, "kernel_verified": False, "accepted": False,
        "axiom_audit_clean": False, "error_category": "morph_not_proved",
    }
    diagnostic_codes = [d.code for d in result.diagnostics]
    if not result.ir:
        failure_stage = "frontend_parse"
    elif not (result.statement_check and result.statement_check.preserved):
        failure_stage = "statement_preservation"
    elif "VERIFICATION_TIMEOUT" in diagnostic_codes:
        failure_stage = "lean_timeout"
    elif result.status.value != "PROVED":
        failure_stage = "morph_proof_or_compiler"
    elif not exact_check.get("kernel_verified"):
        failure_stage = "lean_exact_statement_check"
    elif not exact_check.get("axiom_audit_clean"):
        failure_stage = "axiom_audit"
    else:
        failure_stage = "accepted"
    result_data = {
        "status": result.status.value,
        "parsed": bool(result.ir),
        "semantic_statement_preserved": bool(result.statement_check and result.statement_check.preserved and exact_check.get("kernel_verified")),
        "proof_reconstruction_certified": bool(getattr(trust, "derivation_certified", False)),
        "roundtrip_verified": False,
        "roundtrip_attempted": False,
        "kernel_verified": bool(exact_check.get("kernel_verified")),
        "axiom_audit_clean": bool(exact_check.get("axiom_audit_clean", False)),
        "accepted": bool(exact_check.get("accepted", False)),
        "failure_stage": failure_stage,
        "diagnostic_codes": diagnostic_codes,
        "error_category": exact_check.get("error_category") if not exact_check.get("accepted") else None,
        "lean_seconds": exact_check.get("lean_seconds"),
        "morph_compiler_seconds": round(compiler_seconds, 3),
        "morph_local_repair_count": len(result.repairs_applied),
        "frontend_diagnostic_count": len(result.diagnostics),
        "case_in_denominator": True,
    }
    if include_diagnostic:
        result_data["_private_diagnostic"] = {
            "messages": [d.message for d in result.diagnostics],
            "lean": exact_check.get("_private_diagnostic", ""),
            "compiler_result": result.to_dict(),
        }
    return result_data


def _private_capture(capture_dir: Path | None, model: str, case: dict[str, Any], arm: str,
                    pass_index: int, prompt: list[dict[str, str]], answer: str, extraction: dict[str, str],
                    check: dict[str, Any]) -> str | None:
    if capture_dir is None:
        return None
    resolved = capture_dir.expanduser().resolve()
    if resolved == ROOT or ROOT in resolved.parents:
        raise ValueError("private capture directory must be outside the release candidate")
    resolved.mkdir(parents=True, exist_ok=True, mode=0o700)
    resolved.chmod(0o700)
    safe_model = re.sub(r"[^A-Za-z0-9_.-]", "_", model)
    capture_id = f"{safe_model}__{case['id']}__{arm}__pass{pass_index}"
    target = resolved / f"{capture_id}.json"
    payload = {
        "model": model, "case_id": case["id"], "arm": arm, "pass": pass_index,
        "prompt": prompt, "response": answer, "source": extraction.get("source", ""),
        "extraction": {k: v for k, v in extraction.items() if k != "source"},
        "check": {k: v for k, v in check.items() if not k.startswith("_")},
        "diagnostic": check.get("_private_diagnostic"),
    }
    target.write_text(json.dumps(payload, indent=2) + "\n")
    target.chmod(0o600)
    return hashlib.sha256(target.read_bytes()).hexdigest()


def run_control(suite: dict[str, Any], options: dict[str, Any]) -> dict[str, Any]:
    """Run deterministic known-good source controls before any model calls."""
    started = time.perf_counter()
    results = []
    cases = {case["id"]: case for case in suite["cases"]}
    cached_checks: dict[tuple[str, str], dict[str, Any]] = {}
    for control in suite.get("controls", []):
        case = cases[control["case_id"]]
        arm = control["arm"]
        source = control["source"]
        if arm in {"direct_lean", "search_assisted_lean"}:
            check_key = (case["id"], source)
            if check_key in cached_checks:
                check = cached_checks[check_key]
                reused_from = "direct_lean"
            else:
                check = lean_check(source, case, timeout=options["lean_timeout_seconds"])
                cached_checks[check_key] = check
                reused_from = None
        else:
            frontend = {"morph_python": "python", "morph_discourse": "discourse", "morph_tex": "tex"}[arm]
            check = morph_check(source, frontend, case, timeout=options["lean_timeout_seconds"])
            reused_from = None
        results.append({"case_id": case["id"], "arm": arm, "accepted": bool(check.get("accepted")),
                        "failure_stage": check.get("failure_stage", check.get("error_category", "accepted")),
                        "verification_reused_from": reused_from})
    return {"attempted": len(results), "accepted": sum(row["accepted"] for row in results),
            "wall_seconds": round(time.perf_counter() - started, 3), "results": results}


def maxrss_bytes() -> int:
    value = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    # macOS reports bytes; Linux reports KiB.
    return int(value if __import__("sys").platform == "darwin" else value * 1024)


def evaluate_case(model: dict[str, Any], case: dict[str, str], arm: str, options: dict[str, Any],
                  cases: list[dict[str, str]], capture_dir: Path | None = None) -> dict[str, Any]:
    name = model["tag"]
    retrieval_context = local_retrieval(case, cases) if arm == "search_assisted_lean" else ""
    support = _SUPPORT_CACHE[(case["id"], arm)]
    if support["status"] != "supported":
        return {
            "case_id": case["id"], "domain": case["domain"], "model": name,
            "model_digest": model["digest"], "arm": arm,
            "case_in_denominator": True, "support_status": support["status"],
            "evaluation_runner_sha256": sha256(Path(__file__)),
            "support_reason": support["category"], "first_pass": None,
            "support_preflight_seconds": support.get("preflight_seconds", 0.0),
            "support_preflight_reused": support.get("preflight_reused", False),
            "final_pass": None, "passes_used": 0, "prompt_tokens_total": 0,
            "completion_tokens_total": 0, "generation_seconds": 0.0,
            "wall_seconds": 0.0, "runner_process_maxrss_bytes": maxrss_bytes(),
            "ollama_process_rss_peak_bytes": 0, "ollama_rss_sample_attempts": 0,
            "ollama_rss_sample_errors": 0,
            "model_proof_generation_attempted": False,
            "morph_independent_synthesis_attempted": False,
            "proof_replay_attempted": False,
        }
    messages = prompt_for(case, arm, cases)
    first = None
    final = None
    prompt_tokens = completion_tokens = generation_seconds = 0
    model_rss_peak_bytes = 0
    rss_sample_attempts = rss_sample_errors = 0
    api_size_vram_peak = None
    api_memory_errors = 0
    inference_error = None
    started = time.perf_counter()
    for pass_index in range(options["max_passes"]):
        try:
            answer, in_tokens, out_tokens, elapsed, ollama_rss, rss_samples, rss_errors, api_size_vram, api_memory_error = infer(name, messages, options)
        except urllib.error.HTTPError as exc:
            inference_error = f"http_{exc.code}"
            if capture_dir is not None:
                _private_capture(capture_dir, name, case, arm, pass_index + 1, messages,
                                 f"transport error: HTTP {exc.code}", {"source": "", "status": "transport_error"},
                                 {"error": inference_error, "_private_diagnostic": str(exc)})
            break
        except (TimeoutError, urllib.error.URLError, OSError) as exc:
            inference_error = "transport_timeout" if isinstance(exc, TimeoutError) else "transport_error"
            if capture_dir is not None:
                _private_capture(capture_dir, name, case, arm, pass_index + 1, messages,
                                 f"transport error: {type(exc).__name__}", {"source": "", "status": "transport_error"},
                                 {"error": inference_error, "_private_diagnostic": str(exc)})
            break
        model_rss_peak_bytes = max(model_rss_peak_bytes, ollama_rss)
        rss_sample_attempts += rss_samples
        rss_sample_errors += rss_errors
        if api_size_vram is not None:
            api_size_vram_peak = max(api_size_vram_peak or 0, api_size_vram)
        api_memory_errors += int(api_memory_error is not None)
        prompt_tokens += in_tokens
        completion_tokens += out_tokens
        generation_seconds += elapsed
        extraction = extract_source(answer, arm)
        source = extraction["source"]
        if extraction["status"] == "language_mismatch" or extraction["status"] in {"malformed_fence", "ambiguous_fenced_output"}:
            check = {
                "accepted": False, "elaborated": False, "kernel_verified": False,
                "axiom_audit_clean": False, "error_category": extraction["status"],
                "failure_stage": "output_extraction",
            }
        elif arm in {"direct_lean", "search_assisted_lean"}:
            check = lean_check(source, case, timeout=options["lean_timeout_seconds"], include_diagnostic=True)
            check.setdefault("failure_stage", "accepted" if check.get("accepted") else check.get("error_category", "lean_check"))
        else:
            frontend = {"morph_python":"python", "morph_discourse":"discourse", "morph_tex":"tex"}[arm]
            try:
                check = morph_check(source, frontend, case, timeout=options["lean_timeout_seconds"], include_diagnostic=True)
            except Exception as exc:
                check = {"parsed": False, "kernel_verified": False, "accepted": False,
                         "error_category": f"compiler_process_error:{type(exc).__name__}",
                         "failure_stage": "compiler_process_error"}
        check["output_extraction_status"] = extraction["status"]
        check["response_sha256"] = hashlib.sha256(answer.encode()).hexdigest()
        check["source_sha256"] = hashlib.sha256(source.encode()).hexdigest() if source else None
        private_digest = _private_capture(capture_dir, name, case, arm, pass_index + 1,
                                          messages, answer, extraction, check)
        if private_digest:
            check["private_capture_sha256"] = private_digest
        if arm in {"direct_lean", "search_assisted_lean"}:
            passed = check.get("accepted", False)
        else:
            passed = bool(check.get("accepted"))
        public_check = {k: v for k, v in check.items() if not k.startswith("_")}
        record = {"pass": pass_index + 1, "passed": passed, **public_check}
        if first is None:
            first = record
        final = record
        if passed or pass_index + 1 == options["max_passes"]:
            break
        diagnostic = str(check.get("_private_diagnostic", ""))
        if isinstance(check.get("_private_diagnostic"), dict):
            diagnostic = "\n".join(check["_private_diagnostic"].get("messages", []))
        diagnostic = diagnostic[:1800]
        messages.extend([
            {"role": "assistant", "content": answer},
            {"role": "user", "content": (
                "Your previous source was not accepted. Previous extracted source:\n" + (source[:5000] or "<empty>")
                + "\nLocal verification stage: " + str(check.get("failure_stage", check.get("error_category", "rejected")))
                + ("\nDiagnostic:\n" + diagnostic if diagnostic else "")
                + ("\nHint reminder: " + retrieval_context if arm == "search_assisted_lean" and retrieval_context else "")
                + "\nRevise the previous source. Keep the exact requested statement and output format."
            )},
        ])
    return {
        "case_id": case["id"], "domain": case["domain"], "model": name,
        "model_digest": model["digest"], "arm": arm,
        "case_in_denominator": True,
        "evaluation_runner_sha256": sha256(Path(__file__)),
        "support_status": support["status"],
        "support_reason": support["category"],
        "support_preflight_seconds": support.get("preflight_seconds", 0.0),
        "support_preflight_reused": support.get("preflight_reused", False),
        "retrieval_hint_count": 1 if retrieval_context else 0,
        "retrieval_context_sha256": hashlib.sha256(retrieval_context.encode()).hexdigest() if retrieval_context else None,
        "first_pass": first, "final_pass": final,
        "inference_error_category": inference_error,
        "passes_used": final["pass"] if final else 0,
        "prompt_tokens_total": prompt_tokens,
        "completion_tokens_total": completion_tokens,
        "generation_seconds": round(generation_seconds, 3),
        "wall_seconds": round(time.perf_counter() - started, 3),
        "runner_process_maxrss_bytes": maxrss_bytes(),
        "ollama_process_rss_peak_bytes": model_rss_peak_bytes,
        "ollama_rss_sample_attempts": rss_sample_attempts,
        "ollama_rss_sample_errors": rss_sample_errors,
        "ollama_api_size_vram_bytes_peak": api_size_vram_peak,
        "ollama_api_memory_errors": api_memory_errors,
        "model_proof_generation_attempted": True,
        "morph_independent_synthesis_attempted": False,
        "proof_replay_attempted": False,
    }


_SUPPORT_CACHE: dict[tuple[str, str], dict[str, Any]] = {}


def prepare_support(cases: list[dict[str, Any]], arms: list[str]) -> tuple[dict[tuple[str, str], dict[str, Any]], dict[str, float]]:
    """Preflight each proposition once; direct and hinted Lean share that check."""
    cache: dict[tuple[str, str], dict[str, Any]] = {}
    seconds_by_arm: dict[str, float] = {arm: 0.0 for arm in arms}
    for case in cases:
        observed_for_target: dict[str, dict[str, Any]] = {}
        for arm in arms:
            key = "lean_target" if arm in {"direct_lean", "search_assisted_lean"} else arm
            if key in observed_for_target:
                support = dict(observed_for_target[key])
                support["preflight_seconds"] = 0.0
                support["preflight_reused"] = True
            else:
                started = time.perf_counter()
                support = frontend_support(case, arm)
                support["preflight_seconds"] = round(time.perf_counter() - started, 3)
                support["preflight_reused"] = False
                observed_for_target[key] = support
            cache[(case["id"], arm)] = support
            seconds_by_arm[arm] = round(seconds_by_arm.get(arm, 0.0) + support["preflight_seconds"], 3)
    return cache, seconds_by_arm


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--model", action="append", help="exact manifest tag; repeat to select multiple")
    parser.add_argument("--output", type=Path, default=BASE / "results_v1.json")
    parser.add_argument("--pilot", action="store_true", help="run the explicitly development-informed pilot")
    parser.add_argument("--private-capture-dir", type=Path,
                        help="write generated prompts, responses, and private diagnostics outside this repository")
    parser.add_argument(
        "--arm", action="append", choices=["direct_lean", "search_assisted_lean", "morph_python", "morph_discourse", "morph_tex"],
        help="run selected evaluation arm(s); repeat to select several",
    )
    args = parser.parse_args()
    suite_path = BASE / ("pilot_cases_v1.json" if args.pilot else "cases_v1.json")
    manifest_path = BASE / "models.json"
    source_spec_path = ROOT / "docs" / "MORPH_SOURCE_SPEC.md"
    lock_path = BASE / ("pilot_frozen_v1.json" if args.pilot else "frozen_v1.json")
    if not suite_path.is_file():
        raise SystemExit("an explicitly frozen benchmark suite is required; no case suite is included")
    suite = json.loads(suite_path.read_text())
    manifest = json.loads(manifest_path.read_text())
    expected_status = "development_informed_pilot" if args.pilot else "independently_frozen"
    try:
        validate_suite(suite, expected_status)
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc
    try:
        lock = verify_frozen_inputs(suite_path, manifest_path, Path(__file__), lock_path, source_spec_path)
    except (OSError, ValueError, KeyError) as exc:
        raise SystemExit(str(exc)) from exc
    if lock.get("suite_status") != expected_status:
        raise SystemExit("frozen lock suite status does not match the selected benchmark")
    direct_mathlib = (LEAN_WORKSPACE / "Mathlib").is_dir() and (LEAN_WORKSPACE / "lake-manifest.json").is_file()
    consumer_mathlib = LEAN_WORKSPACE / ".lake" / "packages" / "mathlib"
    packages = LEAN_WORKSPACE / ".lake" / "packages"
    isolated_packages = not packages.is_symlink() and not consumer_mathlib.is_symlink()
    mathlib_root = LEAN_WORKSPACE if direct_mathlib else consumer_mathlib
    if not LEAN_WORKSPACE.is_dir() or not isolated_packages or not mathlib_root.is_dir():
        raise SystemExit("the pinned Lean workspace is unavailable or not isolated")
    if direct_mathlib:
        toolchain = (LEAN_WORKSPACE / "lean-toolchain").read_text().strip()
    else:
        toolchain_file = LEAN_WORKSPACE / "lean-toolchain"
        toolchain = toolchain_file.read_text().strip() if toolchain_file.is_file() else ""
    try:
        mathlib_commit = subprocess.run(
            ["git", "-C", str(mathlib_root), "rev-parse", "HEAD"],
            capture_output=True, text=True, check=True, timeout=10,
        ).stdout.strip()
    except (subprocess.SubprocessError, OSError):
        mathlib_commit = ""
    if mathlib_commit != PINNED_MATHLIB_COMMIT or toolchain != "leanprover/lean4:v4.35.0":
        raise SystemExit("Lean workspace does not match the pinned Mathlib commit and Lean toolchain")
    os.environ["MORPH_MATHLIB_DIR"] = str(LEAN_WORKSPACE)
    models = installed_models(manifest)
    if args.model:
        requested = set(args.model)
        unknown = requested - {m["tag"] for m in models}
        if unknown:
            raise SystemExit(f"model not in pinned local manifest: {sorted(unknown)}")
        models = [m for m in models if m["tag"] in requested]
    all_arms = ["direct_lean", "search_assisted_lean", "morph_python", "morph_discourse", "morph_tex"]
    arms = args.arm or all_arms
    if args.private_capture_dir:
        capture_resolved = args.private_capture_dir.expanduser().resolve()
        if capture_resolved == ROOT or ROOT in capture_resolved.parents:
            raise SystemExit("private capture directory must be outside the release candidate")
    else:
        capture_resolved = None
    control_results = run_control(suite, manifest["sampling"])
    if control_results["attempted"] and control_results["accepted"] != control_results["attempted"]:
        raise SystemExit(f"deterministic source controls failed: {control_results}")
    support_cache, support_preflight_seconds_by_arm = prepare_support(suite["cases"], arms)
    _SUPPORT_CACHE.clear()
    _SUPPORT_CACHE.update(support_cache)
    records: list[dict[str, Any]] = []
    summary = {
        "schema": "morph-local-benchmark-results-v1",
        "suite_id": suite["suite_id"],
        "benchmark_kind": expected_status,
        "suite_provenance": suite.get("provenance"),
        "suite_sha256": sha256(suite_path),
        "models_manifest_sha256": sha256(manifest_path),
        "source_spec_sha256": sha256(source_spec_path),
        "runner_sha256": sha256(Path(__file__)),
        "runner_sha256_by_arm": {arm: sha256(Path(__file__)) for arm in arms},
        "results_sha256": None,
        "runtime": manifest["runtime"],
        "model_digests": {m["tag"]: m["digest"] for m in models},
        "model_observations": {
            m["tag"]: {
                "manifest": {
                    k: m[k] for k in ("digest", "parameters", "quantization", "backend", "context_length", "capabilities_observed")
                },
                "installed_api": m["installed_api"],
                "runtime_state": m["runtime_state"],
            } for m in models
        },
        "case_count_per_arm": len(suite["cases"]),
        "arms_run": arms,
        "sampling": manifest["sampling"],
        "support_by_arm": {
            arm: {
                status: sum(_SUPPORT_CACHE[(case["id"], arm)]["status"] == status for case in suite["cases"]) * len(models)
                for status in ("supported", "unsupported", "unprobed", "preflight_error")
            } | {
                "denominator": len(suite["cases"]) * len(models),
            } for arm in arms
        },
        "support_preflight_seconds_by_arm": support_preflight_seconds_by_arm,
        "deterministic_controls": control_results,
        "not_attempted": {"proof_replay": True, "MORPH_independent_synthesis": True, "note": "All arms request model-generated proofs; MORPH consumes and checks its front-end output but does not independently synthesize a proof."},
        "certificate_rejection_suite": {"attempted": 0, "rejected": 0, "false_acceptances": 0, "status": "not run by this model benchmark"},
        "records": records,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    partial_path = args.output.with_suffix(args.output.suffix + ".partial")
    staging_path = args.output.with_suffix(args.output.suffix + ".staging")
    for model in models:
        for case in suite["cases"]:
            for arm in arms:
                record = evaluate_case(model, case, arm, manifest["sampling"], suite["cases"], capture_resolved)
                records.append(record)
                staging_path.write_text(json.dumps(summary, indent=2) + "\n")
                staging_path.replace(partial_path)
    summary["results_sha256"] = hashlib.sha256(
        json.dumps(records, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()
    staging_path.write_text(json.dumps(summary, indent=2) + "\n")
    staging_path.replace(args.output)
    partial_path.unlink(missing_ok=True)
    print(json.dumps({"output": args.output.name, "models": list(summary["model_digests"]), "cases": summary["case_count_per_arm"], "arms": len(arms), "records": len(records)}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
