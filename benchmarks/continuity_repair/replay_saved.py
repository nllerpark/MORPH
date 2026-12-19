#!/usr/bin/env python3
"""Audit/replay Round 7 saved responses. This program has no inference client.

Default: inventory only. --replay requires explicit compiler snapshots and a
pinned Lean workspace; it never changes saved responses or historical scores.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import importlib.util
import inspect
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

REL_RUN = Path('benchmarks/results/round07/baseline/runs/baseline_full')
DIRECT = {'A_direct_lean', 'B_assisted_lean'}
FRONTEND = {'C_morph_python': 'python', 'D_morph_tex': 'tex', 'E_morph_discourse': 'discourse'}
ALIASES = {'lean': {'', 'lean', 'lean4', 'lean+'}, 'python': {'', 'python', 'python3', 'py'},
           'discourse': {'', 'discourse', 'morph'}, 'tex': {'', 'tex', 'latex'}}
FORBIDDEN = re.compile(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|run_elab|elab|macro|syntax|include_str|IO)\b')
COMPILE_TIMEOUT = 45
POLICY = {'compiler_verify': True, 'max_local_repairs': 2,
          'per_lean_invocation_timeout_seconds': COMPILE_TIMEOUT,
          'external_audit_timeout_seconds': COMPILE_TIMEOUT,
          'native_precheck_timeout_seconds': COMPILE_TIMEOUT,
          'timeout_binding': 'verify_lean_code(timeout_seconds=45), same for every compiler snapshot',
          'direct_added_imports': [], 'proof_or_target_injection': False}

def digest(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()

def canonical(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()

def source_fingerprint(root):
    paths = sorted((root / 'src').rglob('*.py'))
    if not paths:
        raise RuntimeError('Compiler snapshot has no Python source: ' + str(root))
    return digest(''.join(f'{p.relative_to(root)}:{digest(p.read_bytes())}\n' for p in paths).encode())

def bind_verifier_timeout(verifier, observed):
    signature = inspect.signature(verifier)
    if 'timeout_seconds' not in signature.parameters:
        raise RuntimeError('Verifier does not expose timeout_seconds')
    def pinned_verify(*args, **kwargs):
        bound = signature.bind(*args, **kwargs)
        bound.arguments['timeout_seconds'] = COMPILE_TIMEOUT
        observed.append(COMPILE_TIMEOUT)
        return verifier(*bound.args, **bound.kwargs)
    return pinned_verify

def unwrap(text: str, language: str) -> tuple[str, str]:
    """Normalize packaging only: never inject imports, a type, or a proof."""
    matches = list(re.finditer(r'```([A-Za-z0-9_+.-]*)[ \t]*\n(.*?)```', text, re.S))
    if not matches:
        return ('', 'malformed_fence') if '```' in text else (text.strip(), 'raw')
    if len(matches) != 1:
        return '', 'ambiguous_fences'
    label = matches[0].group(1).lower()
    if label not in ALIASES[language]:
        return '', 'wrong_language'
    return matches[0].group(2).strip(), 'fenced:' + (label or 'untyped')

def artifact(archive: Path, relative: str) -> Path:
    candidate = (archive / relative).resolve()
    if not candidate.is_relative_to(archive.resolve()):
        raise ValueError('Artifact escapes archive: ' + relative)
    if not candidate.is_file():
        raise FileNotFoundError(candidate)
    return candidate

def load_attempts(archive: Path):
    seen = set()
    for line in (archive / REL_RUN / 'rows.jsonl').read_text().splitlines():
        row = json.loads(line)
        key = (row['model'], row['arm'], row['id'], row['turn'])
        if key in seen:
            raise ValueError('Duplicate saved attempt: ' + repr(key))
        seen.add(key)
        response_path = row['artifacts'].get('response')
        source_path = row['artifacts'].get('source')
        response = artifact(archive, response_path).read_bytes().decode('utf-8') if response_path else ''
        historical = artifact(archive, source_path).read_bytes().decode('utf-8') if source_path else ''
        language = 'lean' if row['arm'] in DIRECT else FRONTEND[row['arm']]
        source, packaging = unwrap(response, language)
        yield row, response, historical, source, packaging

def inventory(attempts):
    groups = defaultdict(list)
    for row, response, historical, source, packaging in attempts:
        groups[row['model'], row['arm']].append((row, response, historical, source, packaging))
    output = []
    for (model, arm), items in sorted(groups.items()):
        cells = defaultdict(list)
        for x in items:
            cells[x[0]['id']].append(x[0])
        output.append({'model': model, 'arm': arm, 'cells': len(cells), 'saved_attempts': len(items),
            'historical_verified_cells': sum(any(r['outcome']['verified'] for r in rs) for rs in cells.values()),
            'historical_comparable_cells': sum(any(r['outcome']['comparable_certified'] for r in rs) for rs in cells.values()),
            'packaging_counts': dict(Counter(x[4] for x in items)),
            'packaging_changed_attempts': [dict(id=r['id'], turn=r['turn'], mode=p,
                historical_source_sha256=digest(h.encode()), normalized_source_sha256=digest(s.encode()))
                for r, _, h, s, p in items if h.strip() != s.strip()]})
    return output

def worker(payload):
    """Fresh process per compiler keeps old/current Python modules isolated."""
    tree = Path(payload['compiler']).resolve()
    before = source_fingerprint(tree)
    if before != payload['compiler_sha256']:
        raise RuntimeError('Worker compiler fingerprint differs from sealed input')
    if digest(payload['source'].encode()) != payload['source_sha256']:
        raise RuntimeError('Worker proof source hash mismatch')
    if digest(payload['statement'].encode()) != payload['statement_sha256']:
        raise RuntimeError('Worker TeX statement hash mismatch')
    sys.path.insert(0, str(tree))
    os.environ['MORPH_MATHLIB_DIR'] = payload['workspace']
    os.environ['MORPH_LEAN_WORKSPACE'] = payload['workspace']
    from src.morph import pipeline
    if Path(pipeline.__file__).resolve() != tree / 'src/morph/pipeline.py':
        raise RuntimeError('Imported compiler is not the requested snapshot')
    original_verify = pipeline.verify_lean_code
    if Path(inspect.getsourcefile(original_verify)).resolve() != tree / 'src/morph/backend/verifier.py':
        raise RuntimeError('Imported verifier is not the requested snapshot')
    verifier_timeouts = []
    # Runtime adapter binds the existing verifier API. Source files stay intact.
    pipeline.verify_lean_code = bind_verifier_timeout(original_verify, verifier_timeouts)
    compiler = pipeline.MorphCompiler(tree, profile='lean-mathlib')
    if Path(compiler.env_info.workspace_dir).resolve() != Path(payload['workspace']).resolve():
        raise RuntimeError('Compiler resolved a different Lean workspace')
    r = compiler.compile_and_verify(
        proof_source=payload['source'], proof_frontend=payload['frontend'],
        statement_source=payload['statement'], statement_frontend='tex',
        verify=True, max_local_repairs=2)
    if any(d.code == 'TOOLCHAIN_UNAVAILABLE' for d in r.diagnostics):
        raise RuntimeError('Lean toolchain unavailable; not a benchmark failure')
    after = source_fingerprint(tree)
    if after != before:
        raise RuntimeError('Compiler files changed during worker execution')
    return {'status': r.status.value, 'lean': r.lean_code or '',
            'name': r.ir.theorem_name if r.ir else None,
            'local_repairs': len(r.repairs_applied),
            'diagnostics': [dict(code=d.code, message=d.message) for d in r.diagnostics],
            'statement_preserved': bool(r.statement_check and r.statement_check.preserved),
            'compiler_sha256_before': before, 'compiler_sha256_after': after,
            'verifier_timeouts_seconds': verifier_timeouts}

def compile_saved(tree, workspace, frontend, statement, source, compiler_sha256):
    payload = dict(compiler=str(tree), workspace=str(workspace), frontend=frontend,
                   statement=statement, source=source, compiler_sha256=compiler_sha256,
                   source_sha256=digest(source.encode()), statement_sha256=digest(statement.encode()))
    p = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--worker'],
                       input=json.dumps(payload), text=True, capture_output=True,
                       cwd=tree, timeout=400, check=False)
    if p.returncode:
        raise RuntimeError(p.stderr[-2000:])
    return json.loads(p.stdout)

def load_auditor(root):
    sys.path.insert(0, str(root))
    spec = importlib.util.spec_from_file_location('round7_shared_auditor', root / 'benchmarks/run_support_probes.py')
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    if not callable(getattr(mod, 'source_fingerprint', None)):
        raise RuntimeError('Shared auditor has no source_fingerprint helper')
    from src.morph.reverse import lean_environment
    if Path(lean_environment.__file__).resolve() != root.resolve() / 'src/morph/reverse/lean_environment.py':
        raise RuntimeError('Independent checker imported from the wrong tree')
    return mod

def native_precheck(source, workspace, timeout):
    if FORBIDDEN.search(source):
        return {'ok': False, 'reason': 'forbidden_source'}
    # Source receives no imports or expected type in this precheck.
    try:
        p = subprocess.run(['lake', 'env', 'lean', '--stdin'], input=source, text=True,
                           capture_output=True, cwd=workspace, timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        return {'ok': False, 'reason': 'verification_timeout', 'timeout_seconds': timeout}
    return {'ok': p.returncode == 0, 'rc': p.returncode, 'error': (p.stdout + p.stderr)[-1600:] if p.returncode else ''}

def named_declaration(source, root):
    # The existing single-public-theorem resolver handles namespace scopes.
    sys.path.insert(0, str(root / 'benchmarks'))
    import run_local
    return run_local._generated_declaration(source, None)

def audit_variants(source, name, entry, workspace, auditor):
    from src.morph.reverse import lean_environment
    def pinned_extract(*args, **kwargs):
        kwargs['timeout'] = COMPILE_TIMEOUT
        return lean_environment.extract_declarations(*args, **kwargs)
    checks = []
    for variant_index, target in enumerate([entry['primary'], *entry.get('variants', [])]):
        a = auditor.audit_statement(source, name, target, workspace, 'lean-mathlib', [], extract=pinned_extract)
        clean = {k: sorted(v) if isinstance(v, set) else v for k, v in a.items()}
        checks.append({'variant': variant_index, **clean})
        if a['kernel'] and a['exact'] and a['clean']:
            return {'accepted': True, 'variant': variant_index, 'checks': checks}
    return {'accepted': False, 'checks': checks}

def atomic_write(path, payload):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_suffix(path.suffix + '.tmp')
    temp.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + '\n')
    temp.replace(path)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--archive', type=Path)
    ap.add_argument('--out', type=Path)
    ap.add_argument('--replay', action='store_true')
    ap.add_argument('--compiler', action='append', default=[], help='label=/absolute/snapshot')
    ap.add_argument('--workspace', type=Path)
    ap.add_argument('--auditor-root', type=Path)
    ap.add_argument('--models', nargs='*')
    ap.add_argument('--arms', nargs='*')
    ap.add_argument('--case-ids', nargs='*')
    ap.add_argument('--max-attempts', type=int)
    ap.add_argument('--worker', action='store_true', help=argparse.SUPPRESS)
    a = ap.parse_args()
    if a.worker:
        print(json.dumps(worker(json.load(sys.stdin))))
        return
    if a.archive is None or a.out is None:
        ap.error('--archive and --out are required')
    if a.out.resolve().is_relative_to(a.archive.resolve()):
        ap.error('--out must be outside the immutable historical archive')
    attempts = list(load_attempts(a.archive))
    suite = json.loads((a.archive / 'benchmarks/frozen/reference_suite_v1.json').read_text())
    statements = json.loads((a.archive / 'benchmarks/frozen/reference_statements_v1.json').read_text())['statements']
    problems = {p['id']: p for p in suite['problems']}
    result = {'schema': 'round7-saved-response-offline-audit-v1', 'new_inference_calls': 0,
              'archive': str(a.archive.resolve()), 'historical_scores_unchanged': True,
              'comparison_kind': 'saved_response_replay_not_independent_generation', 'policy': POLICY,
              'inventory': inventory(attempts), 'replays': []}
    if not a.replay:
        atomic_write(a.out, result)
        print(json.dumps({'inventory_written': str(a.out), 'attempts': len(attempts)}))
        return
    if not a.workspace or not a.auditor_root or not a.compiler:
        ap.error('--replay requires --workspace, --auditor-root, --compiler')
    auditor = load_auditor(a.auditor_root)
    compiler_pairs = [(v.split('=', 1)[0], Path(v.split('=', 1)[1]).resolve()) for v in a.compiler]
    result['compiler_fingerprints'] = {label: auditor.source_fingerprint(tree) for label, tree in compiler_pairs}
    result['auditor_sha256'] = digest((a.auditor_root / 'src/morph/reverse/lean_environment.py').read_bytes())
    result['auditor_support_sha256'] = digest((a.auditor_root / 'benchmarks/run_support_probes.py').read_bytes())
    result['auditor_dependency_fingerprint'] = source_fingerprint(a.auditor_root)
    result['utility_sha256'] = digest(Path(__file__).read_bytes())
    result['suite_sha256'] = digest((a.archive / 'benchmarks/frozen/reference_suite_v1.json').read_bytes())
    result['statements_sha256'] = digest((a.archive / 'benchmarks/frozen/reference_statements_v1.json').read_bytes())
    result['workspace'] = str(a.workspace.resolve())
    result['toolchain'] = (a.workspace / 'lean-toolchain').read_text().strip()
    result['mathlib_revision'] = subprocess.check_output(['git', '-C', str(a.workspace), 'rev-parse', 'HEAD'], text=True).strip()
    if result['mathlib_revision'] != '56a005855ea17e0b0958f73ec801ae140b0a1679':
        raise RuntimeError('Workspace is not the required pinned Mathlib revision')
    if result['toolchain'] != 'leanprover/lean4:v4.35.0':
        raise RuntimeError('Workspace is not the required pinned Lean version')
    result['cache'] = {}
    if a.out.exists():
        prior = json.loads(a.out.read_text())
        if prior.get('invalidated_by_source_change'):
            raise RuntimeError('Prior replay was invalidated by source changes; review before a fresh output')
        for key in ('schema', 'archive', 'policy', 'compiler_fingerprints', 'auditor_sha256',
                    'auditor_support_sha256', 'auditor_dependency_fingerprint',
                    'utility_sha256', 'suite_sha256', 'statements_sha256', 'workspace',
                    'toolchain', 'mathlib_revision'):
            if prior.get(key) != result.get(key):
                raise RuntimeError('Refusing to mix replay provenance: ' + key)
        result['replays'] = prior['replays']
        result['cache'] = prior.get('cache', {})
    done = {(x['model'], x['arm'], x['id'], x['turn']): x for x in result['replays']}
    filtered = [x for x in attempts if (not a.models or x[0]['model'] in a.models)
                and (not a.arms or x[0]['arm'] in a.arms) and (not a.case_ids or x[0]['id'] in a.case_ids)]
    if a.max_attempts:
        filtered = filtered[:a.max_attempts]
    for row, response, historical, source, packaging in filtered:
        item = {k: row[k] for k in ('model', 'arm', 'id', 'turn')}
        item.update(response_sha256=digest(response.encode()), source_sha256=digest(source.encode()),
                    historical_source_sha256=digest(historical.encode()), request_sha256=digest(canonical(row['request'])),
                    packaging=packaging, historical_outcome=row['outcome'], versions={})
        key = tuple(row[k] for k in ('model', 'arm', 'id', 'turn'))
        if key in done:
            previous = done[key]
            for field in ('response_sha256', 'source_sha256', 'historical_source_sha256', 'request_sha256'):
                if previous[field] != item[field]:
                    raise RuntimeError('Saved input changed: ' + repr(key))
            if previous.get('completed'):
                continue
            item = previous
        else:
            result['replays'].append(item)
            done[key] = item
        item.pop('fatal_error', None)
        if not source:
            item['error'] = packaging
        elif row['arm'] in DIRECT:
            # One native evaluation: compiler versions do not affect Direct.
            try:
                native = native_precheck(source, a.workspace, COMPILE_TIMEOUT)
                item['native_precheck'] = native
                if native['ok']:
                    name, status = named_declaration(source, a.auditor_root)
                    item['declaration'] = {'name': name, 'status': status}
                    if name:
                        # An unqualified generated name is qualified by a namespace
                        # around its unchanged declaration, not by a target-type wrapper.
                        if '.' not in name:
                            import run_local
                            imports, body = run_local._move_leading_imports(source)
                            source = '\n'.join(imports) + '\nnamespace Round7ReplayCandidate\n' + body + '\nend Round7ReplayCandidate\n'
                            name = 'Round7ReplayCandidate.' + name
                        item['audit'] = audit_variants(source, name, statements[row['id']], a.workspace, auditor)
            except Exception as exc:
                item['fatal_error'] = type(exc).__name__ + ': ' + str(exc)
                atomic_write(a.out, result)
                raise
        else:
            for label, tree in compiler_pairs:
                if label in item['versions']:
                    continue
                cache_key = digest(canonical({'source': source, 'statement': problems[row['id']]['tex_statement'],
                    'frontend': FRONTEND[row['arm']], 'compiler': result['compiler_fingerprints'][label],
                    'auditor': result['auditor_sha256'], 'expected': statements[row['id']],
                    'policy': POLICY}))
                try:
                    if cache_key in result['cache']:
                        item['versions'][label] = {**result['cache'][cache_key], 'reused_identical_compilation': True}
                    else:
                        compiled = compile_saved(tree, a.workspace, FRONTEND[row['arm']], problems[row['id']]['tex_statement'], source,
                                                 result['compiler_fingerprints'][label])
                        emitted = compiled.pop('lean')
                        compiled['emitted_sha256'] = digest(emitted.encode())
                        if compiled['status'] == 'PROVED' and emitted and compiled['name']:
                            compiled['audit'] = audit_variants(emitted, 'MorphGenerated.' + compiled['name'], statements[row['id']], a.workspace, auditor)
                        result['cache'][cache_key] = compiled
                        item['versions'][label] = compiled
                except Exception as exc:
                    item['fatal_error'] = {'compiler': label, 'error': type(exc).__name__ + ': ' + str(exc)}
                    atomic_write(a.out, result)
                    raise
                atomic_write(a.out, result)
        item['completed'] = True
        atomic_write(a.out, result)
        print(json.dumps({'completed_attempts': len(result['replays']), **{k: item[k] for k in ('model', 'arm', 'id', 'turn')}}), flush=True)
    for label, tree in compiler_pairs:
        if auditor.source_fingerprint(tree) != result['compiler_fingerprints'][label]:
            result['invalidated_by_source_change'] = label
            atomic_write(a.out, result)
            raise RuntimeError('Compiler source changed during replay: ' + label)
    if source_fingerprint(a.auditor_root) != result['auditor_dependency_fingerprint']:
        result['invalidated_by_source_change'] = 'auditor'
        atomic_write(a.out, result)
        raise RuntimeError('Auditor dependencies changed during replay')
    if digest((a.auditor_root / 'benchmarks/run_support_probes.py').read_bytes()) != result['auditor_support_sha256']:
        result['invalidated_by_source_change'] = 'auditor_support'
        atomic_write(a.out, result)
        raise RuntimeError('Auditor support runner changed during replay')
    result['all_source_fingerprints_verified_at_end'] = True
    atomic_write(a.out, result)

if __name__ == '__main__':
    main()
