#!/usr/bin/env python3
"""Read-only audit of this Round 7 incremental replay's actual JSON evidence.

No runner/compiler imports, subprocesses, inference, or file writes.  Full is
the default; --phase pilot audits the already-completed 63-observation pilot.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import sys

AUDIT = Path('.morph_cache/continuity_audit_20261218')
BUNDLE = AUDIT / 'round7_current_replay_v2'
ARCHIVE = AUDIT / 'round7_archive'
RUNNER = Path('benchmarks/continuity_repair/replay_current_incremental.py')
MODELS = ('qwen3.5:4b', 'llama3.1:8b', 'qwen3.5:9b')
ARMS = ('C_morph_python', 'E_morph_discourse', 'D_morph_tex')
FRONTENDS = dict(zip(ARMS, ('python', 'discourse', 'tex')))
PILOT_IDS = ('T01', 'T19', 'T30', 'T35')
FP = 'aa684811d63f3450323b30e9ac40b908417512e00e02c87c2f854783d507e6e8'
LEAN = 'leanprover/lean4:v4.35.0'
MATHLIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'
RUNNER_SHA = '87d465aec40149848ddc95ae3b760edeec694b0ce8b74f9b08b69241af5b9c68'
LOCK_SHA = '0695f87031d9737e6a42dd42e355928602d4f8c3c9d47a1a1bd0b62327da5798'
PREFLIGHT_SHA = '6c80c779ffb16cf84a68ab24fb2caf63224d3fde2ee4c9942101794499821ee3'
PILOT_SHA = '4cd5f6ee7f5f3277f5a57dc7c5f42723d79503feee6885421b347dc79dbdd478'
ANCHORS = {
    AUDIT / 'round7_replay.json': 'fc127ba4211c304979c68ac92db7f8989e6b5c77abc32025a3ccb8adac898b64',
    AUDIT / 'round7_tex_extension_v2/full_results.json': 'de61b4317da59233be0a7d23e0c8e6d4bc767b0edca2e44f9d068ea50fb83912',
    AUDIT / 'round7_tex_extension_v2/manifest.json': '7aa1e4d3d80bce106cd939f48639ff1cde1649632ce041edda35727ab8a19e1f',
    ARCHIVE / 'benchmarks/frozen/reference_suite_v1.json': '594dc86e9d73bd53f0921ad162111563314d5d6d95da1e14cb876283132bfff9',
    ARCHIVE / 'benchmarks/frozen/reference_statements_v1.json': 'bebf4a64ca00f2d8475224d98e1256c8f0a6bb177c68e09920d757ddf385cdea',
    BUNDLE / 'snapshot/snapshot_manifest.json': '475ddbffd1627967c0def791823058a6c2ca5a6ce3e8a623d9b5c3610718ac66',
    BUNDLE / 'preflight_manifest.json': PREFLIGHT_SHA,
    BUNDLE / 'pilot_replay_results.json': PILOT_SHA,
}
POLICY = {
    'compiler_verify': True, 'max_local_repairs': 2,
    'per_lean_invocation_timeout_seconds': 45, 'external_audit_timeout_seconds': 45,
    'native_precheck_timeout_seconds': 45,
    'timeout_binding': 'verify_lean_code(timeout_seconds=45), same for every compiler snapshot',
    'direct_added_imports': [], 'proof_or_target_injection': False,
}
INFRA = re.compile(r'timed?\s*out|timeout|PermissionError|Operation not permitted|FileNotFoundError|OSError|No such file or directory|lake.*not found|Cannot allocate memory|Killed', re.I)


class AuditFailure(Exception):
    pass


def require(condition, message):
    if not condition:
        raise AuditFailure(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()


def read_json(path, expected_sha=None):
    raw = path.read_bytes()
    if expected_sha is not None:
        require(sha(raw) == expected_sha, f'File hash changed: {path}')
    return json.loads(raw), sha(raw)


def key(row):
    return row['model'], row['arm'], row['id'], row['turn']


def accepted_old(version):
    if not isinstance(version, dict):
        return False
    if 'accepted' in version:
        return bool(version['accepted'])
    audited = version.get('audit')
    return isinstance(audited, dict) and bool(audited.get('accepted'))


def frozen_inputs(r908, d180, problems):
    require(len(r908['replays']) == 908 and all(r.get('completed') is True for r in r908['replays']), 'Original replay is incomplete')
    require(len(d180['records']) == 180 and len(d180['completed_cells']) == 120, 'Original D extension is incomplete')
    require(r908['policy'] == POLICY, 'Original evaluation policy differs')
    inputs = {}
    for r in r908['replays'] + d180['records']:
        if r['arm'] not in ARMS:
            continue
        k = key(r)
        require(k not in inputs and r['model'] in MODELS and r['id'] in problems and type(r['turn']) is int and r['turn'] in (0, 1), f'Invalid original identity: {k}')
        inputs[k] = {
            'source_sha256': r['source_sha256'], 'response_sha256': r['response_sha256'],
            'request_sha256': r['request_key'] if r['arm'] == 'D_morph_tex' else r['request_sha256'],
            'v080_accepted': accepted_old(r.get('versions', {}).get('v080')),
            'prev_current_accepted': accepted_old(r.get('versions', {}).get('current')),
        }
    require(len(inputs) == 634, 'Expected 634 immutable MORPH observations')
    for model in MODELS:
        for arm in ARMS:
            require({k[2] for k in inputs if k[:2] == (model, arm) and k[3] == 0} == set(problems), f'Original turn-0 denominator incomplete: {model}/{arm}')
    return inputs


def cache_acceptance(compiled, binding):
    require(isinstance(compiled, dict), 'Cache compiled value is not an object')
    if binding['source_sha256'] == sha(b''):
        require(compiled.get('status') == 'output_extraction', 'Empty source was evaluated as proof')
        return False, None
    require(compiled.get('compiler_sha256_before') == FP == compiled.get('compiler_sha256_after'), 'Cache compiler identity differs')
    emitted = compiled.get('emitted_lean')
    require(isinstance(emitted, str) and sha(emitted.encode()) == compiled.get('emitted_sha256'), 'Cache emitted Lean hash differs')
    times = compiled.get('verifier_timeouts_seconds')
    require(isinstance(times, list) and all(type(t) is int and t == 45 for t in times), 'Cache verifier budget differs')
    repairs = compiled.get('local_repairs')
    require(repairs is None or (type(repairs) is int and 0 <= repairs <= 2), 'Cache repair budget differs')
    for diagnostic in compiled.get('diagnostics', []):
        require('TIMEOUT' not in str(diagnostic.get('code', '')).upper() and not INFRA.search(str(diagnostic.get('message', ''))), 'Infrastructure failure included as benchmark outcome')
    audit = compiled.get('audit')
    for check in (audit or {}).get('checks', []):
        require(not INFRA.search(str(check.get('error') or '')), 'Audit timeout/infrastructure failure included')
    if compiled.get('status') != 'PROVED':
        return False, None
    require(compiled.get('statement_preserved') is True and emitted.strip() and isinstance(compiled.get('name'), str) and compiled['name'].strip(), 'PROVED observation lacks preserved named theorem')
    require(times and type(repairs) is int and 0 <= repairs <= 2 and isinstance(audit, dict), 'PROVED observation lacks verifier/audit evidence')
    variant = audit.get('variant')
    if variant is None:
        return False, None
    require(type(variant) is int and 0 <= variant < 1 + len(binding['expected'].get('variants', [])), 'Audit variant outside frozen targets')
    matches = [c for c in audit.get('checks', []) if type(c.get('variant')) is int and c['variant'] == variant]
    require(len(matches) == 1, 'Audit variant has missing/duplicate checks')
    selected = matches[0]
    return all(selected.get(flag) is True for flag in ('kernel', 'exact', 'clean')), selected


def summarize(rows):
    tables = {}
    for model in MODELS:
        tables[model] = {}
        for arm in ARMS:
            subset = [r for r in rows if (r['model'], r['arm']) == (model, arm)]
            cells = defaultdict(list)
            for row in subset:
                cells[row['id']].append(row)
            table = {'cells': len(cells), 'attempts': len(subset)}
            for mode, total_name, comparison_name in (
                ('first', 'first_pass_t0', 'first_pass_t0'),
                ('union', 'historical_retry_union_NOT_fresh_pass2', 'stored_union'),
            ):
                successes = {}
                for version, field in (('v080', 'v080_accepted'), ('prev_current', 'prev_current_accepted'), ('new_current', 'new_current_accepted')):
                    successes[version] = {cid for cid, rs in cells.items() if any(r[field] for r in rs if mode == 'union' or r['turn'] == 0)}
                table[total_name] = {v: len(s) for v, s in successes.items()}
                for old in ('v080', 'prev_current'):
                    before, after = successes[old], successes['new_current']
                    table[f'vs_{old}_{comparison_name}'] = {
                        'overlap_both_pass': len(before & after),
                        'gains': sorted(after - before), 'losses': sorted(before - after),
                    }
            tables[model][arm] = table
    return tables


def audit_records(root, phase, result, inputs, problems, statements, snapshot):
    selected = {k: v for k, v in inputs.items() if phase == 'full' or k[2] in PILOT_IDS}
    rows = result['records']
    require(len(rows) == len(selected) == (634 if phase == 'full' else 63), 'Result observation count differs')
    require(len({key(r) for r in rows}) == len(rows) and {key(r) for r in rows} == set(selected), 'Missing, duplicate, or substituted result identities')
    cache = {}
    for row in rows:
        k = key(row)
        for field, value in selected[k].items():
            require(row.get(field) == value, f'Original field changed: {k}/{field}')
        problem = problems[k[2]]
        require(row['family'] == problem['family'] and row['held_out'] == problem['held_out'], f'Case metadata changed: {k}')
        binding = {
            'frontend': FRONTENDS[k[1]], 'source_sha256': row['source_sha256'],
            'tex_statement': problem['tex_statement'], 'expected': statements[k[2]],
            'compiler_fp': FP, 'helper_sha256': snapshot['helper_sha256'],
            'auditor_sha256': snapshot['auditor_sha256'], 'auditor_support_sha256': snapshot['auditor_support_sha256'],
            'lean_toolchain': LEAN, 'mathlib_revision': MATHLIB, 'policy': POLICY,
        }
        ckey = sha(canonical(binding))
        require(row['eval_cache_key'] == ckey, f'Cache identity differs: {k}')
        if ckey not in cache:
            envelope, _ = read_json(root / BUNDLE / 'eval_cache' / f'{ckey}.json')
            require(envelope.get('schema') == 'morph-replay-cache-entry-v2' and envelope.get('cache_key') == ckey and envelope.get('binding') == binding, f'Cache envelope unbound: {ckey}')
            compiled = envelope['compiled']
            accepted, check = cache_acceptance(compiled, binding)
            require(compiled.get('accepted') is accepted, f'Cache acceptance contradicts evidence: {ckey}')
            cache[ckey] = (compiled, accepted, check)
        compiled, accepted, check = cache[ckey]
        require(row['new_current_accepted'] is accepted and row['new_status'] == compiled['status'], f'Result acceptance differs from cache: {k}')
        require(row.get('matched_variant') == ((compiled.get('audit') or {}).get('variant') if check else None), f'Result variant differs: {k}')
        for flag in ('kernel', 'exact', 'clean'):
            require(row[flag] is bool(check and check.get(flag)), f'Result {flag} differs: {k}')
    require(result['per_model_arm_tables'] == summarize(rows), 'Reported tables differ from independently recomputed first-pass/stored-union sets')
    return {'observations': len(rows), 'unique_cache_entries': len(cache), 'accepted_attempts': sum(r['new_current_accepted'] for r in rows)}


def audit(root, phase):
    data = {rel: read_json(root / rel, digest)[0] for rel, digest in ANCHORS.items()}
    require(sha((root / RUNNER).read_bytes()) == RUNNER_SHA, 'Runner differs from reviewed execution')
    require(sha((root / BUNDLE / 'frozen_helpers/check_round7_lock.py').read_bytes()) == LOCK_SHA, 'Frozen input checker differs')
    snapshot = data[BUNDLE / 'snapshot/snapshot_manifest.json']
    require(snapshot['source_fingerprint'] == FP, 'Candidate compiler differs')
    snap_dir = root / BUNDLE / 'snapshot'
    actual_files = {str(p.relative_to(snap_dir)): sha(p.read_bytes()) for p in snap_dir.rglob('*') if '.morph_cache' not in p.relative_to(snap_dir).parts and p.is_file() and p.name != 'snapshot_manifest.json'}
    require(actual_files == snapshot['files_sha256'], 'Frozen compiler/helper file inventory differs')
    fp_material = ''.join(f'{p}:{digest}\n' for p, digest in sorted(actual_files.items()) if p.startswith('src/') and p.endswith('.py'))
    require(sha(fp_material.encode()) == FP, 'Recomputed compiler fingerprint differs')
    runtime_link = snap_dir / '.morph_cache'
    require(runtime_link.is_symlink() and runtime_link.resolve() == (root / BUNDLE / 'runtime_cache').resolve(), 'Runtime cache mapping differs')
    pf = data[BUNDLE / 'preflight_manifest.json']
    pilot = data[BUNDLE / 'pilot_replay_results.json']
    require(pf['passed'] is True and pf['runner_sha256'] == RUNNER_SHA and pf['snapshot_source_fingerprint'] == FP and pf['check_round7_lock_sha256'] == LOCK_SHA, 'Preflight bindings differ')
    require(pf['round7_lock_report']['ok'] is True and pf['round7_lock_report']['source_inventory_sha256'] == '90b7cddedc0251641c2cee9404b06810a71dc586e67de7df9088f5e90142f743', 'Preflight original-input inventory differs')
    for name, value in [('original_attempts_verified', 908), ('d_attempts_verified', 180), ('incremental_attempts', 634), ('unique_nonempty_compiler_inputs', 575)]:
        require(pf['round7_lock_report'][name] == value, f'Preflight count differs: {name}')
    if phase == 'full':
        result, result_sha = read_json(root / BUNDLE / 'full_replay_results.json')
        review, _ = read_json(root / BUNDLE / 'pilot_review.json')
        require(review.get('decision') == 'proceed_full_replay' and review.get('preflight_manifest_sha256') == PREFLIGHT_SHA and review.get('pilot_results_sha256') == PILOT_SHA and isinstance(review.get('findings'), str) and review['findings'].strip(), 'Full result lacks matching pilot review')
    else:
        result, result_sha = pilot, PILOT_SHA
    for label, value in [('pilot', pilot), (phase, result)]:
        require(value['runner_sha256_start'] == RUNNER_SHA == value['runner_sha256_end'] and value['preflight_manifest_sha256'] == PREFLIGHT_SHA and value['check_round7_lock_sha256'] == LOCK_SHA and value['snapshot_source_fingerprint'] == FP, f'{label} execution bindings differ')
        require(value['live_environment'] == pf['live_environment'] and value['live_environment']['lean_toolchain'] == LEAN and value['live_environment']['mathlib_revision'] == MATHLIB, f'{label} environment differs')
        require(value['new_llm_calls'] == 0 and value['comparison_kind'] == 'same_saved_response_compiler_replay_only', f'{label} claims a different experiment')
        require(value['reused_native_direct_counts'] == {'A_direct_lean': 232, 'B_assisted_lean': 222}, f'{label} Direct evidence reuse differs')
        require(value['baseline_meta'] == pf['baseline_meta'], f'{label} historical metadata differs')
        for endpoint in ('start', 'end'):
            runtime = value[f'runtime_cache_inventory_{endpoint}']
            require(runtime['symlink_verified'] is True and runtime['symlink_path'] == pf['runtime_cache_inventory']['symlink_path'] and runtime['symlink_target'] == pf['runtime_cache_inventory']['symlink_target'], f'{label} runtime mapping differs at {endpoint}')
    require(result['schema'] == f'round7-current-incremental-replay-{phase}-v2', 'Result schema/phase differs')
    problems = {p['id']: p for p in data[ARCHIVE / 'benchmarks/frozen/reference_suite_v1.json']['problems']}
    require(list(problems) == [f'T{i:02}' for i in range(1, 41)], 'Original case order differs')
    statements = data[ARCHIVE / 'benchmarks/frozen/reference_statements_v1.json']['statements']
    inputs = frozen_inputs(data[AUDIT / 'round7_replay.json'], data[AUDIT / 'round7_tex_extension_v2/full_results.json'], problems)
    stats = audit_records(root, phase, result, inputs, problems, statements, snapshot)
    fresh, hits = result['compiled_fresh'], result['cache_hits']
    require(type(fresh) is int and type(hits) is int and fresh >= 0 and hits >= 0 and fresh + hits <= stats['observations'], 'Invalid execution counters')
    require(pilot['compiled_fresh'] == 0 and pilot['cache_hits'] == 63, 'Reviewed cache-only pilot was changed')
    if phase == 'full':
        unique_nonempty = {(k[1], k[2], v['source_sha256']) for k, v in inputs.items() if v['source_sha256'] != sha(b'')}
        pilot_keys = {k for k in unique_nonempty if k[1] in PILOT_IDS}
        require(fresh <= len(unique_nonempty - pilot_keys), 'Fresh compilations exceed inputs not already covered by pilot')
    return {'ok': True, 'phase': phase, 'result_sha256': result_sha, 'runner_sha256': RUNNER_SHA, 'compiler_fingerprint': FP, **stats, 'new_llm_calls': 0, 'compiled_fresh_reported': fresh, 'cache_hits_reported': hits, 'tables_independently_recomputed': True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--phase', choices=('pilot', 'full'), default='full')
    args = parser.parse_args()
    try:
        report = audit(args.root.resolve(), args.phase)
    except (AuditFailure, OSError, KeyError, TypeError, ValueError) as exc:
        print(json.dumps({'ok': False, 'phase': args.phase, 'error': f'{type(exc).__name__}: {exc}'}, ensure_ascii=False))
        return 1
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0


if __name__ == '__main__':
    sys.exit(main())
