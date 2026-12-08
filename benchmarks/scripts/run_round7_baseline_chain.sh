#!/bin/sh
# MORPH Round 7 frozen baseline chain (policy Suite A, pre-M1).
# preflight (Lean-side) -> pilot (10 problems) -> gate check -> full (40 problems).
# Models run sequentially; the resident 35B development model is never touched.
set -e
cd /Users/ada/opt/MORPH
echo "[chain] preflight start $(date -u +%FT%TZ)"
python3 benchmarks/scripts/preflight_baseline.py
echo "[chain] preflight OK; pilot start $(date -u +%FT%TZ)"
python3 benchmarks/scripts/run_frozen_baseline.py --stage pilot
python3 -c "
import json,sys
g=json.load(open('benchmarks/results/round07/baseline/runs/baseline_pilot/gate.json'))
print('[chain] gate passed=', g['passed'], flush=True)
sys.exit(0 if g['passed'] else 3)
"
echo "[chain] gate OK; full start $(date -u +%FT%TZ)"
python3 benchmarks/scripts/run_frozen_baseline.py --stage full
echo "[chain] all done $(date -u +%FT%TZ)"
