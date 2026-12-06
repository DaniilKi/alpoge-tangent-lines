#!/usr/bin/env bash
# Replay of the independent (second-agent) checks for "Fibre cardinalities of Gao's Keller-type maps".
# One script at a time, no parallelism. Each script prints PASS/FAIL and exits non-zero on failure.
# Measured on 6 December 2026: h_f4 3 s, h_f5 38 s, h_monodromy 46 s, h_curve --p11 10 s; each well under 1 GB.
# Usage:  bash run_all.sh            (second set only, about 2 minutes)
#         bash run_all.sh --orig     (also the paper's first set in orig/, about 90 s more)
set -u
cd "$(dirname "$0")"
mkdir -p logs
fail=0
run () {
  name="$1"; shift
  echo "== $name $*"
  if timeout 900 python -X utf8 "$name" "$@" > "logs/${name%.py}.log" 2>&1; then
    tail -n 1 "logs/${name%.py}.log"
  else
    echo "FAIL: $name (see logs/${name%.py}.log)"; fail=1
  fi
}
run h_f4.py
run h_f5.py
run h_monodromy.py
run h_curve.py --p11
if [ "${1:-}" = "--orig" ]; then
  echo "== orig/run_all.py"
  if (cd orig && timeout 900 python -X utf8 run_all.py > ../logs/orig_run_all.log 2>&1); then
    tail -n 1 logs/orig_run_all.log
  else
    echo "FAIL: orig/run_all.py"; fail=1
  fi
fi
if [ "$fail" = 0 ]; then echo "RESULT: PASS"; else echo "RESULT: FAIL"; exit 1; fi
