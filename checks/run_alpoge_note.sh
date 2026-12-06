#!/usr/bin/env bash
# Runs the exact checks of the note "A tangent-line proof for Alpoge's map" one at a time. Needs Python 3, sympy, python-flint.
# Usage: bash checks/run_alpoge_note.sh   (the checks of the companion note on Gao's maps, run_all.sh, are separate)
# c03_gao_cofactor.py writes gao_cofactor.txt into the current folder (not part of the repository).
cd "$(dirname "$0")"
rc=0
for f in c03_flint c03_equiv05_cert c03_gallagher_seed c03_gao_cofactor c03_gao_identities c03_fibres_groebner; do
  echo "== $f"; timeout 900 python -X utf8 $f.py | tail -n 3; [ ${PIPESTATUS[0]} -eq 0 ] || { echo "FAILED $f"; rc=1; }
done
exit $rc
