#!/usr/bin/env bash
# Compiles the five Lean files of the note "A tangent-line proof for Alpoge's map" one at a time.
# Needs Lean 4 (leanprover/lean4:v4.35.0-rc3) and a Mathlib project (`lake env lean` must find Mathlib).
# Usage: bash lean/run_alpoge_note.sh   (from the repository root). Compare with the shipped lean/Alpoge*.out.
# (The Lean files of the companion note on Gao's maps are separate and are not touched by this script.)
cd "$(dirname "$0")/.."
for f in AlpogeJacobian AlpogeEquiv05 AlpogeGallagher AlpogeGao AlpogeCount; do
  echo "== $f"; lake env lean lean/$f.lean 2>&1 | grep -E "axioms|error|sorry"
done
