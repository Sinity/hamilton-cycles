#!/usr/bin/env bash
# Build the proof of Theorem 1.1 and check its axioms. Run `lake exe cache get` here first.
set -euo pipefail
cd "$(dirname "$0")"
if grep -rnE '\b(sorry|admit|native_decide|unsafe|axiom)\b' CubeCount RegularPieces | grep -v '#print axioms'; then exit 1; fi
lake build
out=$(lake env lean CubeCount/Check.lean)
printf '%s\n' "$out"
test "$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' <<< "$out")" = 7
echo "Theorem 1.1: all checks passed."
