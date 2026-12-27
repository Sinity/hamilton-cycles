#!/usr/bin/env bash
# Compile both Lean files in a fresh directory and check the axioms of every
# statement listed in Section 5 of the paper.
# Usage: ./check.sh MATHLIB     (a Mathlib 4.37.1 checkout with its cache)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mathlib=${1:?usage: check.sh MATHLIB}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp "$here"/TourRank.lean "$here"/TourLoss.lean "$tmp"
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' "$tmp"/*.lean; then echo "forbidden word"; exit 1; fi
names="sum_prod_rank_le weight_sum_le sum_uniform_le_one isPathFrom_order mgf avg_abs_loss_le"
{ echo "import TourLoss"; for t in $names; do echo "#print axioms TourRank.$t"; done; } > "$tmp/Axioms.lean"
cd "$mathlib"
for f in TourRank TourLoss Axioms; do
  lake env bash -c 'LEAN_PATH="$LEAN_PATH:$1" lean -j1 -R "$1" -o "$1/$2.olean" "$1/$2.lean"' x "$tmp" "$f" > "$tmp/$f.out" ||
    { cat "$tmp/$f.out"; exit 1; }
done
cat "$tmp/Axioms.out"
for t in $names; do
  tr '\n' ' ' < "$tmp/Axioms.out" | tr -s ' ' |
    grep -qF "'TourRank.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" ||
    { echo "axioms of $t are not as expected"; exit 1; }
done
echo "All six statements checked."
