#!/usr/bin/env bash
# Compile StarProduct.lean in a fresh directory and check the axioms.
# Usage: ./check.sh MATHLIB     (a Mathlib 4.37.1 checkout with its cache)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mathlib=${1:?usage: check.sh MATHLIB}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp "$here"/StarProduct.lean "$tmp"
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' "$tmp"/*.lean; then echo "forbidden word"; exit 1; fi
cd "$mathlib"
lake env lean -j1 "$tmp/StarProduct.lean" > "$tmp/out" || { cat "$tmp/out"; exit 1; }
cat "$tmp/out"
if grep -vE '^$' "$tmp/out" | tr '\n' ' ' | grep -q 'sorryAx'; then echo "incomplete proof"; exit 1; fi
for t in two_regular not_hamiltonian; do
  tr '\n' ' ' < "$tmp/out" | tr -s ' ' |
    grep -qF "'StarProduct.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" ||
    { echo "axioms of $t are not as expected"; exit 1; }
done
echo "All statements checked."
