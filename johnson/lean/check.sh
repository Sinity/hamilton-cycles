#!/usr/bin/env bash
# Build everything from the pinned sources and check the axioms. Run in this directory.
set -euo pipefail
cd "$(dirname "$0")"
if grep -rnE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b' Johnson30.lean Johnson30 Axioms.lean | grep -v '#print axioms'; then
  echo "forbidden word"; exit 1; fi
grep -qx 'leanprover/lean4:v4.37.1' lean-toolchain
grep -q '"rev": "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"' lake-manifest.json
lake exe cache get
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
lake build
lake env lean Axioms.lean | tee axioms.txt
for t in johnson_vertex_deletion "johnson_vertex_deletion'"; do
  grep -qF "'Johnson30.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms.txt
done
echo "All statements checked."
