#!/usr/bin/env bash
# Run with lake env bash check.sh in a prepared Lake project (see README).
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)/CubeSwitch.lean"
lean --version | grep -F 'version 4.37.1,'
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp "$src" "$out/CubeSwitch.lean"
cd "$out"
sha256sum CubeSwitch.lean
lean -j1 -o CubeSwitch.olean CubeSwitch.lean
cat > Audit.lean <<'LEAN'
import CubeSwitch
#check CubeSwitch.Patch.output_count
#check CubeSwitch.Patch.tour_bound
#check CubeSwitch.Patch.all_switches_bound
#check CubeSwitch.Patch.zero_switch
LEAN
names=(CubeSwitch.restore_count CubeSwitch.Patch.tour_bound CubeSwitch.edges_card CubeSwitch.Patch.{read_back,multiplicity,output_count,full_repair,all_switches_bound,zero_switch})
printf '#print axioms %s\n' "${names[@]}" >> Audit.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 Audit.lean | tee audit.log
for name in "${names[@]}"; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log ||
    { echo "Missing or unexpected axiom report for $name" >&2; exit 1; }
done
echo "Verified ${#names[@]} theorem reports."
