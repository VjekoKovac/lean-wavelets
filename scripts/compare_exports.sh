#!/usr/bin/env bash
# Re-export from a trusted local build, using the targets listed in
# verification/comparator.txt. This inventory does not replace Comparator.
set -euo pipefail
cd "$(dirname "$0")/.."
out=verification-output
mkdir -p "$out"
targets=(
  Quot Quot.mk Quot.lift Quot.ind
  Wavelets.connectivity Wavelets.fixed_dimension_connectivity
  propext Classical.choice Quot.sound
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
)
lake env leanexport Challenge -- "${targets[@]}" > "$out/Challenge.ndjson"
lake env leanexport Solution -- "${targets[@]}" > "$out/Solution.ndjson"
python3 scripts/inspect_exports.py "$out/Challenge.ndjson" "$out/Solution.ndjson"
