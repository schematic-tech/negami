#!/usr/bin/env bash
# Invoke after one.sh generate and the raw contact enumeration in base.sh.
set -euo pipefail
export LC_ALL=C
work=${1:?absolute work directory}
[[ $work == /* ]]
d="$work/d"
z="$work/ledger"
r="$work/one"
mkdir -p "$z"
k=supplement/checks/triangles
kit=supplement/stages
f=supplement/checks/angular
a=supplement/lib/prices
t=supplement/lib/triangles
b=supplement/checks/boundary
q=supplement/certificate/initial/prices.txt
flags=(-O -Dwarnings -C overflow-checks=yes)

cmp "$d/below" "$d/low.txt"
cmp "$d/ex140.txt" "$r/ex140.txt"
rustc --edition=2024 "${flags[@]}" "$kit/nested.rs" -o "$z/nested"
"$z/nested" "$r/register" "$r/strict85" "$r/strict"
rustc --edition=2021 "${flags[@]}" "$f/correction.rs" -o "$z/correction"
"$z/correction" "$q" "$d/initial.txt" "$r/strict85" "$d" > "$z/correction.log"
cmp "$f/replay.txt" "$z/correction.log"

rustc --edition=2024 "${flags[@]}" "$k/wide.rs" -o "$z/instrument"
"$z/instrument" > "$z/wide.rs"
rustc --edition=2024 "${flags[@]}" "$z/wide.rs" -o "$z/wide"
"$z/wide" "$d" "$d" > "$z/wide.log"
cmp "$t/replay.txt" "$z/wide.log"

# donor.txt is the boundary-credit table throughout.
rustc --edition=2024 "${flags[@]}" "$a/assemble.rs" -o "$z/assemble"
rustc --edition=2024 "${flags[@]}" "$b/adjust.rs" -o "$z/adjust"
"$z/assemble" | "$z/adjust" > "$z/mixed.rs"
rustc --edition=2024 "${flags[@]}" "$z/mixed.rs" -o "$z/mixed"
"$z/mixed" "$d" mixed 14 > "$z/mixed.log"
cmp "$b/mixed.txt" "$z/mixed.log"

rustc --edition=2024 "${flags[@]}" "$k/assemble.rs" -o "$z/passive-build"
"$z/passive-build" > "$z/passive.rs"
rustc --edition=2024 "${flags[@]}" "$z/passive.rs" -o "$z/passive"
"$z/passive" "$d" "$d/valHHfull.bin" 14 > "$z/passive.log"
cmp "$k/replay.txt" "$z/passive.log"
echo "Owner, contact, triangular and passive tests PASS"
