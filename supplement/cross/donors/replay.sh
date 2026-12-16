#!/usr/bin/env bash
# Run from the release root after the AUDIT=1 high-owner sweep.
set -euo pipefail
export LC_ALL=C
work=${1:?absolute path to release work directory}
[[ $work == /* ]]
threads=${NEGAMI_DONOR_THREADS:-12}
[[ $threads =~ ^[1-9][0-9]*$ ]]
src=supplement/cross/donors
out="$work/cross/donors"
mkdir -p "$out"
for f in base/language-tables/fit3.tsv base/language-tables/fit4.tsv \
         arms/audit/high/edges.bin d/q139.bin d/q145.bin
do
    test -s "$work/$f"
done
cmp "$work/d/qq.txt" "$work/d/radial.qq"
rustc --edition 2024 -Dwarnings -O -C overflow-checks=yes "$src/verify.rs" -o "$out/verify"
"$out/verify" "$work" "$out" "$threads" >"$out/replay.log"
cmp "$src/replay.txt" "$out/replay.log"
if [[ -f "$work/d/high.tsv" ]]; then
    cmp "$work/d/high.tsv" "$out/high.tsv"
    echo 'All primary and reverse balance rows agree'
fi
echo 'Independent high-owner payments and reverse cyclic maxima PASS'
