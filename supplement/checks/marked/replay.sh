#!/bin/bash
# Run from the Negami workspace root with an empty scratch directory.
set -eu
d=$(realpath "${1:?supply a scratch directory}")
a=supplement/checks/marked
r=supplement/audit/marked
cp supplement/generated/{active,below,high.txt,marks,roles,extra,owners,angles,skew} "$d/"
cp supplement/generated/initial.txt "$d/fees"
cp supplement/generated/slots.txt "$d/slots"
cp supplement/generated/pairs.txt "$d/pairs"
zstd -qdc supplement/certificate/defaults/donor.txt.zst > "$d/donor"
zstd -qdc supplement/certificate/boundary/donor.txt.zst > "$d/donor.txt"
cp "$d/slots" "$d/slots.txt"
cp "$d/pairs" "$d/pairs.txt"

rustc --edition=2024 -Dwarnings -O "$a/inspect.rs" -o "$d/inspect"
"$d/inspect" > "$d/comparison.rs"
LEDGER_PROBE="$d/comparison.rs" rustc --edition=2024 -Dwarnings -O \
  -C overflow-checks=yes --cfg ledger_probe "$a/check.rs" -o "$d/check"
"$d/check" "$d" "$d" > "$d/report"
cmp "$d/report" "$a/complete.txt"

rustc --edition=2024 -Dwarnings -O -C overflow-checks=yes "$r/check.rs" -o "$d/low"
"$d/low" "$d/below" "$d" "$d/fees" "$d" > "$d/all-low"
cmp "$d/all-low" "$r/replay.txt"
grep -F 'worst -1310326764 limit' "$d/all-low"
