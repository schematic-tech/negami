#!/usr/bin/env bash
# Invoke from the research root after both the donor and duty data are staged.
set -euo pipefail
export LC_ALL=C
work=${1:?absolute work directory}
[[ $work == /* ]]
d="$work/d"
z="$work/ledger"
mkdir -p "$z"
k=supplement/checks/triangles
cmp "$d/wide.rows" "$d/below"
rustc --edition=2024 -O -Dwarnings -C overflow-checks=yes "$k/duty.rs" -o "$z/duty"
"$z/duty" "$d" "$d/duty.txt" "$d/active.req" "$d/active.direct" \
   "$d/oePW7.bin" "$d/minhighfull.bin" "$d/e3exact.bin" > "$z/duty.log"
cmp "$k/duty.txt" "$z/duty.log"
echo "Angular boundary data PASS"
