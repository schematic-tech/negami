#!/usr/bin/env bash
set -euo pipefail
work=${1:?absolute work directory}
[[ $work == /* ]]
driver=supplement/stages
mkdir -p "$work/finish"
rustc --edition=2024 -Dwarnings -C overflow-checks=yes -O "$driver/finish.rs" -o "$work/finish/conclusion"
"$work/finish/conclusion" > "$work/finish/coefficients.txt"
cmp "$driver/finish.txt" "$work/finish/coefficients.txt"
cat "$work/finish/coefficients.txt"
