#!/usr/bin/env bash
# Run on the completed data of the main verification.
set -euo pipefail
export LC_ALL=C
if [[ $# != 1 || ! -d "$1/d" ]]; then
    printf '%s\n' 'Supply the work directory of the release verification.' >&2
    exit 2
fi
src=$(dirname -- "$0")
work=$1
out="$work/cross/all-radial"
while IFS= read -r input; do
    if [[ ! -s "$work/$input" ]]; then
        printf 'Missing data file %s\n' "$work/$input" >&2
        exit 2
    fi
done < "$src/inputs.txt"
mkdir -p -- "$out"
rustc --edition=2024 -Dwarnings -O -C codegen-units=8 -C overflow-checks=yes \
    "$src/check.rs" -o "$out/check"
"$out/check" "$work/d" > "$out/check.log"
cmp -- "$src/replay.txt" "$out/check.log"
printf '%s\n' 'All radial comparisons PASS'
