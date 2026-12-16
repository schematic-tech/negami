#!/usr/bin/env bash
# Recompute all six families of the principal opening comparison table.
set -euo pipefail
export LC_ALL=C
if [[ $# != 1 || $1 != /* ]]; then
    printf 'Usage: bash %s /absolute/path/to/WORK\n' "$0" >&2
    exit 2
fi
work=$1
src=$(cd -- "$(dirname -- "$0")" && pwd -P)
while IFS= read -r f; do
    if [[ ! -s "$work/$f" ]]; then
        printf 'Missing replay input %s\n' "$work/$f" >&2
        exit 1
    fi
done <"$src/inputs.txt"
out="$work/cross/final-sum"
mkdir -p -- "$out/tmp"
export TMPDIR="$out/tmp"
rustc --edition=2024 -Dwarnings -C overflow-checks=yes -O "$src/check.rs" -o "$out/check"
"$out/check" "$work" > "$out/check.log"
cmp "$src/replay.txt" "$out/check.log"
tail -n 1 "$out/check.log"
