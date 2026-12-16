#!/usr/bin/env bash
# After the primary replay, run this checker against its decoded data.
set -euo pipefail
export LC_ALL=C
if [[ $# != 1 || ! -d "$1/d" ]]; then
    printf '%s\n' 'Supply the release work directory containing d/.' >&2
    exit 2
fi
src=$(dirname -- "$0")
out="$1/cross/radial"
mkdir -p -- "$out"
rustc --edition=2024 -Dwarnings -O -C overflow-checks=yes "$src/check.rs" -o "$out/check"
"$out/check" "$1/d" > "$out/check.log"
cmp -- "$src/expected.txt" "$out/check.log"
printf '%s\n' 'Radial cross-checks PASS'
