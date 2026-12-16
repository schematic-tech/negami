#!/usr/bin/env bash
# Read only the principal verifier's generated data.
set -euo pipefail
export LC_ALL=C
if [[ $# != 1 ]]; then
    printf 'Usage: bash %s /path/to/verification-work\n' "$0" >&2
    exit 2
fi
work=$(realpath -- "$1")
[[ -d $work/d && -d $work/base/language-tables ]]
cd -- "$(dirname -- "$0")/../../.."
src=supplement/cross/all-gains
out="$work/cross/all-gains"
mkdir -p "$out/tmp"
export TMPDIR="$out/tmp"
jobs=${NEGAMI_GAIN_THREADS:-12}
rustc --edition 2024 -O -Dwarnings -C overflow-checks=yes "$src/check.rs" -o "$out/check"
"$out/check" "$work" "$jobs" > "$out/check.log"
cmp "$out/check.log" "$src/replay.txt"
tail -n 1 "$out/check.log"
