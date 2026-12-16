#!/usr/bin/env bash
# Replay from a work directory populated through the high-owner audit.
set -euo pipefail
export LC_ALL=C
if [[ $# != 1 ]]; then
    printf 'Usage: bash %s absolute-work-directory\n' "$0" >&2
    exit 2
fi
work=$(realpath -- "$1")
cd -- "$(dirname -- "$0")/../../.."
p=supplement/cross/incidences
out="$work/cross/incidences"
workers=${NEGAMI_INCIDENCE_THREADS:-16}
[[ $workers =~ ^([1-9]|1[0-6])$ ]]
while IFS= read -r name; do
    if [[ ! -s "$work/$name" ]]; then
        printf 'Missing input %s\n' "$work/$name" >&2
        exit 1
    fi
done < "$p/inputs.txt"
mkdir -p "$out/tmp"
export TMPDIR="$out/tmp"
rustc --edition 2024 -Dwarnings -O -C overflow-checks=yes "$p/check.rs" -o "$out/check"
"$out/check" "$work" "$workers" >"$out/check.log"
cmp "$p/replay.txt" "$out/check.log"
tail -n 1 "$out/check.log"
