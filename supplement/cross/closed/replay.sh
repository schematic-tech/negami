#!/usr/bin/env bash
# Run from the release tree after its base stage has populated "$work/d".
set -euo pipefail
export LC_ALL=C AUDIT=1
if [[ $# != 1 || ${1:-} != /* ]]; then
    printf 'Usage: bash %s /absolute/path/to/release-work\n' "$0" >&2
    exit 2
fi
work=$1
d=$work/d
out=$work/cross/closed
cd -- "$(dirname -- "$0")/../../.."
kit=supplement/cross/closed
mkdir -p -- "$out"

# Compare the staged tables with the deployed copies before the audit.
for name in initial.txt active below owners angles marks roles skew extra pairs.txt slots.txt closed.txt selected.txt; do
    cmp "supplement/generated/$name" "$d/$name"
done

rustc --edition 2024 -O -C overflow-checks=yes -Dwarnings "$kit/check.rs" -o "$out/check"
"$out/check" "$d" >"$out/replay.txt"
cmp "$kit/replay.txt" "$out/replay.txt"
printf 'All-low cross-check passed. Transcript in %s/replay.txt\n' "$out"
