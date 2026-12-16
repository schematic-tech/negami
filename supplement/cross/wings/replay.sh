#!/usr/bin/env bash
# From the release root after the one-register opening stage.
set -euo pipefail
export LC_ALL=C
[[ $# == 1 ]] || { echo "Supply the main replay work directory." >&2; exit 2; }
work=$(realpath -- "$1")
data=$work/d
src=supplement/cross/wings
out=$work/cross/wings
test -s "$data/angle.fees"
mkdir -p -- "$out"
flags=(--edition=2024 -Dwarnings -O -C overflow-checks=yes)

rustc "${flags[@]}" "$src/check.rs" -o "$out/check"
"$out/check" "$work" > "$out/replay.txt"
cmp "$src/replay.txt" "$out/replay.txt"
echo 'Wing transfers PASS'

# Toggle the two transfer terms and compare with direct price lookups.
rustc "${flags[@]}" "$src/assemble.rs" -o "$out/assemble"
"$out/assemble" > "$out/comparison.rs"
rustc "${flags[@]}" "$out/comparison.rs" -o "$out/comparison"
"$out/comparison" "$data" > "$out/dispatch.txt"
cmp "$src/dispatch.txt" "$out/dispatch.txt"
echo 'Application of transfers to opening costs PASS'
