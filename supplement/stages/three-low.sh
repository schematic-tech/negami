#!/usr/bin/env bash
# Verify both fourth-corner allowances for the complete list of marked arms.
set -euo pipefail
export LC_ALL=C
work=${1:?absolute work directory}
[[ $work == /* ]]
d="$work/d"
build="$work/three-low"
a=supplement/checks/three-low
w=supplement/lib/openings/WPrices.rs
mkdir -p "$build"
flags=(--edition=2024 -Dwarnings -C overflow-checks=yes -O)
for input in wide.edges wide.sides wide.grants ex140.txt e3exact.bin e3ghost.bin outside-active.txt
do
    test -s "$d/$input"
done
cmp "$d/below" "$d/low.txt"
cmp "$d/below" "$d/wide.rows"
rustc "${flags[@]}" "$a/assemble.rs" -o "$build/assemble"
for prog in marks high exterior
do
    src="$a/$prog.rs"
    if [[ $prog == exterior ]]; then
        src="$build/exterior.rs"
        "$build/assemble" > "$src"
    fi
    rustc "${flags[@]}" "$src" -o "$build/$prog"
    "$build/$prog" "$d" > "$build/$prog.log"
    cmp "$a/$prog.txt" "$build/$prog.log"
done
if [[ ${AUDIT:-0} == 1 ]]; then
    m=supplement/audit/arms
    rustc "${flags[@]}" "$m/assemble.rs" -o "$build/marks-src"
    "$build/marks-src" "$w" > "$build/scan.rs"
    rustc "${flags[@]}" "$build/scan.rs" -o "$build/scan"
    "$build/scan" "$d" "$d" 14 > "$build/scan.log"
    cmp "$m/replay.txt" "$build/scan.log"
fi
