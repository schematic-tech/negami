#!/usr/bin/env bash
# Optional independent check. Run from the directory containing supplement/.
set -euo pipefail
export LC_ALL=C
work=${1:?supply an absolute work directory}
[[ $work == /* ]]
p=supplement/cross/prices
language=supplement/generators/language
out="$work/cross/prices"
mkdir -p "$out"
data="$work/d"

# For a standalone comparison use the regenerated source tree.
if [[ ! -s $data/initial.txt ]]; then
    data="$out/input"
    mkdir -p "$data"
    cp supplement/generated/{initial.txt,active,below,high.txt,owners,angles,marks,roles,skew,extra} "$data/"
fi
for name in initial.txt active below high.txt owners angles marks roles skew extra; do
    test -s "$data/$name"
done

flags=(--edition=2024 -O -Dwarnings -C overflow-checks=yes)
rustc "${flags[@]}" "$language/build.rs" -o "$out/build"
"$out/build" "$out/language" >"$out/language.log"
cmp "$language/replay.txt" "$out/language.log"
rustc "${flags[@]}" "$p/check.rs" -o "$out/check"
"$out/check" "$data" "$out/language" "${NEGAMI_PRICE_THREADS:-8}" >"$out/check.log"
cmp "$p/replay.txt" "$out/check.log"
echo 'Independent initial prices and D4 triangles PASS'
