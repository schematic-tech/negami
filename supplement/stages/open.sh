#!/usr/bin/env bash
# The arms stage checks the actual exterior declarations in the common register.
set -euo pipefail
export LC_ALL=C
work=${1:?absolute work directory}
[[ $work == /* ]]
d="$work/d"
z="$work/open"
driver=supplement/stages
opening=supplement/checks/openings
flags=(--edition=2024 -Dwarnings -C overflow-checks=yes -O)
mkdir -p "$z"
for f in active.req active.direct selected.txt levels.txt selected.mask prices.Y prices.P radial.pwb radial.iq radial.hh duty.txt values.txt wings.txt valHHfull.bin bands.txt q139.bin angle.fees
do
    test -s "$d/$f"
done
zstd -qdc "supplement/certificate/wings/prices.txt.zst" | cmp - "$d/wings.txt"
bash "$driver/ledger-duty.sh" "$work"
bash "$driver/three-low.sh" "$work"
rustc "${flags[@]}" "$opening/check.rs" -o "$z/check"
"$z/check" "$d" > "$z/check.log"
cmp "$opening/replay.txt" "$z/check.log"
echo 'Opening prices PASS'
if [[ ${AUDIT:-0} == 1 ]]
then
    b=supplement/checks/wings
    rustc "${flags[@]}" "$b/check.rs" -o "$z/wings"
    "$z/wings" "$d" | cmp - "$b/replay.txt"

    b=supplement/audit/singletons
    for f in check long
    do
        rustc "${flags[@]}" "$b/$f.rs" -o "$z/single-$f"
        "$z/single-$f" "$d" | cmp - "$b/$f.txt"
    done

    b=supplement/audit/three-low
    rustc "${flags[@]}" "$b/verify.rs" -o "$z/three"
    "$z/three" "$d" | cmp - "$b/replay.txt"

    b=supplement/audit/pairs
    rustc --edition=2021 -O -Dwarnings -C overflow-checks=yes "$b/verify.rs" -o "$z/pair"
    "$z/pair" "$d" | cmp - "$b/replay.txt"
    echo 'Opening audits PASS'
fi
