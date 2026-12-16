#!/usr/bin/env bash
# Run from the research root after base.sh has made the single register.
set -euo pipefail
export LC_ALL=C
work=${1:?absolute work directory}
[[ $work == /* ]]
d="$work/d"
z="$work/arms"
mkdir -p "$z"
kit=supplement/stages
v=supplement/lib/radial
g=supplement/checks/radial
a=supplement/checks/donors
h=supplement/checks/trades
k=supplement/generated
flags=(--edition 2024 -O -Dwarnings -C overflow-checks=yes)
test -s "$work/one/register"

# Check the shared declaration and address lists.
cmp "$d/below" "$d/low.txt"
cmp "$d/below" "$d/wide.rows"
cmp "$d/selected.txt" "$k/selected.txt"
cmp "$d/statall" "supplement/generated/statall"
for name in levels.txt parts.txt literal.txt synthetic.txt ee85.bin e37single.bin oePW7.bin; do
    test -s "$d/$name"
done
zstd -qdc supplement/certificate/observations/updates.txt.zst | cmp - "$d/updates.txt"
cp supplement/generated/values.txt "$d/"
zstd -qdc supplement/certificate/radial/passive.txt.zst > "$d/passive.txt"
for s in active.req active.links duty.txt
do
    zstd -qdc "supplement/certificate/donors/$s.zst" > "$d/$s"
done
cp "supplement/generated/active.direct" "supplement/certificate/donors/q139.allow" "supplement/certificate/radial/mq.select" "$d/"
cp "supplement/certificate/grants/pw24.trade" "$d/active.trade"
rustc --edition 2021 -Dwarnings -O -C overflow-checks=yes "$h/trade.rs" -o "$z/trade"
"$z/trade" "$d" > "$z/trade.log"
cmp "$z/trade.log" "$h/trade.log"
rustc "${flags[@]}" "$kit/marked-requests.rs" -o "$z/marked-requests"
"$z/marked-requests" "$d" > "$z/marked-requests.log"
cp "$d/selected.txt" "$d/plus.list"
cp "$d/active.links" "$d/links.txt"
zstd -qdc "supplement/certificate/wings/prices.txt.zst" > "$d/wings.txt"
cp supplement/certificate/exterior/fees.txt "$d/angle.fees"

check_potentials() {
    rustc "${flags[@]}" supplement/checks/exterior/potentials.rs -o "$z/potentials"
    "$z/potentials" "$work" > "$z/potentials.log"
    cmp "$z/potentials.log" supplement/checks/exterior/potentials.txt
    echo 'Exterior potentials PASS'
}
if [[ ${NEGAMI_SERIAL:-0} == 1 ]]; then
    check_potentials
else
    check_potentials &
    exterior_pid=$!
    trap 'wait "$exterior_pid" || true' EXIT
fi

# First compute the two-sided charges without reading either donor output.
rustc "${flags[@]}" "$g/assemble.rs" -o "$z/radial-asm"
for s in Q M R
do
    "$z/radial-asm" "$s" > "$z/radial-$s.rs"
    rustc "${flags[@]}" "$z/radial-$s.rs" -o "$z/radial-$s"
done
"$z/radial-R" "$d" "$z/pre" profiles > "$z/pre.log"
cmp "$z/pre.log" "$v/replay.txt"
cp "$z/pre.qq" "$d/qq.txt"

# Generate the ordered transitions from the claim links before checking
# every donor with those charges. The last verifier creates
# q139.he and q139.hh for the marked comparisons.
for s in arms cancel check
do
    rustc "${flags[@]}" "$a/$s.rs" -o "$z/$s"
    "$z/$s" "$d" > "$z/$s.log"
done
cmp "$z/arms.log" "$a/arms.txt"
cmp "$z/cancel.log" "$a/cancel.txt"
cmp "$z/check.log" "$a/replay.txt"

"$z/radial-Q" "$d" > "$z/marked.log"
cmp "$z/marked.log" "$g/marked.txt"
"$z/radial-M" "$d" "$d/mqprice" > "$z/cross.log"
cmp "$z/cross.log" "$g/cross.txt"
"$z/radial-R" "$d" "$d/radial" > "$z/radial.log"
cmp "$z/radial.log" "$g/radial.txt"
cmp "$d/radial.qq" "$d/qq.txt"
cmp "$d/radial.bands" "$z/pre.bands"
cp "$d/radial.bands" "$d/bands.txt"
if [[ ${NEGAMI_SERIAL:-0} != 1 ]]; then
    wait "$exterior_pid"
    trap - EXIT
fi
echo 'Radial, donor and exterior potential checks PASS'
if [[ ${AUDIT:-0} == 1 ]]; then
    bash "$kit/arms-audit.sh" "$work"
fi
