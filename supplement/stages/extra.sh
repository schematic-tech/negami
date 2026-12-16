#!/usr/bin/env bash
# Four independent interface checks, after open.sh on the same work directory.
set -euo pipefail
export LC_ALL=C
work=${1:?absolute work directory}
[[ $work == /* ]]
d="$work/d"
out="$work/extra"
mkdir -p "$out"
flags=(-O -Dwarnings -C overflow-checks=yes)

# Use a separate read-only view of the inputs. In this verifier alone,
# low.txt means the sparse price table, never the roster in d/low.txt.
view=$(mktemp -d "$out/inputs.XXXXXXXX")
for name in below slots.txt pairs.txt selected.txt statall active.direct \
    active.req duty.txt e37single.bin oePW7.bin passive.txt values.txt \
    radial.hh radial.iq wide.edges active.arms active.links
do
    test -s "$d/$name"
    ln -s "$d/$name" "$view/$name"
done
test -s "$d/closed.txt"
test -s "$d/active.trade"
ln -s "$d/closed.txt" "$view/low.txt"
ln -s "$d/active.trade" "$view/pw24.trade"

# All four programs verify exact inputs and write only their transcripts.
assembly=supplement/audit/assembly
opening=supplement/checks/openings
domain=supplement/audit/openings
rustc --edition 2021 "${flags[@]}" "$assembly/check.rs" -o "$out/assembly"
"$out/assembly" "$view" > "$out/assembly.txt"
cmp "$assembly/replay.txt" "$out/assembly.txt"
echo 'Owner assembly and omitted boundary entries PASS'

rustc --edition 2021 "${flags[@]}" "$opening/capacity.rs" -o "$out/capacity"
"$out/capacity" "$view" > "$out/capacity.txt"
cmp "$opening/capacity.txt" "$out/capacity.txt"
echo 'Conditional payments and transfers PASS'

rustc --edition 2024 "${flags[@]}" "$domain/check.rs" -o "$out/open-domain"
"$out/open-domain" "$d" > "$out/open-domain.txt"
cmp "$domain/replay.txt" "$out/open-domain.txt"
echo 'Open domain and conditional role coverage PASS'

rustc --edition 2024 "${flags[@]}" "$opening/budget.rs" -o "$out/exterior-budget"
"$out/exterior-budget" "$d" > "$out/exterior-budget.txt"
cmp "$opening/budget.txt" "$out/exterior-budget.txt"
echo 'Exterior budget and masks PASS'
