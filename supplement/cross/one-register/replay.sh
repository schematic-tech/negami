#!/usr/bin/env bash
# From the release root after the weighted register is complete.
set -euo pipefail
export LC_ALL=C
work=${1:?provide the absolute release work directory}
[[ $# == 1 && $work == /* ]]
cd -- "$(dirname -- "$0")/../../.."
root=$PWD
check=supplement/cross/one-register
d=$work/d
one=$work/one
out=$work/cross/one-register
test -s "$check/check.rs"
inputs=(active owners angles marks extra below)
comparisons=(register strict strict85 ex140.txt outside-active.txt)
for name in initial.txt high.txt "${inputs[@]}"; do
    test -s "$d/$name"
done
for name in "${comparisons[@]}"; do
    test -s "$one/$name"
done
mkdir -p "$out"
flags=(--edition=2021 -Dwarnings -C overflow-checks=yes)
rustc "${flags[@]}" -O "$check/check.rs" -o "$out/cross"
cd "$out"
ln -sfnT "$root/supplement/certificate/initial/prices.txt" q
ln -sfnT "$d/initial.txt" prices
ln -sfnT "$d/high.txt" high
for name in "${inputs[@]}"; do
    ln -sfnT "$d/$name" "$name"
done
./cross >cross.txt
for name in "${comparisons[@]}"; do
    cmp "$name" "$one/$name"
done
cmp cross.txt "$root/$check/replay.txt"
echo 'Reverse weighted enumeration, anchored records and register comparisons passed'
