#!/usr/bin/env bash
# Enumerate the weighted register and verify its declaration lists.
set -euo pipefail
export LC_ALL=C
[[ $# == 2 && $1 == /* ]] || {
    printf 'Usage  bash %s /absolute/work/directory generate|verify\n' "$0" >&2
    exit 2
}
cd -- "$(dirname -- "$0")/../../.."
kit=supplement/checks/register
data=$1/d
out=$1/one
phase=$2
flags=(--edition=2021 -O -Dwarnings -C overflow-checks=yes)
for name in active owners angles marks extra
do
    test -s "$data/$name"
done
case $phase in
    generate)
        for name in initial.txt below high.txt
        do
            test -s "$data/$name"
        done
        mkdir -p "$out"
        rustc "${flags[@]}" "$kit/search.rs" -o "$out/search"
        "$out/search" "$data" "${ONE_JOBS:-4}" "$out/register" > "$out/search.log"
        cmp "$out/search.log" "$kit/search.txt"
        ;;
    verify)
        # The full driver just ran search.rs to build the low and high inputs.
        # The reverse enumeration later checks the complete register again.
        cmp "$out/search.log" "$kit/search.txt"
        test -s "$out/register"
        phase=generate
        ;;
    *) printf 'Expected generate or verify\n' >&2; exit 2 ;;
esac
rustc "${flags[@]}" "$kit/verify.rs" -o "$out/verify"
"$out/verify" "$data" "$out" > "$out/$phase.log"
cmp "$out/$phase.log" "$kit/$phase.txt"
printf 'Weighted register %s PASS\n' "$phase"
