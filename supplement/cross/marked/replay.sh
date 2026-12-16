#!/usr/bin/env bash
# Independent audit. Use the absolute work directory of the arms stage.
set -euo pipefail
export LC_ALL=C
work=${1:?supply an absolute work directory}
[[ $# == 1 && $work == /* ]]
cd -- "$(dirname -- "$0")/../../.."
src=supplement/cross/marked
out="$work/cross/marked"
mkdir -p "$out"
inputs=$(mktemp -d "$out/inputs.XXXXXXXX")
trap 'rm -rf -- "$inputs"' EXIT

# Make a read-only view of staged tables. Compare each existing staged
# table to the release stream, or decode a missing one in our own scratch.
input() {
    local name=$1 file=$PWD/supplement/$2
    if [[ $file == *.zst ]]; then
        if [[ -f "$work/d/$name" ]]; then
            zstd -qdc "$file" | cmp - "$work/d/$name"
            ln -s "$work/d/$name" "$inputs/$name"
        else
            zstd -qdc "$file" > "$inputs/$name"
        fi
    else
        if [[ -f "$work/d/$name" ]]; then
            cmp "$file" "$work/d/$name"
        fi
        ln -s "$file" "$inputs/$name"
    fi
}

input dictionary.tsv generated/dictionary.tsv
for name in initial.txt active marks roles extra below high.txt; do
    input "$name" "generated/$name"
done
input caps.txt certificate/defaults/donor.txt.zst
input donor.txt certificate/boundary/donor.txt.zst
for key in slots pairs; do
    input "$key.txt" "generated/$key.txt"
done
input selected.txt generated/selected.txt
input statall generated/statall
input closed.txt generated/closed.txt
input duty.txt certificate/donors/duty.txt.zst
input values.txt generated/values.txt
input passive.txt certificate/radial/passive.txt.zst
input angle.fees certificate/exterior/fees.txt
for file in parts.txt levels.txt literal.txt; do
    test -s "$work/d/$file"
    ln -s "$work/d/$file" "$inputs/$file"
done

rustc --edition=2024 -O -C overflow-checks=yes -Dwarnings "$src/check.rs" -o "$out/check"
"$out/check" "$inputs" > "$out/replay.txt"
cmp "$out/replay.txt" "$src/expected.txt"
tail -n 1 "$out/replay.txt"
