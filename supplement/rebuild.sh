#!/usr/bin/env bash
# Rebuild the tables shared by the independent verification programs.
set -euo pipefail
export LC_ALL=C
cd -- "$(dirname -- "$0")/.."

manifest=supplement/verify.files
language=supplement/generators/language
kit=supplement/checks/register
cache=supplement/generated
cert=supplement/certificate
gen=supplement/generators

if [[ $# == 1 && $1 == --list ]]; then
    cat "$manifest"
    exit 0
fi
# A full replay passes its empty build directory to keep the enumeration
# for one.sh. A standalone call only populates the local input cache.
out=
if [[ $# == 2 && $1 == --stage && $2 == /* ]]; then
    out=$2
    mkdir -p -- "$out"
elif [[ $# != 0 ]]; then
    echo "Usage: bash $0 [--list]" >&2
    exit 2
fi

flags=(-O -C overflow-checks=yes -Dwarnings)
# Check the decoded contents of each input, independently of zstd versions.
check() {
    local result
    case "$1" in
        *.zst) result=$(zstd -qdc -- "$1" | sha256sum) ;;
        *) result=$(sha256sum < "$1") ;;
    esac
    [[ $result == "$2 "* ]] || { echo "Unexpected digest for $1" >&2; exit 1; }
}
while read -r hash file; do
    check "$file" "$hash"
done < supplement/certificate/witness.sha256
echo "Verified supplied certificate inputs"

# A standalone repeat can reuse a complete verified cache. A fresh
# verification always enumerates into the work directory.
complete=1
while read -r hash name; do
    if [[ -f $cache/$name ]]; then check "$cache/$name" "$hash"; else complete=0; fi
done < "$gen/bootstrap.sha256"
if [[ -z $out && $complete == 1 ]]; then
    echo "Verified generated tables"
    exit 0
fi

tmp=$(mktemp -d "${out:-${TMPDIR:-/tmp}}/bootstrap.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$cache"
rustc --edition=2024 "$language/build.rs" "${flags[@]}" -o "$tmp/build"
"$tmp/build" "$tmp" > "$tmp/language.log"
cmp "$tmp/language.log" "$language/replay.txt"
# Several Rust modules include these two tables at compile time.
for name in dictionary.tsv arc-orbits.tsv; do
    if [[ ! -e $cache/$name ]]; then cp "$tmp/$name" "$cache/"; fi
    cmp "$tmp/$name" "$cache/$name"
done
rustc --edition=2024 "$gen/columns.rs" "${flags[@]}" -o "$tmp/columns"
expand() {
    zstd -qdc "$cert/$1.cols.zst" | "$tmp/columns" unpack "${1##*/}" > "$tmp/$2"
}
expand initial/fees initial.txt
expand defaults/pairs pairs.txt
expand closed/low closed.txt
expand radial/values values.txt
for name in turns steps joins; do expand angular/"$name" "$name"; done
for name in owners marks roles extra; do
    zstd -qdc "$cert/angular/$name.txt.zst" > "$tmp/$name"
done
zstd -qdc "$cert/choices/activation.txt.zst" > "$tmp/activation"
zstd -qdc "$cert/defaults/turns.txt.zst" > "$tmp/turns.txt"
zstd -qdc "$cert/donors/duty.txt.zst" > "$tmp/duty.txt"

echo "Enumerating the weighted register and reconstructing the angular prices"
rustc --edition=2021 "$kit/search.rs" "${flags[@]}" -o "$tmp/search"
"$tmp/search" "$tmp" "${ONE_JOBS:-4}" "$tmp/register" > "$tmp/search.log"
cmp "$tmp/search.log" "$kit/search.txt"
rustc --edition=2021 "$gen/owners.rs" "${flags[@]}" -o "$tmp/rebuild-owners"
"$tmp/rebuild-owners" "$tmp"
while read -r hash name; do
    check "$tmp/$name" "$hash"
    if [[ ! -e $cache/$name ]]; then cp "$tmp/$name" "$cache/"; fi
    cmp "$tmp/$name" "$cache/$name"
done < "$gen/bootstrap.sha256"
if [[ -n $out ]]; then mv -- "$tmp/register" "$tmp/search.log" "$out/"; fi
echo "Verified generated tables"
