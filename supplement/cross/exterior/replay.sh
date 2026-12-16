#!/usr/bin/env bash
# Run from the release root after the ordinary release verification.
set -euo pipefail
if [[ $# != 1 ]]; then
    printf 'Usage: bash %s /path/to/completed-work-directory\n' "$0" >&2
    exit 2
fi
work=$(cd -- "$1" && pwd -P)
src=supplement/cross/exterior
dest="$work/cross/exterior"
lang="$work/base/language-tables"
mkdir -p -- "$dest"
export TMPDIR="$dest" LC_ALL=C
rustc --edition 2024 -Dwarnings -C overflow-checks=yes -O "$src/ordering.rs" -o "$dest/ordering"
"$dest/ordering" "$work/d" "$lang/dictionary.tsv" > "$dest/ordering.log"
cmp "$src/ordering.txt" "$dest/ordering.log"
echo 'Exterior contacts and ordinary payments passed'
