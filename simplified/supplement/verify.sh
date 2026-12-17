#!/usr/bin/env bash
# With no input, find an assignment from the graph rules and verify it.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
usage="Usage: $0 [--save FILE | FILE]"
save=
input=
case $# in
    0) ;;
    1) if [[ $1 == --help || $1 == -h ]]; then echo "$usage"; exit; fi
       if [[ $1 == --save || -z $1 ]]; then echo "$usage" >&2; exit 2; fi
       input=$1 ;;
    2) if [[ $1 != --save || -z $2 ]]; then echo "$usage" >&2; exit 2; fi
       save=$2
       if [[ -e $save || -L $save ]]; then
           echo "Output file already exists: $save" >&2
           exit 2
       fi ;;
    *) echo "$usage" >&2; exit 2 ;;
esac

work=$(mktemp -d "${TMPDIR:-/tmp}/negami.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
compiler=${CXX:-c++}
flags=(-std=c++20 -O3)
if "$compiler" -std=c++20 -fopenmp -x c++ - -o "$work/probe" >/dev/null 2>&1 <<<'int main(){}'; then
    flags+=(-fopenmp)
    export OMP_NUM_THREADS=${OMP_NUM_THREADS:-8}
fi

if [[ -z $input ]]; then
    input=$work/assignment.txt
    echo 'Searching for colours and prices'
    "$compiler" "${flags[@]}" -ffp-contract=off "$here/search/generate.cpp" -o "$work/search"
    "$work/search" "$input"
fi
echo 'Checking the integer assignment'
"$compiler" "${flags[@]}" "$here/verify.cpp" -o "$work/verify"
"$work/verify" < "$input"
if [[ -n $save ]]; then
    (set -o noclobber; cat "$input" > "$save")
fi
