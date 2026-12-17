#!/usr/bin/env bash
# Build from scratch so the checked assignment always matches this run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
usage="Usage: $0 [--input ASSIGNMENT]"
if [[ $# == 1 && ( $1 == --help || $1 == -h ) ]]; then
    echo "$usage"
    exit 0
fi
if [[ $# != 0 && ( $# != 2 || $1 != --input || ! -f $2 ) ]]; then
    echo "$usage" >&2
    exit 2
fi

umask 077
work=$(mktemp -d "${TMPDIR:-/tmp}/negami-lean.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
cp -R -- "$here"/{Negami,Negami.lean,Claim.lean,lakefile.toml,lean-toolchain} "$work/"
if [[ $# == 0 ]]; then
    bash "$here/../supplement/verify.sh" --save "$work/assignment.txt"
else
    cp -- "$2" "$work/assignment.txt"
fi

export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
(cd "$work" && lake build Claim)
