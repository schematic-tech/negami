#!/usr/bin/env bash
# Further checks on the reconstructed data, after the main comparisons.
set -euo pipefail
export LC_ALL=C
work=${1:?absolute path to release work directory}
[[ $work == /* ]]
serial=${NEGAMI_SERIAL:-0}
[[ $serial == [01] ]]
out="$work/cross"
mkdir -p -- "$out"
run_checks() {
    local tag pid code=0
    local -a ids=() tags=()
    for tag in "$@"; do
        printf 'Checking %s\n' "$tag"
        bash "supplement/cross/$tag/replay.sh" "$work" >"$out/$tag.log" 2>&1 &
        ids+=("$!")
        tags+=("$tag")
    done
    for pid in "${!ids[@]}"; do
        tag=${tags[pid]}
        if wait "${ids[pid]}"; then
            printf 'Cross-check passed for %s\n' "$tag"
        else
            code=$?
            printf 'Cross-check failed for %s. See %s\n' "$tag" "$out/$tag.log" >&2
            tail -n 32 "$out/$tag.log" >&2
        fi
    done
    return "$code"
}
trap 'wait || true' EXIT
if [[ $serial == 1 ]]; then
    for name in one-register prices marked closed radial donors exterior all-gains wings incidences all-radial final-sum; do
        run_checks "$name"
    done
else
    # All jobs have their own output directory. The high-owner test is
    # the largest, so run it after the reverse enumeration completes.
    run_checks one-register prices closed marked
    run_checks donors radial all-gains
    run_checks wings exterior incidences
    run_checks all-radial final-sum
fi
trap - EXIT
cmp "$work/d/high.tsv" "$work/cross/donors/high.tsv"
echo 'Twelve supplementary checks and full high balance comparison passed'
