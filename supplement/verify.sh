#!/usr/bin/env bash
# Run the full proof, including the separate checks. Supply an empty
# absolute work directory. Resume only on the very same inputs.
set -euo pipefail
export LC_ALL=C AUDIT=1
export NEGAMI_SERIAL=${NEGAMI_SERIAL:-0} NEGAMI_WIDE=${NEGAMI_WIDE:-0}
usage() {
    printf '%s\n' "Usage: bash $0 /absolute/path/to/fresh-work-directory [--resume]" >&2
    exit 2
}
[[ $# == 1 || $# == 2 ]] || usage
[[ $1 == /* ]] || usage
if [[ $# == 2 ]]; then [[ $2 == --resume ]] || usage; fi
[[ $NEGAMI_SERIAL == [01] && $NEGAMI_WIDE == [01] ]] || usage
[[ $NEGAMI_SERIAL$NEGAMI_WIDE != 11 ]] || usage
driver=supplement/stages
cd -- "$(dirname -- "$0")/.."
root=$PWD
for command_needed in bash cat cmp cp cut date dirname find flock grep ln mkdir mktemp mv realpath rm rustc sed sha256sum sort tail tar tee xargs zstd; do
    command -v "$command_needed" >/dev/null
done
mkdir -p -- "$1"
work=$(realpath -- "$1")
[[ $work != / && $work != "$root" ]] || usage
if [[ $# == 1 && -n $(find "$work" -mindepth 1 -maxdepth 1 -print -quit) ]]; then
    printf '%s\n' 'Fresh verification requires a new or empty work directory.' >&2
    exit 2
fi
exec 9>"$work/.verification.lock"
flock -n 9 || { printf '%s\n' 'This work directory is in use.' >&2; exit 1; }
records="$work/verification"
if [[ $# == 2 ]]; then
    [[ -f $records/root && $(cat "$records/root") == "$root" && $(cat "$records/work") == "$work" ]] ||
        { printf '%s\n' 'Resume requires the original root and work directory.' >&2; exit 1; }
    printf '%s\n' 'Resuming a partial calculation. Completed stages must be unchanged.'
    status='resumed'
else
    mkdir -p "$records"
    printf '%s\n' "$root" >"$records/root"
    printf '%s\n' "$work" >"$records/work"
    status='fresh'
fi
{
    printf '%s\n' "$status verification at $(date -u -Iseconds)"
    rustc --version --verbose
    zstd --version
    printf 'AUDIT=%s NEGAMI_SERIAL=%s NEGAMI_WIDE=%s\n' "$AUDIT" "$NEGAMI_SERIAL" "$NEGAMI_WIDE"
} | tee -a "$records/build.log"
# A fresh run sees exactly the distribution. InitialLedger derived files, even if
# present in the checkout, cannot be read by the staged compilers or scripts.
manifest=supplement/verify.files
source_dir="$work/source"
if [[ $status == fresh ]]; then
    mkdir "$source_dir"
    tar -cf - --verbatim-files-from -T "$manifest" | tar -C "$source_dir" -xf -
    cd "$source_dir"
    xargs -d '\n' sha256sum < "$manifest" > "$records/source.sha256"
else
    cd "$source_dir"
    sha256sum --quiet --check "$records/source.sha256"
fi
if [[ ! -s $records/base.ok ]]; then
    bash supplement/rebuild.sh --stage "$work/one" | tee "$records/rebuild.log"
fi
run_section() {
    local stage=$1 elapsed_start=$SECONDS rc
    printf '%s  Starting %s\n' "$(date -u -Iseconds)" "$stage"
    if bash "$driver/$stage.sh" "$work" >"$records/$stage.log" 2>&1; then
        tail -n 5 "$records/$stage.log"
        printf '%s  Completed %s in %d s\n' "$(date -u -Iseconds)" "$stage" "$((SECONDS-elapsed_start))" | tee "$records/$stage.ok.tmp"
        mv "$records/$stage.ok.tmp" "$records/$stage.ok"
    else
        rc=$?
        tail -n 40 "$records/$stage.log" >&2
        printf 'Check failed in %s. See %s\n' "$stage" "$records/$stage.log" >&2
        exit "$rc"
    fi
}
todo=(base arms open extra cross finish)
if [[ $status == resumed ]]; then
    while [[ ${todo[0]} != finish && -s $records/${todo[0]}.ok ]]; do
        printf 'Using completed stage %s\n' "${todo[0]}"
        todo=("${todo[@]:1}")
    done
fi
# Invalidate dependent markers before repeating any work.
for section in "${todo[@]}"; do rm -f -- "$records/$section.ok"; done
for section in "${todo[@]}"; do run_section "$section"; done
(
    cd "$work"
    sha256sum --check --quiet "$source_dir/supplement/generators/derived.sha256"
    # Keep checksums of the actual tables for a comparison of two runs.
    find base/language-tables d -type f -print0 | sort -z | xargs -0 sha256sum
    sha256sum one/{register,strict,strict85,ex140.txt,outside-active.txt} arms/audit/high/edges.bin
) > "$records/tables.sha256"
printf 'All stages passed (%s verification). Logs in %s\n' "$status" "$records"
