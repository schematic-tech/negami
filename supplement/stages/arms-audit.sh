#!/usr/bin/env bash
# Optional independent checks for arms.sh. Use the same WORK from the research root.
set -euo pipefail
export LC_ALL=C
work=${1:?absolute work directory}
[[ $work == /* ]]
d="$work/d"
z="$work/arms/audit"
mkdir -p "$z"
serial=${NEGAMI_SERIAL:-0}
wide=${NEGAMI_WIDE:-0}
[[ $serial == [01] && $wide == [01] ]]
flags=(--edition 2024 -O -Dwarnings -C overflow-checks=yes)

audit_radial_tables() {
    local a=supplement/audit/levels
    local b=supplement/audit/radial
    local u="$z/radial" p="$d/radial" mode
    mkdir -p "$u"
    rustc "${flags[@]}" "$a/check.rs" -o "$u/levels"
    "$u/levels" "$d" "$p" > "$u/levels.log"
    cmp "$u/levels.log" "$a/replay.txt"
    rustc "${flags[@]}" "$b/assemble.rs" -o "$u/assemble"
    for mode in PW MQ IQ HH
    do
        "$u/assemble" "$mode" > "$u/$mode.rs"
        rustc "${flags[@]}" "$u/$mode.rs" -o "$u/$mode"
    done
    "$u/PW" "$d" "$p.pwb" 18 > "$u/PW.log"
    cmp "$u/PW.log" "$b/replay-PW.txt"
    "$u/MQ" "$d" > "$u/MQ.log"
    cmp "$u/MQ.log" "$b/replay-MQ.txt"
    "$u/IQ" "$d" "$p.iq" . > "$u/IQ.log"
    cmp "$u/IQ.log" "$b/replay-IQ.txt"
    "$u/HH" "$d" "$p.hh" 12 > "$u/HH.log"
    cmp "$u/HH.log" "$b/replay-HH.txt"
}

audit_high_owners() {
    local a=supplement/audit/incidences
    local b=supplement/audit/donors
    local u="$z/high" s
    # The base stage builds this file once, before the high grant search.
    test -s "$u/edges.bin"
    cmp "$u/edges.log" "$a/edges.txt"
    cmp "$d/active.trade" supplement/certificate/grants/pw24.trade
    for s in arms rings
    do
        rustc "${flags[@]}" "$b/$s.rs" -o "$u/$s"
    done
    "$u/arms" "$d" "$u/edges.bin" > "$u/arms.log"
    cmp "$u/arms.log" "$b/arms.txt"
    "$u/rings" "$d" "$d/duty.txt" "$d/qq.txt" "$u/edges.bin" \
        "$d/q139.hh" "$d/q139.he" > "$u/rings.log"
    cmp "$u/rings.log" "$b/replay.txt"
}

audit_exterior_owners() {
    local b=supplement/audit/exterior
    local u="$z/exterior" s
    mkdir -p "$u"
    for s in check adjacent
    do
        rustc "${flags[@]}" -C target-cpu=native "$b/$s.rs" -o "$u/$s"
    done
    "$u/check" "$d" "$d" "$d/statall" "$d/duty.txt" "$d/ee85.bin" \
        "$d/e37single.bin" > "$u/sides.log"
    cmp "$u/sides.log" "$b/replay.txt"
    "$u/adjacent" "$d" > "$u/adjacent.log"
    cmp "$u/adjacent.log" "$d/e119exc.txt"
}

audit_reflected_pairs() {
    local b=supplement/audit/reflections
    rustc "${flags[@]}" "$b/selfkk.rs" -o "$z/selfkk"
    "$z/selfkk" "$d" > "$z/selfkk.log"
    cmp "$z/selfkk.log" "$b/replay.txt"
}
audit_reflected_pairs

trap 'wait || true' EXIT
if ((serial)); then
    audit_high_owners
    audit_radial_tables
    audit_exterior_owners
else
    audit_high_owners &
    high_pid=$!
    if ((wide)); then
        audit_exterior_owners &
        ext_pid=$!
    fi
    audit_radial_tables
    wait "$high_pid"
    if ((wide)); then
        wait "$ext_pid"
    else
        audit_exterior_owners
    fi
fi
trap - EXIT
echo 'Independent radial, donor and exterior record checks PASS'
