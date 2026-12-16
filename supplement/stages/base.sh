#!/usr/bin/env bash
# Build the single declaration register, initial ledger, closed prices and face tables.
# Invoke from the research root with a fresh absolute work directory.
# NEGAMI_SERIAL=1 suppresses overlap between programs. NEGAMI_WIDE=1
# starts the independent table builders earlier. Both closed-face checks
# run in every schedule.
set -euo pipefail
export LC_ALL=C
work=${1:?absolute work directory}
[[ $work == /* ]]
d=$work/d
b=$work/base
kit=supplement/stages
one=supplement/checks/register
mkdir -p "$b" "$d" "$b/marked-ledger"
serial=${NEGAMI_SERIAL:-0}
wide=${NEGAMI_WIDE:-0}
[[ $serial == [01] && $wide == [01] ]]
flags=(--edition 2024 -O -C overflow-checks=yes -Dwarnings)
marked=supplement/checks/marked-bounds
closed=supplement/checks/closed
open=supplement/generators/paths
bonus=supplement/checks/grants
radial=supplement/checks/chords

# low.txt is the list of declarations throughout. closed.txt is the
# unrestricted sparse price file. The selected list supplies labels.
decode_base_inputs() {
    local name
    cp supplement/generated/{initial.txt,active,below,high.txt,owners,angles,marks,roles,skew,extra,slots.txt,pairs.txt,closed.txt,selected.txt,statall} "$d/"
    cp "$d/below" "$d/low.txt"
    cp "$d/below" "$d/wide.rows"
    zstd -qdc supplement/certificate/defaults/gamma.txt.zst >"$d/gamma.txt"
    zstd -qdc supplement/certificate/defaults/donor.txt.zst >"$d/caps.txt"
    zstd -qdc supplement/certificate/boundary/donor.txt.zst >"$d/donor.txt"
    for name in tt.txt exterior.txt
    do
        zstd -qdc "supplement/certificate/wings/$name.zst" >"$d/$name"
    done
    zstd -qdc supplement/certificate/observations/updates.txt.zst >"$d/updates.txt"
}

# New tables are checked against digests on decoded bytes. Keep the
# small search inputs out of the shared table inventory after use.
seeds=supplement/certificate/seeds
build_table() {
    local name=$1
    rustc "${flags[@]}" "supplement/generators/$name.rs" -o "$b/$name"
    "$b/$name" "$d"
}
generate_exterior() {
    zstd -qdc "$seeds/exterior.zst" >"$d/exterior.seed"
    build_table exterior-grants
    rm -- "$d/exterior.seed"
}
generate_radial() {
    local name
    for name in level-slots level-requests literal; do
        zstd -qdc "$seeds/$name.zst" >"$d/$name.seed"
    done
    build_table radial
    rm -- "$d"/{level-slots,level-requests,literal}.seed
    build_table observations
}
generate_high() {
    local audit=supplement/audit/incidences u="$work/arms/audit/high" name
    local files=(high-first.seed high-second.seed high-anchors.txt high.req high.trade)
    mkdir -p "$u"
    rustc "${flags[@]}" "$audit/prepare.rs" -o "$u/prepare"
    "$u/prepare" "$d" "$u/edges.bin" >"$u/edges.log"
    cmp "$u/edges.log" "$audit/edges.txt"
    for name in "${files[@]}"; do
        zstd -qdc "$seeds/$name.zst" >"$d/$name"
    done
    rustc "${flags[@]}" supplement/generators/high/main.rs -o "$b/high-grants"
    "$b/high-grants" "$d" "$u/edges.bin"
    for name in "${files[@]}"; do rm -- "$d/$name"; done
}

base_language() {
    local k=supplement/generators/language
    rustc "${flags[@]}" "$k/build.rs" -o "$b/language"
    "$b/language" "$b/language-tables" >"$b/language.txt"
    cmp "$b/language.txt" "$k/replay.txt"
    rustc "${flags[@]}" "$k/compare.rs" -o "$b/language-compare"
    "$b/language-compare" "$b/language-tables" >"$b/language-compare.txt"
    cmp "$b/language-compare.txt" "$k/compare.txt"
}
base_domain() {
    base_language
    local k=supplement/checks/domain
    rustc "${flags[@]}" "$k/check.rs" -o "$b/domain"
    "$b/domain" "$d/below" "$d/high.txt" >"$b/domain.txt"
    cmp "$b/domain.txt" "$k/replay.txt"
}
base_closed() {
    local k=supplement/checks/symmetry
    local alt=supplement/audit/closed
    rustc "${flags[@]}" "$closed/check.rs" -o "$b/closed"
    "$b/closed" "$d" "$d/closed.txt" "$d" >"$b/closed.txt"
    cmp "$b/closed.txt" "$closed/replay.txt"
    rustc "${flags[@]}" "$alt/check.rs" -o "$b/closed-alt"
    "$b/closed-alt" "$d" "$d/closed.txt" >"$b/closed-alt.txt"
    cmp "$b/closed-alt.txt" "$alt/replay.txt"
    rustc "${flags[@]}" "$closed/render.rs" -o "$b/render"
    "$b/render" "$d"
    rustc "${flags[@]}" "$k/check.rs" -o "$b/symmetries"
    "$b/symmetries" "$d" "$d/closed.txt" >"$b/symmetries.txt"
    cmp "$b/symmetries.txt" "$k/replay.txt"
    rustc "${flags[@]}" "$open/marked.rs" -o "$b/marked"
    "$b/marked" "$d" >"$b/marked.txt"
    cmp "$b/marked.txt" "$open/marked.txt"
}
build_base_programs() {
    local name
    rustc "${flags[@]}" "$marked/assemble.rs" -o "$b/marked-asm"
    "$b/marked-asm" >"$b/marked-bonus.rs"
    rustc "${flags[@]}" "$b/marked-bonus.rs" -o "$b/marked-bonus"
    rustc "${flags[@]}" "$bonus/assemble.rs" -o "$b/bonus-asm"
    "$b/bonus-asm" >"$b/bonus.rs"
    rustc "${flags[@]}" "$b/bonus.rs" -o "$b/bonus"
    rustc --edition 2021 -Dwarnings -C overflow-checks=yes -O "$bonus/wall.rs" -o "$b/wall"
    rustc "${flags[@]}" "$radial/assemble.rs" -o "$b/radial-asm"
    for name in T Q
    do
        "$b/radial-asm" "$name" >"$b/G$name.rs"
        rustc --edition 2021 -Dwarnings -C overflow-checks=yes -O "$b/G$name.rs" -o "$b/G$name"
    done
}
base_marked_tables() {
    "$b/marked-bonus" "$d" >"$b/marked-bonus.txt"
    cmp "$b/marked-bonus.txt" "$marked/replay.txt"
}
base_marked() {
    "$b/GQ" "$d" >"$b/GQ.txt"
    cmp "$b/GQ.txt" "$radial/replay-Q.txt"
}
base_triangle() {
    "$b/GT" "$d" >"$b/GT.txt"
    cmp "$b/GT.txt" "$radial/replay-T.txt"
}
base_wall() {
    "$b/wall" "$d" "$d/wall.rules" >"$b/wall.txt"
    cmp "$b/wall.txt" "$bonus/wall.log"
}
base_bonus() {
    "$b/bonus" "$d" "$1" >"$b/$1.txt"
    cmp "$b/$1.txt" "$bonus/$1.log"
}
base_consistency() {
    local earlier=$b/marked-ledger name
    local k=supplement/checks/windows
    for name in active below owners angles marks roles skew extra slots.txt pairs.txt donor.txt
    do
        cmp "$d/$name" "$earlier/$name"
    done
    cmp "$d/initial.txt" "$earlier/fees"
    cmp "$d/high.txt" "$earlier/high.txt"
    cmp "$d/slots.txt" "$earlier/slots"
    cmp "$d/pairs.txt" "$earlier/pairs"
    cmp "$d/caps.txt" "$earlier/donor"
    rustc "${flags[@]}" "$k/check.rs" -o "$b/third-window"
    "$b/third-window" "$b/language-tables" "$d" >"$b/third-window.txt"
    cmp "$b/third-window.txt" "$k/replay.txt"
}

# Wait for every launched branch, including on a failure. Each branch
# writes a distinct set of files. An error stops all dependent stages.
declare -A base_pids=()
wait_for_base_stage() {
    local label=$1 rc
    if [[ -z ${base_pids[$label]:-} ]]; then return 0; fi
    if wait "${base_pids[$label]}"; then
        unset "base_pids[$label]"
        printf 'Base stage %s passed\n' "$label"
    else
        rc=$?
        unset "base_pids[$label]"
        printf 'Base stage %s failed with status %s. See %s\n' "$label" "$rc" "$b/$label.log" >&2
        tail -n 40 "$b/$label.log" >&2
        return "$rc"
    fi
}
start_base_stage() {
    local label=$1
    shift
    printf 'Starting base stage %s\n' "$label"
    ( "$@" ) >"$b/$label.log" 2>&1 &
    base_pids[$label]=$!
    if ((serial)); then wait_for_base_stage "$label"; fi
}

# The driver parses this whole list before launching branches. Concurrent
# work before the register finishes stays below 80 workers by default.
run_base_stages() {
    local name
    trap 'wait || true' EXIT
    decode_base_inputs
    local phase=generate
    if [[ -s "$work/verification/rebuild.log" ]]; then phase=verify; fi
    start_base_stage register bash "$one/one.sh" "$work" "$phase"
    start_base_stage domain base_domain
    start_base_stage marked-ledger bash supplement/checks/marked/replay.sh "$b/marked-ledger"
    start_base_stage closed base_closed
    start_base_stage build build_base_programs
    wait_for_base_stage domain
    wait_for_base_stage closed
    wait_for_base_stage build
    wait_for_base_stage register
    cp "$work/one/ex140.txt" "$d/ex140.txt"
    start_base_stage ledger bash "$kit/ledger.sh" "$work"
    start_base_stage wall base_wall
    start_base_stage singletons base_marked_tables
    start_base_stage exterior-grants generate_exterior
    if ((wide)); then start_base_stage high-grants generate_high; fi
    base_bonus active
    cmp "$d/outside-active.txt" "$work/one/outside-active.txt"
    wait_for_base_stage marked-ledger
    start_base_stage e3ghost base_bonus e3ghost
    # The V address search uses the independently priced wall and
    # singleton tables. Both must be complete before any radial checks.
    wait_for_base_stage wall
    wait_for_base_stage singletons
    if ((!wide)); then start_base_stage high-grants generate_high; fi
    generate_radial
    start_base_stage triangle base_triangle
    if ((wide)); then
        start_base_stage ei3 base_bonus ei3
        wait_for_base_stage triangle
        wait_for_base_stage wall
        start_base_stage minhighfull base_bonus minhighfull
    fi
    start_base_stage marked base_marked
    wait_for_base_stage triangle
    if ((!wide)); then
        start_base_stage ei3 base_bonus ei3
    fi
    wait_for_base_stage e3ghost
    start_base_stage e3exact base_bonus e3exact
    wait_for_base_stage ei3
    start_base_stage ei3exact base_bonus ei3exact
    wait_for_base_stage wall
    if ((!wide)); then
        wait_for_base_stage ei3exact
        start_base_stage minhighfull base_bonus minhighfull
        wait_for_base_stage e3exact
    fi
    start_base_stage e4exact base_bonus e4exact
    wait_for_base_stage e3exact
    wait_for_base_stage minhighfull
    wait_for_base_stage ei3exact
    wait_for_base_stage e4exact
    wait_for_base_stage ledger
    wait_for_base_stage marked
    wait_for_base_stage high-grants
    wait_for_base_stage exterior-grants
    build_table synthetic
    # A permutation of observations can preserve their counts while
    # silently changing a price address. Check the actual tables now.
    grep -E '  d/(ee85|oePW7|e37single|parts|levels|literal|synthetic)\.' \
        supplement/generators/derived.sha256 | (cd "$work" && sha256sum --check --quiet)
    trap - EXIT
    base_consistency
    for name in wide.edges wide.sides wide.grants wide.rows prices.Y prices.P \
                selected.mask valHHfull.bin ex140.txt mkeys.all minhighfull.bin wall.rules \
                q1exact.bin q1hh.bin q2expanded.bin chord.bin extra.bin e3ghost.bin e3exact.bin \
                ei3.bin ei3exact.bin e4exact.bin
    do
        test -s "$d/$name"
    done
    printf 'Base registers, ledger and price tables passed\n'
}
run_base_stages
