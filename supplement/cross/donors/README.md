# Independent check of payments by high owners

This calculation tests the high-owner payment lemma in
`paper/donors.tex`. It also checks the amounts consumed at high
corners in the low-run comparisons. It rebuilds the contacts from the
literal records, forms two-low incidences from the low exposures, and
maximizes expenses by traversing each high owner's ring backwards.

## Running the check

Use the release root and an absolute work directory populated through
`AUDIT=1` in the primary release. The required files include
`base/language-tables/fit{3,4}.tsv`, the data in `d/`, and
`arms/audit/high/edges.bin`. The last file is produced by the independent
high incidence generator. This directory and the release sources suffice.
The only compile-time file outside this directory is the release word
dictionary under `supplement/generated/`.

```bash
cd "$work/source"
bash supplement/cross/donors/replay.sh "$work"
```

The driver compiles Rust with overflow checks and compares the entire log
against `replay.txt`. Outputs go to `$work/cross/donors/`. The default
worker count is 12 for the high-row comparison and at most 8 for the
contact scan. Set `NEGAMI_DONOR_THREADS` to change the worker count. A
64-bit host with 24 GiB free memory and 1 GiB additional disk space gives
headroom at the default. The largest working files are the expected
incidence lists, about 547 MB in total.

The file `high.tsv` lists the high row, minimum layer width including the
non-low choice, count of possible positive compensations on that row,
and the exact remaining balance multiplied by `U * D`, where
`U = 2395008` and `D = 28800000`. The count includes every compensation
entry whether or not it is used by the maximizing assignment. The driver
also compares every row with `d/high.tsv` when that file is present.

## What is checked

1. **Registers and prices.** `verify.rs` reconstructs the action of each
   of the 96 charts directly on the words. It tests composition and inverse
   data, reads the native cycles and marks, and decodes signed duties,
   requests, chart keys and the high turn caps. Zero entries can select
   specified replacements. A marked request consumes its continuation
   row. Every nonzero triangular deduction on a direct payment must occur
   at a core low slot with exactly one triangular flank.
2. **Contact numbering and eligibility.** `order.rs` enumerates each low
   record's minimizing charts in order and compares the resulting raw
   low-low subsequence with every key and flag in `wide.edges`.
   Independently, `domain.rs` takes each of the 96 inverse images of each
   exchanged low record, looks up all literal low and high slot records,
   and checks each triangular flank using expanded three- and four-word
   lists. The actions keep all ties. `spokes.rs` compares the resulting
   stream with the high incidence file, including the raw low-low
   indices and their three angular price fields.
3. **Actual claims.** `extras.rs` starts at each eligible low-low side and
   inserts both orders at their exposed radial slots. It retains one
   reading at a fixed reflected reversal for each side, and both orders
   of one side at a fixed direct reversal. It checks the equal fields
   required for the latter convention. Signed default costs, ordered
   triangle overrides and marked payments are computed at the low ends.
   The verifier compares all entries of `q139.bin` and `q145.bin`, including
   the common minimum for equal exposed indices, the direct-reversal
   strengthening and the test for a possible opposite low. It also checks
   the four receiving high slots and every entry of the exterior mask.
4. **Triangular conditions.** `conditions.rs` reconstructs the four
   signed reductions in the low frame, derives the mixed masks and tries
   all high counterparts. For a conditional payment it retains every
   relevant exact name and a unique name matching the observations, even
   when an exact name takes precedence for the level. The matched high
   transition must cover the greatest applicable claim. This compares
   amounts on every admitted transition. The verifier also looks up the
   radial and internal states of each of the 8,051 dictionary entries.
   This explains why only 7,440 entries appear after eligibility.
5. **High turns.** `calc.rs` composes each high-to-low chart with directed
   low extensions. A triangle needs a matching second radial and chart.
   An opposite low on a quadrangle requires the same middle turn and chart
   from both extensions, at its two complementary contacts. The calculation
   verifies the triangular minima, high cap, lower truncation and saving
   on every such triangle. It checks the quadrangular cap and each
   applicable selected ordinary saving against `wall.rules`. For specified
   triples it charges the signed alternative with its own saving. A marked
   turn with one low must cover the indicated singleton payment, the
   exterior-neighbour payment and each compatible two-high payment. The
   possible high opposite on an alternating quadrangle uses the exact
   ordered record pair in every chart, including same-row matches when
   testing the reduction at row 199323.
6. **Cyclic maximum.** Given a fixed starting state, the reverse scan stores
   whether the following slot is non-low. Upon choosing the preceding
   state it can charge compensation at the current slot if both neighbours
   are non-low. It fixes and closes the bit at the start when a positive
   charge there can depend on it. It maximizes over the ordinary separable
   two-low amount and the other alternatives. Each state contributes its
   direct cost once. For every row with at most 512 candidate words the
   verifier also tries those words literally. For each of the 2,662
   compensation states it keeps that state, the non-low choice at every
   slot, and one low at each other slot admitting one. It compares literal
   enumeration on this smaller ring with the reverse recurrence starting
   at the compensation layer. The final checks require
   a nonnegative balance at each high owner and exact agreement with
   the recorded minimum.

## Scope

The release establishes the owner register and the angular prices. This
check takes those values as inputs, including the high contact price
fields of `edges.bin`. It also takes the compensation list from the level
calculation, comparing its preliminary and full versions. It checks the
funding of the marked increments against the actual high states, so it
uses the supplied `q139.he` and `q139.hh` without needing to assume that
their values are the optimal minima. Other release tests establish the
low-run inequalities and the exterior budgets. All maxima here allow
repeated owners, repeated row numbers and repeated low slot numbers.
