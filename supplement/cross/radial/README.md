# Radial cross-checks

From the release root, use the same work directory as the primary
verification. The checker requires the completed tables in `$work/d`.

```bash
cd "$work/source"
bash supplement/cross/radial/replay.sh "$work"
```

The wrapper uses Bash, dirname, mkdir, cmp and a Rust compiler supporting
edition 2024. It builds `$work/cross/radial/check` with overflow checks and
writes `$work/cross/radial/check.log`. A failed assertion or a difference
from `expected.txt` fails the script. The data in `$work/d` are read only.
A Linux x86-64 run with cached inputs and rustc 1.99.1 took about 12 seconds
including compilation, peaked at 802 MiB resident memory, and wrote under
5 MiB of persistent output. The checker itself uses one thread.

## What is checked

The code uses the released word list in `supplement/generated` and
the standard library. It reconstructs the word and chart actions directly.
The symbols below follow the manuscript's sections on signed levels and
the openings of a low run.

* `check.rs` reads the low declarations, their fixed native slots, raw
  contact records and prices. It distinguishes membership in the selected
  list S, membership in the 877-row subset, and the additional enabled
  slots of O. For each chart it verifies inversion and commutation with
  the star operation on words.
* `observations.rs` checks the name dictionaries and the supports of the
  wildcards. It decodes both orders of the signed names of each marked
  HH pair request. Every order consistent with the two slots and signs
  must give the high contact in one common frame. Of 1,252 requests with
  both orders possible, 1,218 have different records. None of the latter
  receives an increase. The checker also verifies that every increase in
  `extra.bin` refers to a checked request. Sorted duplicate keys take
  their least increase.
* `compensation.rs` first finds every slot with Q updates on both sides.
  There are 734, each between two marked turns. At a slot with an ordinary
  side the clipping interval already guarantees a nonnegative signed sum.
  The checker matches all 96 charts at these 734 slots against all high
  declarations. At a proposed crossing it resolves exact, literal and
  unique grouped names and the ordinary clipping interval. It consumes
  each positive entry of `radial.qq` once by its four coordinates and
  checks the amount. Exactly 2,662 payments are needed in this list,
  including 1,129 reflected presentations.
* `target.rs` computes the published smallest opening margin directly at
  the before side of raw contact 2,530,519. Chart 95 is a reflection, so
  both exposed signs are positive. The first slot is disabled for H. The
  second has a forced observation and its smallest after price comes
  from synthetic name J 2025897. The script checks the relevant support
  conditions, uses the sparse closed prices and the high payment and
  slack tables, and obtains numerator 5,520,828 at scale twice Lambda.
  It computes this before reading any stored radial maximum. The later
  scan compares the derived bound with the actual entry.
* `omissions.rs` checks the wildcard maxima against the individual records
  of `radial.bands`, then reconstructs the required singleton masks and
  all separate mixed-triangle observations. It compares each applicable
  ordinary O exterior expression numerically. There are 170 high-disabled
  slots with a nonzero exterior price. Their two adjacent turns are
  triangular and still require the exterior comparisons. The
  program also verifies the triangular pair domain, the marked pair masks
  using `q2expanded.bin`, and the complete selected W domain. For W it
  counts the Cartesian products from eligible directed contacts, verifies
  strict order and membership of every output key, and requires equal
  cardinality. It uses the raw register directly, without `mkeys.all`.

## Numerical safeguards

Let B be the greatest absolute V, v or J numerator and C the greatest
linked conditional duty numerator. The extra debit is checked to be zero.
An unscaled signed candidate uses at most two levels and two linked
duties, so its absolute value is at most 2(B+C). This is below the
magnitude of the i64 sentinel. For a scaled radial candidate the check
adds conservative bounds for three signed 64-bit ledger terms (the raw
face and two caps) and four signed 32-bit marked terms. With S equal to
twice Lambda, the bound is

```text
2(B+C) (S/D1) + 3 * 2^63 (S/U) + 4 * 2^31 S  <  2^107  <  2^120.
```

This bounds values before taking maxima. A separate test scans every
emitted finite numerator. On triangular pair rows a missing high minimum
must coincide with the common-corner exclusion.

## Scope

These are additional diagnostics for this release. They rely on the
verified declaration lists, contact eligibility and gain tables. They
check coverage relative to the individual observations and marked
completion masks, and recover one extremal calculation. The primary
verification supplies the unrestricted presentation enumeration, the
validity of the actual face exclusions, the remaining price inequalities
and the simultaneous donor budgets.
