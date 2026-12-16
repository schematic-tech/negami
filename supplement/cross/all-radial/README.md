# Independent verification of all radial bounds

Run the following command at the release root after the principal tables
have been generated. Use the same work directory.

```bash
cd "$work/source"
bash supplement/cross/all-radial/replay.sh "$work"
```

The program reads the 48 files in `inputs.txt`, relative to the work
directory. The wrapper writes only under `$work/cross/all-radial`. It
compiles the verifier as Rust 2024 with integer overflow checks, runs it,
then compares `check.log` with `replay.txt`. A failed assertion or a
transcript difference fails the command. The default pool has 12 workers.
Set `NEGAMI_RADIAL_THREADS` to any integer from 1 through 14 to change
it. The code requires a 64-bit host and uses the Rust standard library.
The wrapper uses Bash, mkdir, dirname and cmp.

## Scope

Every row in each of the following files is checked, including every
empty maximum. Bounds are tested in their native integer units.

| File | Rows | Reconstructed quantity |
| --- | ---: | --- |
| `radial.bands` | 3,554,080 | Ordinary signed maxima for each observed record and each side as a whole |
| `radial.qq` | 2,662 | Positive compensations by high owner, high slot, low slot and chart |
| `radial.hh` | 97,724 | Singleton triangle with two high neighbors and some enabled exposure |
| `radial.iq` | 7,658,277 | Other singleton masks and quadrangles with adjacent lows |
| `radial.pwb` | 23,257,725 | Common high corner on a triangle with two lows or a quadrangle with three selected lows |

The program checks the presentation lists, compensations, omissions,
and single-contact bounds. It shares the conventions of the radial
diagnostic and evaluates the triangle ledger directly.

It assumes the supplied word and window language, declarations with
their activity tags, low contact eligibility, high cap table and signed
duties. It uses the marked singleton and pair slack tables, donor
increments and conditional increases as inputs. The separate all-gains
calculation checks those inputs. The high and exterior bills, wing and
angle transfers and final opening inequalities have separate checks.
The calculation here verifies every use of those input allowances
inside a radial bound. A successful comparison is conditional on the
geometric and payment lemmas in the paper.

## Presentation lists and compensation

`check.rs` builds the 48 permutations preserving opposite pairs and the
48 reflected charts, the star and reversal of a word, and all six-field
records. It checks inverses and commutation with star on the dictionary.
`windows.rs` expands the window files in every chart. Each legal triple
indexes a bit set of legal fourth words. For the marked fourth position
it also indexes erased first words and permits an erased last word when
some completion exists.

`readings.rs` indexes the 3,463,089 high slots by their literal record.
At **every** low slot i and chart g it queries the high list for
`g^-1 X e_i`. Both possible triangles must pass all three window tests.
The high record following the matched spoke in the low frame is observed
on the low before side. The preceding record is observed on the after
side. The list includes 29,958,716 admitted enabled presentations and
106,028,496 disabled ones. Disabled readings have high level zero but
retain their high turn, chart and compatibility information.

A presentation uses its exact name, last literal name, or a unique name
for the ordered pair of records, in that priority order. Transfer any
claims on the earlier name of a double literal entry to the last name,
taking the greater payment on a collision. This is valid because the
name scan requires each exact and literal index to occur once. Otherwise
combine the ordinary and additional entries at that record with the
wildcard by taking the greatest before and least after values. On the
other low list O, use the same before maximum at both sides. Check the
ordinary interval before clipping any Q replacement.

Each surviving observation retains the actual high turn and chart, a
name for claims and the signed ordinary level. Sort by record, then
native high turn and chart. Within each group determine both ordinary
and paired signed maxima. The ordinary list for each enabled side must
agree with its entire stored band including the wildcard or missing-case
indicator. Every disabled level must be zero. Both aliases used by the
other verifiers, `bands.txt` and `qq.txt`, are compared byte for byte.

At each presentation the ordinary interval and clipping ensure a
nonnegative signed sum unless both paired levels are used. The positive
part of before less after is computed for all presentations and compared
by the four coordinates with `radial.qq`. A second calculation in
`compensation.rs` starts with the 734 slots bearing updates on both
sides. It checks that every Q update concerns a marked side and examines
every matching high presentation at these slots independently, including
all chart ties. Both calculations obtain exactly 2,662 positive payments,
1,129 of them reflected.

## Common high corners

`common.rs` compares both exposure lists by **native high turn**. If f
takes the second outer frame into the first, the required observations
are `f X e_v` and `f^-1 X e_u`. Intersect the runs of equal high turns
within those two record groups. For each such turn try all pairs of
charts and require the first chart to equal f composed with the second.
The two exposed signs force opposite spokes of that high turn. This
test preserves the local starting slot even when a record has a
nontrivial stabilizer. In a triangular pair subtract the greater
applicable conditional payment once, identifying the two side numbers
only on a fixed direct reversal.

The check covers all 31,800,119 eligible triangular low-pair sides.
On 18,597,661 omitted sides both high levels are disabled. The joined
maximum is zero or empty according to whether a high presentation exists.
The test compares that distinction to the independent high-minimum table
also on the recorded sides.

For a three-low run, count eligible directed choices separately at the
two slots of each marked middle turn. Their products give 10,055,267
selected keys. Check membership, uniqueness and order for every stored
key as well as its common-corner maximum. To test unselected runs, form
all 13,811,017 arms of the entire low list. Apply the fourth-position
word window to the 1,444,721,040 products, grouping by the two transported
records only for this window. Every marked high turn is checked to pass
this window in every chart. On the passing products evaluate the exterior
scalar sum and require the selected exterior domain to agree with the
distinct W requests in `obs.bin`.

For every passing product with an O, compare the two individual H bounds
from the reconstructed bands to the joint maximum over all matching
high readings. Use the record-specific maximum if present and the
unrestricted one otherwise, with zero at a disabled end. There are
110,892,244 products with a compatible high position, representing
2,554,803,973 joined readings. At 306,858 of those products the
individual bounds add up to a strictly larger amount than the joint
maximum. Each of the eleven absent individual bounds corresponds to
a product with no compatible high reading.

## Singleton triangles with two highs

`ledger.rs` derives the required costs from the initial price rows in
`initial.txt` and the signed adjustments in `angles`, `roles` and `skew`. In
normalizing a tuple, minimize the central word of its first record over
direct maps, then minimize the full tuple over every map attaining
that word. Insert reflected keys explicitly where allowed, including
the two signed readings of the skew price. Missing end prices use the
best opposite price. A missing triangular step uses both half bounds
and the best two-step return through a listed intermediate record.
Align the two positive arms at a corner in every compatible placement
to reconstruct all 28,448 positive deductions. The resulting corner
costs are computed at each native position before any grouping of
high offers.

For a side J of a triangle, write J' for its opposite side and p for
the sum of its two end prices. The code computes twice the ledger side
cost. With a triangle opposite it is

```text
p + W(J) - W(J') - 2 pi(J).
```

With a mark opposite it is

```text
2 (p - W(J') - z(J')).
```

The supplementary prices pi and z require two active ends. These
expressions follow on substituting the definition of beta.

`triangle.rs` joins the two observed records in the low frame at
`w = r0(j) = X r1(i)`. The capped donor payment, conditional payment,
signed charge and corner price all refer to the same literal high
turn. First maximize among turns with both outer records and tag
equal. Include the side cost on the low-high spoke. At this point
only the outer record facing the remaining high-high join and the
tag can affect any further comparison, so maximize again on those
data. Test the opposite triangle if present and include the exact
remaining side cost. Keep the multiplicities of both groupings.

The enabled comparison represents 554,069,405 literal joins, of which
442,259,602 pass. The grouped counts before the second maximization
are 167,935,759 and 131,073,764. The check also performs the full
calculation on all 519,694 turns with both levels disabled. For each
finite passive result it checks equality with the negative of the
corresponding `valHHfull.bin` allowance and checks the elementary
lower bound. An empty completion set requires the missing allowance
with the prescribed subtraction of the low default.

## Other masks, marked pairs and long walks

`observations.rs` checks the distinction between wildcard, specific
record and unspecified observation. It decodes both orders of the two
signed names on all 1,285,490 relevant marked HH requests. Every order
consistent with slot and sign must agree on the common high contact.
Of the 1,252 requests permitting both orders, 1,218 have different
records. None of those receives an increase. Repeated sorted keys use
the least increase and absent keys use zero.

`mixed.rs` reconstructs the remaining singleton bounds, including all
413,818 record-specific mixed triangle observations. For marked HH
singletons it takes the two observed maxima in each matching row of
`q1exact.bin` and deducts that row's gain and its increment from
`q145.bin`. On a marked pair read the mask gain from `q2expanded.bin`
and the appropriate increment from `q139.bin`. For two selected
endpoints recover the first high record by exchanging the transported
second record. Index the conditional increase by the two signed
record names after any replacement, irrespective of clipping. For
one selected endpoint use every conditional row of `mqprice` on the
requested sides of `mq.select`, checking agreement of the least amount
with the unrestricted gain. For an EE test, intersect the possible
third words of one exterior reading with the barred stars of those
of the reflected second reading.

`omissions.rs` separately checks that all required masks occur and that
the omitted cases use the specified zero levels. Disabling a high slot
leaves the exterior price in force. This matters at 170 slots, touching
335 distinct triangular singleton turns. There is no stored joint
price for two O positions on a marked pair. Both signed levels then
vanish and the opening check takes the gains directly.

`long.rs` verifies the exposure inequalities with the ordinary levels,
the direct amounts and the two possible marked exterior defaults.
It takes the default for each side directly from `angle.fees`. The check covers 74,972
high and 74,978 exterior exposures and tests the unrestricted bound
on all 50,841,994 retained marked high presentations. The six other
high exposures have no presentation. The remaining turn and internal
contact comparisons on long walks belong to the opening verification.

## Arithmetic and the closest comparison

All comparisons are exact. For level and payment numerators B and C
bounding the absolute inputs, `observations.rs` checks the unscaled
bound `2 (B+C)` before any maximum. The special debit at 461 is zero.
With S equal to twice Lambda it also checks the scaled bound

```text
2 (B+C) (S/D1) + 3 * 2^63 (S/U) + 4 * 2^31 S < 2^107 < 2^120.
```

The extra terms bound the raw triangle and two cap numerators and the
marked adjustments. The numerical maximizations use optional
values to represent empty lists. Comparison with the files converts
an empty result to the specified sentinel.

`target.rs` recovers the smallest reported opening margin directly at
the before side of contact 2,530,519 before consulting any radial bound.
Both exposed signs are positive in this reflected case. The disabled
O end costs zero. The after price at S is the synthetic entry J 2025897.
The sparse closed prices and the high payment and minimum tables give
numerator 5,520,828 at scale twice Lambda.

On a Linux x86-64 host with rustc 1.99.1 and cached input tables, an
isolated 12-worker replay including compilation took 71 seconds and
peaked at about 7.1 GiB resident memory. The checker leaves a binary and
a transcript occupying less than 6 MiB.
