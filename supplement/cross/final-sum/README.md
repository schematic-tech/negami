# A direct check of the final mixed-face sums

Run the following command on a completed release verification.

```bash
cd "$work/source"
bash supplement/cross/final-sum/replay.sh "$work"
```

Use an absolute work directory after the opening comparisons pass. The Rust program reads the principal
calculation's data files. It imports no other checker code. The complete
input list is in `inputs.txt`. All new files go under
`$work/cross/final-sum`. The program needs a 64-bit host and Rust 2024.
The verification run used about 4 GiB of resident memory.
The script enables overflow checks, runs a single checking thread and
compares the transcript with `replay.txt` byte for byte.

The purpose is to check all 36 classes behind the six rows of the table
in *Checking the openings of a low run*. The signed sum uses integers
throughout. Write L for twice Lambda, or 359,251,200,000 units per part
per billion. The program reconstructs the domain, evaluates all the
individual inequalities, and only then reads `open/check.log` to compare
each class's count, minimum surplus and location. The transcript also
records signed totals and the six components of a least comparison for
each family. These totals can detect changes that leave the minimum fixed.
They count the comparison list with its repetitions and have no role in
the budget of an actual map.

The amounts K, T, Q and E in the code denote 2,060,000, 103, 547
and 32,700,000 parts per billion respectively, scaled by L. In
the face descriptions H and E denote high and exterior positions.
An S position is selected and an O position is unselected.

| Family | Comparisons | Minimum surplus in L units |
| --- | ---: | ---: |
| I on a triangle | 2,850,806 | 34,881,648 |
| I on a quadrangle | 149,824 | 128,159,820 |
| P on a triangle | 49,543,661 | 5,520,828 |
| P on a quadrangle | 16,342,383 | 48,170,386,101,596 |
| W with all lows selected | 5,958,240 | 56,138,914,342,392 |
| Long sides, turns and exposures | 7,096,068 | 238,636,647,184,320 |

## What is checked

* `check.rs` builds the 96 charts and word exchange from the dictionary.
  It recovers every incident slot, mark, cyclic order and declaration
  index from the low register, and checks the owner balances. It checks
  both dense arrays against the full sparse price file, tests record
  exchange and the flags in the ordered raw register, and matches
  `pairs.txt` by the two slot numbers and chart. Eligibility uses the
  sentinel of the verified side file.
* `prices.rs` attaches the side signs, ordinary high bounds, exterior
  levels, high and exterior duties, replacement requests, tags, wings and
  angle charges. All nonzero and zero entries have the same lookup rules.
  In particular the continuation of a W request cannot count as an I
  request. The sign in a Z row uses the opposite digit convention from
  the after bit of a radial side.
* `runs.rs` loops over native turns and the two sides of every eligible
  contact. At each required key it consumes the next ordered radial
  bound, including any reach-record refinements. Both streams must be
  exhausted. A named angle price replaces its default even when zero.
  On a fixed direct reversal, the donor address uses the even side, the
  wing and angle charges use both actual turns and exposures, and the
  high and exterior minima at both addresses are compared. The
  three-low test instead uses directed contact names.
* `walls.rs` constructs both directed lists at every selected marked
  middle and takes their full product. It applies the four-word test
  at the exterior corner by minimizing the pattern under all charts
  after erasing either, both or neither outer word. It compares the
  resulting support to the literal observation list, preserving its
  repetitions, and uses the separate high rules and signed substitutions.
  The comparisons involving an unselected low belong to the independent
  `cross/all-gains` check, which also reconstructs the
  upstream W gains.

## Gross and net amounts

For a short run the program charges the full default X plus correction Z
to the left. This convention makes each use of a payment visible. It tests

    low + radial + wing + angle <= direct + allow.

Here low is X + Z. For a known part p of the deductions already included
in the radial table, radial is C + p and allow is X + M + p in the paper's
notation. The right column is computed directly from gross allowances.
Some examples make the signs explicit.

* At an active I triangle between two highs take p = −X. The stored C
  already paid for the low default, so radial = C − X. Only the signed
  singleton changes remain in allow. With an exterior, include each
  actual capped or exterior payment, each separate spoke extra and the
  allowance of `ei3exact.bin` once. Subtract any uncancelled trade.
* For a P triangle between the two ends of a single high turn, allow
  includes the larger of T + Y and the adjusted high minimum less
  30,000,000, plus the signed pair change. Y includes both tag lookups,
  while low still contains X. The radial comparison already includes
  the single conditional receipt. At an exterior the gross payment is
  T + max(Y,0) plus its signed adjustment, the exterior gain and 174,166.
  The adjustment includes both slot terms and the deduction of one unit
  with exactly one distinguished low. The paired amount occurs once.
* At a marked P restore the mask allowance and donor increment to
  both sides. The gross right side has the two opposite grants, the
  mask allowance and the increment, together with Q + max(X,0) for HH
  or the applicable exterior corner and spoke amounts otherwise.
  The restored signed bound may still include a conditional HH gain.
  With an exterior the restored value must equal the sum of ordinary
  signed bounds exactly. With two unselected lows that sum is zero.
* At a marked I use max(X,0) with HH. With any exterior, allocate just
  half of each E corner's 32,700,000, its available 2,060,000 at a
  corner opposite a non-low, and its separate 174,166. Two opposite
  lows can therefore take their shares simultaneously. These amounts
  are separate from direct grants at contacts. With HH the conditional
  radial calculation controls whether half or full slack was available.
* At W a specified high request replaces the entire ordinary extra,
  including on a negative duty. The exterior case uses only one K,
  one E corner, its separate 174,166 and the computed exterior gain.
  Both actual angle lookups and the exterior wing receipt enter with
  their own signs.

The check also compares each restored finite bound with the sum of
the two ordinary signed maxima. Clipping a paired level to the ordinary
interval cannot increase its signed charge. A nonnegative conditional
payment or a residual slack deduction can only decrease that charge.
When all such deductions and joint constraints have been removed, the
comparison is equality.

There is a useful stronger test of the passive HH singleton triangles.
The primary transcript includes all disabled pairs, even those without
a high completion. At such turns `valHHfull.bin` contains the marker
2^59 − U X. For comparison with the primary counts and extrema the
checker evaluates the literal expression from the table. Independently,
it requires every one of the 519,694 passive HH cases to pass with the
elementary bound T + max(−X,0) alone. In the gross convention this
gives T + max(X,0) on the right. The least surplus is
682,613,923,622,400,000 at turn 60. Of these, the 176,505 cases with the
marker have least surplus 694,109,962,022,400,000 at turn 1079. Thus no
marker or conditional payment is needed to cover any passive HH case.

## Joint comparison at opposite low turns

The program `alternating.rs` makes a separate comparison of a whole
quadrangle on which two low singletons share the face allowance.
It uses the two literal level observations and the half bounds in
`q1exact.bin` independently of the final singleton prices in `radial.iq`.

With one or two exterior positions, maximize each low's cost independently
over all turns and both possible orders of the neighbours. Include each
direct payment, the signed levels and the exterior angle debits. Allow
32,700,000 + 2,060,000 + 174,166 for each exterior position, once in the
whole quadrangle. With one exterior the least surplus is 205,958,491,704,392.
With two the least is 10,119,179,911,004,470,348. These bounds use no
face slack or high corner payment.

With two highs, an opposite low turn j in chart f forces the two high
observations at i to be f X e_next(j), f X e_j, interchanged on reflection.
For the observations at j use i in the inverse chart. Build the index of
1,105,968 possible observation pairs by trying all 96 charts at every
marked low turn. Of 29,290,023 literal rows for a singleton, 1,284,802
have an indexed pair. Check that every such row receives zero conditional
increase in `q145.bin`.

A selected low uses the bound for the required signed slot and specific
record in `radial.bands`. A marked unselected low has zero signed levels.
For 30,419 rows at least one required bound is absent, giving 8,370
distinct missing side and record pairs. The checker proves these exclusions
directly. At an exposed slot s the marked high turn must read the observed
record followed by X e_s if the low is after s, and the reverse order
otherwise. Try all 23,228,928 marked high turns with charts and test
the opposite triangular flank of each match. Every one of the 29,570
matches fails a required triangle window. This test matters because
a wildcard at an impossible record can give a spurious negative margin.

Join each remaining row at i to every possible opposite j and chart
having a compatible row back to i. The two half bounds a and b each
satisfy twice the bound at most the single available face slack. Hence
both a + b and 2 max(a,b) are valid alternatives. Use each in a separate
comparison. Write J for the sum of the two rounded-up positive halves
of the low default prices. The ordinary joint high payment is
2(Q + J). The change at high row 199323 gives at least this same sum.
At the two lows take the full X + Z, the four specific signed level bounds
and the four direct grants. Equal turn indices are allowed.

The 11,507,638 ordered joins include 4,329,012 with unequal half bounds.
Both slack conventions give minimum surplus 2,172,618,187,805,568 at turns
0 and 2618 with chart 29.

## Two proofs of the long bound

The first proof uses all 37,489 marked turns and all 6,908,629 eligible
marked contact sides. Check both openings at each turn against the
ordinary high wildcard where present and the exterior level with its
default debit. Six high observations have no presentation. The turn
checks use the two q values and the signed correction y. The contact
checks use q at the two internal slots and the signed correction p.
The maximum default price is 7,499,259, and the largest absolute marked
default fee is 11,558,373. The separate comparison of a default at
either end plus its signed fee gives at most 14,499,714.
Adding the separate inequalities proves the long bound of the paper.
Direct substitution also verifies all four positive Euler excesses,
including the increment for lengths beyond six.

The second proof in `joint.rs` combines both low prices before taking
a maximum. For each marked radial side s form a number a(s). Include as
candidates the high and exterior opening demands, each less its own
direct amount and including any debit. For every marked internal side
with signed sum of the two fees P and endpoint addresses s,t, also include

    (P + q(s) − q(t))/2    at s
    (P + q(t) − q(s))/2    at t.

Take the maximum at each address. On an internal occurrence the two
candidates add to P, even at identical endpoint addresses. At an exposed
occurrence the relevant opening demand is covered. Consequently the
combined cost per low position, net of the assigned direct amounts, is
at most the maximum of

    X_i + y_i + a(i after) + a(next(i) before).

The maximum is 58,307,410,179,806,072,480 / 718,502,400,000 at turn
2894. Rounding up gives 81,151,309 parts per billion, strictly below
86,057,632. Each of these comparisons leaves the long face slack unused.

## Scope

The verified domain, owner rosters, eligibility flags, radial maxima,
donor budgets, short-face slack estimates, transfer rules and signed
angle table are inputs to the comparison. Their upstream proofs and
checks remain necessary. In particular the local sum does not certify
the supply of its own conditional payments. This program verifies
their use in the mixed comparisons, together with the additional
domain and simultaneous checks described here.
