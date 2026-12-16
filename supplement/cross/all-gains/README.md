# Independent checks of all short-face gains

Use a completed verification work directory. From the directory containing
`supplement/`, run

```bash
cd "$work/source"
bash supplement/cross/all-gains/replay.sh "$work"
```

The script reads the data in `$work/base/language-tables` and `$work/d`.
The 60 inputs in `inputs.txt` have paths relative to that work directory.
It writes only in `$work/cross/all-gains`. It compiles `check.rs` for
Rust 2024 on a 64-bit host with overflow checks, runs the validator and
compares its transcript with `replay.txt`. The default is 12 worker
threads. Set `NEGAMI_GAIN_THREADS` to any integer from 1 to 12 to choose
a smaller pool.

This check covers the bounds in Appendices D and E for mixed triangles
and quadrangles, including quadrangles with three low positions. It uses
exact integer arithmetic throughout. There is no sampling.

| Case | Domain | Comparison |
| --- | ---: | --- |
| Raw low contacts | 28,997,078 | Eligibility, eligible side fields and grants |
| Pair triangle P | 31,800,119 sides | High cap, high minimum, generic and improved exterior bounds |
| Singleton triangle I | 617,418 turns | Two high caps, capped high payments, generic and improved bounds in three exterior masks |
| Marked I | 37,489 turns | All 29,290,023 observation pairs and both reported gains |
| Marked P | 6,908,629 sides | Four mask values and three donor increments per side, plus conditional refinements |
| Three lows W | 1,444,721,040 products | Common-corner high and exterior tests, including all 10,055,267 selected entries |

## Inputs and scope

The computations take as inputs the verified word and window language,
owner rosters and initial scores, low contact register, price lists, donor
columns, requests, levels, angular charges and transfers. They reconstruct
the local gains and compare them with the corresponding files from the
main calculation. The arguments giving the rosters, the cold-step and
off-list bounds, nonnegativity of actual slack, the donor budgets and the
availability of radial and angular allowances have separate proofs and
checks. This validator addresses the local use of those inputs.

The Rust files in this directory form one program. The word operations
and the elementary ledger price decoder in `geometry.rs`, `tables.rs` and
`core.rs` are adapted from the independent price check in
`cross/prices`. They expand the physical windows and
derive the 48 signed permutations, the reversing charts and exchange
from the dictionary. They read the elementary fees in `d/initial.txt` and the
signed changes in the other price files, recover arm excesses, and find
the missing step prices by two- and three-step return paths. The gain
enumeration and comparisons are separate implementations. They do not
invoke a principal ledger, gain generator, wall routine or other validator.

The roster scan in `marks.rs` compares all 176,942 active tags, base
scores and word strings with `active`. It reconstructs each adjusted
score from its initial value by adding owner and turn corrections,
deducting the doubly marked charges and including the constant term
for each turn. It checks all low, high and explicit exterior rows.
The 230 overlapping active exteriors are matched on their tags and
words. The one additional active exterior, row 132995 with tag zero,
has adjusted numerator 750,789,929,843,456 and is priced at the outside
rate. All occurrences of a declaration keep their own slots.

## Coverage in a directed frame

A step has records `(u,v)` and carries the two flanks, activity tag and
any required prices. We read both senses of the step and keep **both**
signed permutations that send the first crossing of the central word
of the first record to `(0,2)`. The labels are in two distinct parts,
so four images are forced and there are two choices on the last part.
For a query, choose one such permutation. Its composition with any
physical alignment gives one of the stored images. Pulling it back
recovers that alignment, even for a step with a stabilizer. Reflection
reverses the step and interchanges the flanks and the two endpoint
prices. No test requires the owners of two positions to differ.

A triangular catalogue entry in `catalog.rs` merges presentations
having the same directed step, literal flanks, tag and local charges.
Store the minimum high payment and the least exterior rate separately.
Every expression minimized is nondecreasing in the corresponding
amount. A shape shared by both lists is available in both roles.
The 28,239,356 placements give 14,940,764 entries on 2,032,834 directed
steps. A low turn or side retains its own identity and prices.

The raw-contact scan in `sentinels.rs` validates both side windows and
recomputes marked fields. It checks a zero grant except at a doubly
marked contact, where it adds the two side roots and the two endpoint
terms `nu-P`. The triangular comparison recomputes the remaining eligible
fields. A self contact must use a self-inverse chart. A fixed direct
reversal has zero signed fee and both triangular addresses must have
the same minima.

## Triangles

In the following formulas `U = 2395008`, `B = 15849001`, and
`R = 12 r_F`. The three directed roots come from the successive
steps `(u,v), (v,w), (w,u)`. The calculation in `tjoin.rs` starts with
`12 (T - sum F)` and deducts `12 (alpha + both arms)` for each step.
A join requires the triangular windows on its opposite side when
applicable. Its credit uses the sum of both initial side amounts less
the two end prices, called `beta`. The credit is `6 beta + 12 pi`
opposite a triangle or `12 (beta + z)` opposite a mark. Each signed
active correction requires both tags. At an unspecified cold step use
`A - Y' + J0` for the charge and arms. Take zero on joins touching such a
step except for the stronger single-end bounds for P described below.
A negative generic estimate of R can be raised to zero.

* In `pairs.rs` sort all sides by the oriented triple, with the unknown
  step first. For each distinct low flank and its prices, evaluate the
  radial join on the full list of common-corner fillings. Both radial
  joins must accept the same filling. For the unknown cold case compare
  the default single-end bound `lambda - P + F + Arm` with the exact
  beta against every compatible listed opposite end, separately at
  each join. Also minimize over all active exterior fillings. Check
  `e3ghost.bin` against this estimate and against every admitted exterior
  or cold high filling. Minimize R over all high fillings and check
  `minhighfull.bin`. Test `R + U(h' - Y - 103) >= 0` with the actual
  triangular overrides and signed contact fee.
* In `singletons.rs` an anchored low step `(u,v)` allows
  `w = (v[4],v[5],a,b,u[0],u[1])`. The inner pair is blank or closes the
  opposite triangle. Test all three face windows. Join the two remaining
  lists at this same w. Test `R + U(2 min(h'1,h'2) - X_i - 103) >= 0`.
  Minimize the sum of R and the two actual high payments capped separately
  at `103 + ceil(max(X_i,0)/2)`, with the subtraction of `U X_i`, and
  compare it with `valHHfull.bin`. For `ei3.bin` take each possibility
  of zero, one or two generic cold exterior corners, filling every other
  position from the appropriate high or active exterior list. Preserve
  the join of two known steps. Compare each generic exterior value also
  with every listed or active filling of that mask before adding rates.

The generic amounts are rounded down in units of U and capped at
`2^31 - 1`. For the improved amounts add B once to that bound, even
in the two-exterior case. Minimize also over all explicit fillings,
adding to R the numerator `floor(12 S'/degree) - 39000000 U` for each
exterior, then rounding down and capping. Including the one extra active
row with rate B cannot improve the outside bound. These values are
checked against `e3exact.bin` and `ei3exact.bin`. Mask bit zero refers to
the first exposed low slot, including when the cyclic order is reversed.

The smallest high cap excesses for P and I are 12 and 1,368 respectively
in numerator units. Adding `133 U` gives the comparison figures
318,536,076 and 318,537,432 in the high-turn eligibility lemma.

An absent high minimum for P is `2^59`. An absent two-high minimum for
I is `2^59 - U X_i`. The calculations check these values from the
candidate sets. A second check compares missing and finite entries
against the queried radial levels in `radial.pwb` and `radial.hh`, whose
missing value is `-2^120`. A triangle omitted from those queries must
have no selected low endpoint.

## Marked quadrangles with one or two adjacent lows

Reconstruct each marked four-cycle in its directed order. A step pays
`B(u,v) + N(u,v)` if active and `B(u,v) - toll - h0(u,v)` otherwise.
At its incoming side include the initial root Z, and the supplementary
root exactly when this step and its predecessor are both active.
Deduct all these amounts from Q and multiply by 12 to get R. Build
the set of 25,162,344 literal four-word windows by expanding and then
erasing either, both or neither outside word. Use the same set for
every required marked continuation.

* For I, work in each native low frame. Combine every preceding and
  following high step, then test the opposite window. This gives
  469,865,318 combinations before filtering. Admit cold status opposite
  and also active status when this step occurs on the active list.
  Compare the surviving ordered record pairs, including zero amounts,
  against the complete ordered rows for that turn in `q1exact.bin`.
  Recompute each minimum of `floor(R/(2U))` capped at a billion. Verify
  the summary in `q1hh.bin`, including the billion used for no observation
  and zero on unmarked turns. The opposite-low decision is tested against
  the zero increment in `q145.bin`. For a nonzero increment include both
  donor corrections.
* For P the outer two known steps fix the activity bits and the records
  u, v, t in the cycle u, v, w, t. In `quadrangles.rs` form the union of
  the possible next records after v and possible predecessors of t
  from the directed high and exterior lists. Test both windows at w.
  At an exterior use the least listed integer rate in its activity
  class capped at B, allowing cold status with B even if absent.
  An active exterior requires an active exterior step. Minimize
  `min(1000000000, floor(R/U))` plus the rates over each mask. If both
  positions are exterior use the candidate `2B` independently. Any
  candidate omitted by generating w from the lists alone would have
  two generic exteriors. Sums of rates at least `2B` cannot improve
  the bound because an actual face has nonnegative slack. A high or
  an exterior with rate below B always supplies w. Verify all four
  values in `q2expanded.bin` with the mask swap when needed. Empty
  candidates give zero and all other results must be strictly positive.

The separate calculation in `marked_donors.rs` uses `q139.he` and
`q139.hh` as supplied donor columns. It reconstructs the demands on
both slots, including their maxima over incoming pairs. If both
exposures refer to the same signed slot, use their common lower column.
On a fixed direct reversal apply the strengthening using the permitted
high rows in `q139.allow`. The resulting three entries are compared with
`q139.bin` for every side. The same slot demands feed the test of
`q145.bin`.

For the high-high refinements, `conditional.rs` decodes the two observed
names in `obs.bin` from `parts.txt` and `updates.txt`, checking both
possible orders against the radial slots. If different common records
are possible, demand a zero increase and validate both bounds.
Otherwise require the full recomputed increase. This compares all
1,285,490 requests and exhausts `extra.bin`. The mixed selected and
unselected refinements additionally require the full record-indexed
list at each of the 3,587 sides of `mq.select`, giving 42,505 comparisons
against `mqprice`.

## Quadrangles with three low positions

`warms.rs` reconstructs both directed arms of each eligible low contact
at a marked turn, keeping a self contact once. Check all 13,811,017
arm labels against `w248.arms`. The candidate sets are built from the
low contacts alone. Every middle turn i uses the entire product of its
first and second lists. Each product retains both arm codes, directions,
signed fees, outer defaults, internal half grants and radial slots.
A pair is selected exactly when all three lows are selected.

Within a middle turn, group each side by its exposed record and activity
bit. The 87,963,888 group pairs fix the marked cycle
`(a,X e_i,e_next,b)` and the three low bits. The fourth step is
`(b,a)`. Physical exterior support is the four-word window test with
the outer erasures. For high support, use the **same** marked high
turn in a single chart at both radial ends. The two flanks, two
endpoint adjustments, activity and special-row flag are retained
together. Only duplicate data are merged. Each radial opposite
triangle must pass its windows, and each doubly marked contact
contributes half its grant. For a fixed high bit the least high
payment against the greatest sum of signed low costs in the group
proves the high cap inequality for every product in the group.

For a high completion let `bF` be R plus the four half grants in
numerator units, divided by U. The cap inequality and nonnegative
grants imply `h' >= 547 + X_R - floor(bF)`. The ordinary extra is thus
`max(0, floor(bF) - X_R - 2060000 + c)`, where c is the sum of the
two rounded-up positive half costs, replaced by zero for row 199323.
Minimization can stop at zero. Check the presence and minimum of
every selected key in `wall.rules`. Missing keys have no matching step,
and a value of -1 means every match failed a contact. Exactly the
nonnegative values have a finite W entry in `radial.pwb`.

For an exterior corner `wchecks.rs` computes the minimum of
`max(R,0) + U g` over fourth activity bits, where g is the corresponding
integer exterior rate. Add the two internal half grants only, divide
by U rounding down, and cap at `2^31 - 1`. Compare all selected amounts
with `e4exact.bin`. A failed full window gives zero in this table.
On partial windows the table keeps extra trial values, which are also
checked. Only products passing the physical window contribute a demand.
Their selected support must equal the distinct exterior W keys in
`obs.bin`.

The final comparisons in `wchecks.rs` use the signed demand in units
of twice Lambda, or 359,251,200,000 per part per billion. `winputs.rs`
loads the direct, low, radial and angular terms separately. For high
corners, use the selected joint radial entry or the two individual
bounds from `bands.txt` when a low is unselected. All 145,980 specified
triples replace the ordinary extra by the signed request plus its duty,
including zero duties. The required amount remaining after such a
replacement must be nonpositive on a matching face. Compute an
ordinary minimum on every selected product having a high step, and
on every unselected product with positive remaining demand or missing
radial data having a high step. For the rest the ordinary extra has
the lower bound zero. Missing radial data require absence of a high
completion.

For the exterior calculation use the angular charges and the six wing
credits on selected products. On all other products use both exact charges
at the exposed slots, with the complete triple as the name. Only the
wing credits are confined to selected products. The transcript reports
the least margin for each of four comparisons, covering selected H,
selected E, matching unselected H with positive remaining demand and
all physical unselected E products.
