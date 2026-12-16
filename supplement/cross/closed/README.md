# Independent check of low owners and all-low short walks

Run this from the release root after the base stage has populated
`$work/d`. Use the absolute path to the release work directory.

```bash
cd "$work/source"
bash supplement/cross/closed/replay.sh "$work"
```

This uses the release tools, six workers and a 64-bit target. It writes
the executable and transcript in `$work/cross/closed` and compares the
complete output with `replay.txt`. A failed assertion or comparison exits
with an error. The checker uses only the Rust standard library. The
release inputs supply the dictionary, declaration lists and prices. The
scope is the proposition in `paper/closed.tex`, conditional on the
domain and roster lemmas.

## What is checked

1. **Cyclic frames and contacts.** The script checks the text inputs
   against the release files. In `model.rs` every cyclic start and all
   96 charts are tried on each low declaration. For slot-record counts
   `n(e)`, summing `n(e) n(X g e)` over records and charts counts every
   directed solution. A solution fixed by reversal has equal slots and
   a self-inverse chart. Half the sum of the directed and fixed counts
   gives the number of representatives. Strict ordering, the record
   equation, minimality under reversal and this count together verify
   the complete indexed list in `wide.edges`.

2. **Initial amounts.** In `sides.rs` the 4,096 scaffolds give direct
   window tests. At a cut the first and last leaf runs use subsets of
   their available targets. Each interior run must exhaust its targets.
   The checker computes missing step prices by joining the listed
   successors and predecessors of that particular gap. It recomputes
   both owner scores and every contact's eligibility, both side fields
   and the separate grant, comparing with `wide.sides` and `wide.grants`.
   The arithmetic keeps exact halves by computing 12 times the side
   amount.

3. **Closed walks.** In `walks.rs` each owner gets its native prices.
   Every low turn is tried as a root. Two paths starting through
   opposite slots and reaching the same turn with the same composed
   chart must occupy complementary slots on arrival. For triangles
   join lengths one and two. For quadrangles retain every path of
   length two and sum every matching pair separately. The checker
   tests the doubled excess at every join, retaining repeated indices.
   Both maxima are zero. Counts involving symmetries or repetitions can
   overlap and are diagnostics only.

For comparison with the diagonal enumeration in the paper, a nonfixed
diagonal has two orders. At a direct tie the starting slot determines
the order of each half. At a reflected tie either order works for each
half independently. Thus the three rooted counts give
`1133110108/2 + 1354463 + 452300/4 = 568022592` pairs. The walk sums
are checked before this comparison.
