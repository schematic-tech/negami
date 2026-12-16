# From the certificate to the tables

Run the full verification from the directory containing `supplement/`.

```sh
work=$(mktemp -d)
bash supplement/verify.sh "$work"
```

The verifier calls [rebuild.sh](../rebuild.sh) in `$work/source` itself.
Everything needed to reproduce the finite calculations is listed in
[verify.files](../verify.files). The [claim guide](../CLAIMS.md) maps the
paper to the programs and their output.

## What is given

The mathematical certificate consists of proposed prices and rules for
their use. Several prices may work. A successful proof only requires one
choice satisfying all the necessary inequalities. The numerical optimizer
used to find a choice is outside the verification.

[certificate/witness.sha256](../certificate/witness.sha256) names the
38 fixed data files. For a Zstandard file the digest covers the decompressed
bytes. For a plain file it covers the file itself. The directories below
are relative to `certificate/`.

| Directory | Fixed information |
| --- | --- |
| `initial/`, `angular/` | Initial fees and D4 price coefficients with their addresses |
| `choices/` | Ranks in the strict 85 list and activation tags |
| `defaults/`, `boundary/`, `closed/` | Slot and contact defaults, the two high caps and the sparse closed price corrections |
| `observations/`, `radial/` | Signed level prices, passive addresses, substitutions and crossings selected for refinement |
| `donors/`, `grants/` | High and exterior duties, conditional requests and links, transfer choices |
| `wings/`, `exterior/` | Wing addresses and prices, and the 374 exterior fees |
| `seeds/` | Preliminary rates and address choices for the searches described below |

The searches construct seven tables from the seeds, shared prices,
geometry and enumerations.
A choice of addresses to refine never establishes that the remaining
cases can be omitted. The proof and the checkers also cover the defaults,
complements and impossible cases.

## Integer columns and angular addresses

The files ending in `.cols.zst` store exact integers in columns. The
[codec](columns.rs) has a packer and an unpacker. For example, to see the
first few closed prices, run the following from the project root.

```sh
rustc --edition=2024 -O -C overflow-checks=yes supplement/generators/columns.rs -o "$work/columns"
zstd -qdc supplement/certificate/closed/low.cols.zst |
  "$work/columns" unpack low | sed -n '1,5p'
```

To encode a table use `pack` in place of `unpack` on its canonical text,
then compress the result with zstd. The second argument is the stem
(`fees`, `low`, `pairs`, `values`, `turns`, `steps` or `joins`). The
uncompressed format starts with `NPC1`, a little-endian 32-bit column
count and that many length-prefixed byte strings. Lengths use the same
integer type. The first string is the text with zero bytes in place of
numbers. Subsequent strings hold each numeric column in turn, signed
zigzag encoded in base 128 with the high bit indicating continuation.
The address column of low, pairs and values uses first differences.
Values numerators use units of 40. Closed numerators divisible by
249,480 use twice their quotient. Other numerators use twice their value
plus one. All these transforms are exact.

The initial fees determine the weighted search. From its result,
[angular.rs](angular.rs) recovers the angular keys. In the strict 85
sublist the chosen zero-based ranks and tags determine the active rows.
Concatenate their slots in this order. An address `96*i + g` gives the
slot and its chart. Reflection reverses the cyclic order. In Appendix A
notation the three decoded price tables are as follows.

* `turns` has a numerator and one address. Read the tag and the four
  consecutive records for H from the specified turn.
* `joins` has a numerator and two addresses. Check exchange at the
  central contact and use the oriented flanks and both tags for P.
* `steps` has a numerator and seven words. With star denoting word
  exchange, the words a through g specify the two records
  `[a,b,c,d,b*,e]` and `[b*,e,f,g,e*,a*]` for Y.

[owners.rs](owners.rs) uses the reconstructed prices to split the
register. Each line of `certificate/defaults/turns.txt.zst` gives the
zero-based rank in the strict 95 list, the first absolute slot address
and a pair of integers for each native slot. A declaration of degree d
requires exactly d pairs. Each pair gives one row of `slots.txt`.
The reader joins the blocks to the computed low declarations by rank.
It requires a bijection and verifies that the address intervals partition
0 through 654,906. The starting addresses determine the order in `below`.
Equal scores and the order of the input lines have no effect on the join.
The selected class consists
of the rows with zero low balance. Ordinary B addresses and the nonzero
710 entries yield the two smaller support lists. All 19 files in
[bootstrap.sha256](bootstrap.sha256) are checked before the base stage.
They live under `$work/source/supplement/generated/`.

## Four radial address tables

[radial.rs](radial.rs) indexes all high readings in all 96 charts at
the selected low slots. It enumerates the slots in register order,
including ties. The following choices belong to the price addressing
scheme. None contains a payment amount.

* For `levels.txt`, a line of `level-requests.zst` selects either
  one triangular side code or two directed contacts of a three-low
  run. For each of the 19,994 requests, match the second end in
  the same high turn and transported frame as the first. A name
  normally groups equal neighbouring records at a slot. At the 2,500
  slots of `level-slots.zst`, retain each literal placement. First
  appearances assign 1,144,978 names.
* For `literal.txt`, `literal.zst` specifies 30 batches of further
  address choices. A batch header gives the first label. A slot
  normally considers only placements without an earlier name.
  The spelling `-u-1` reopens all choices for slot u. The integers
  before the slash select neighbouring record classes. Their absolute
  values are one-based ranks in candidate order. Negative selects
  before, positive selects after and zero selects all. The numbers
  after the slash give offsets between membership switches, starting
  at zero in stable order by the pair of records. These switches
  preserve the chosen refinements. Sort each batch by high row, high
  position, low slot and chart. This recovers 606,432 readings,
  including the 18 repeated placements.
* For `parts.txt`, join compatible records at singleton turns and
  at both ends of every selected contact. Include the three-low
  addresses from `wall.rules` and the marked observations from
  `q1exact.bin`. Deduplication in traversal order yields 1,857,521
  entries. The numbering is consecutive from 2,619,628. New marked
  singleton addresses are sorted by slot, side and record, independently
  of the traversal order used to generate the marked bounds.
* [synthetic.rs](synthetic.rs) scans eligible contacts with exactly
  one selected end. Keep triangular sides admitting a high completion
  and transport the opposite record. The 6,404,592 sides give 563,803
  distinct keys. No additional seed is needed for this or the parts table.

## Three payment arrays

[exterior-grants.rs](exterior-grants.rs) reads 11,719 preliminary
rates from `exterior.zst`. The header is the denominator 9,580,032.
Each remaining row is a key and signed numerator. The search builds
the two directed lower bounds from each of 31,800,119 triangular
low-pair sides. Starting at the singleton bounds, it raises each
value to satisfy its neighbours until a pass makes no changes. It
checks the opposite-side budget, takes the midpoint with the reflected
upper bound and rounds down the remaining grant. The same fixed point
gives the single-sided adjustment at a slot between a triangle and a
mark. This builds `ee85.bin` and `e37single.bin`.

[high/main.rs](high/main.rs) constructs `oePW7.bin`. To save time
it reuses the freshly generated incidence file, which the
[incidence check](../cross/incidences/README.md) reconstructs separately.
The two preliminary price vectors in `high-first.seed.zst` and
`high-second.seed.zst` use denominators 9,580,032 and 1,000,000.
The request and transfer files use the conventions of §8 for the
preliminary calculation. For each candidate high owner, enumerate the
adjacent states of its cyclic list. Forward and backward maxima give
the greatest bill containing each transition. Divide the unused budget
among the turns that can issue a payment and minimize over owners.

The second pass holds a chosen set of payments fixed. For this price
vector, the selected contacts with a closed numerator outside the
249,480 grid, together with 2,357 extra indices in `high-anchors.txt.zst`,
specify those 427,644 contacts. Their owners determine which singleton
payments stay fixed. On other addresses take the smaller of the initial
cap and the second cap less two, with a floor of zero. Unused padding
retains the original cap. All computations use integers.

The generators propose grant amounts. The ordinary high and exterior
budget checks still run with the final prices. The checksums in
[derived.sha256](derived.sha256) cover these seven tables, the two observation files
and the conditional transition list. The full run records the table digests in
`$work/verification/tables.sha256`.

## Exterior costs

The fixed table `certificate/exterior/fees.txt` is copied to `d/angle.fees`.
Its 374 rows supply the prices of Appendix G. The 65 defaults apply on
both short and long faces. The other 309 rows override a price at a
specific occurrence type. Their 291 distinct names comprise 277
triangles and 14 quadrangles. In particular, the 141 explicit zero
overrides take precedence over the default. File order has no effect.

[The verifier](../checks/exterior/potentials.rs) enumerates the
matching turns of each registered exterior owner and tests one
simultaneous potential on them. For a named turn the ordinary
remainder alone is available. A single system handles all omitted
owners using the cold bounds and the reserve at distinguished slots.
The potentials are computed during the test. Only the fees enter the
opening arithmetic. See [the arms stage](../stages/ARMS.md).

## Distribution

Use Bash and GNU tar from the directory containing `supplement/`.

```sh
set -o pipefail
bash supplement/rebuild.sh --list |
  tar -czf negami-supplement.tar.gz --verbatim-files-from -T -
```

Extract into an empty directory with `tar -xzf negami-supplement.tar.gz`.
Use the full verification command above from that directory. The
archive contains the supplement alone.

For development, `bash supplement/rebuild.sh` can populate the ignored
`supplement/generated/` directory in a checkout. It checks existing
files. A successful repeat needs no second enumeration. The full driver
uses a clean staged source tree regardless of that local cache.
