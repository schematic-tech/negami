# Independent check of the initial prices and D4 triangles

Run from the release root with an absolute work directory.

```bash
cd "$work/source"
bash supplement/cross/prices/replay.sh "$work"
```

The script reads the ten staged tables in `$work/d` when `d/initial.txt` is
present. The fallback for a separate empty work directory requires
a source tree already populated by `rebuild.sh`. All outputs go under `$work/cross/prices`, including
`check.log`, compared byte for byte with `replay.txt`. Set
`NEGAMI_PRICE_THREADS` to change the number of triangle workers
(default eight). The script uses Bash, Rust 2024, `zstd` and `cmp`.

The geometry input comes from the release's
`generators/language/build.rs`. This check has its own price
reader, frame calculations, missing-step prices and triangle search.
The full release separately checks the completeness of the owner
registers and the bounds on marked face walks.

## Directed frames

For every key, `geometry.rs` maps the first crossing pair of the centre
word of its first record to (0,2). This fixes four labels, leaving two
ways to map the last opposite pair. Choose the smaller tuple and retain
both maps at a tie when attaching additional records. Thus the stored
images include every relative placement at the shared records. Enter
mirrored keys separately with the signs and tag orders of the two
price tables. The directed counts in the log can therefore differ
from counts that identify the two senses or repeat symmetric readings.

## Comparisons

* `tables.rs` computes the first-table deduction by matching two
  positive arms. Either arm alone is at most the corner price J0.
  It evaluates all listed triangular returns, builds the exceptional
  missing A and B prices and checks the guard in literal labelled
  groups. The B prices are needed to recompute owner scores.
* For a missing end the opposite positive price is covered by the
  default. For listed ends the check tests every ordered positive sum,
  including equality of the end keys. It checks the one-active V+d0
  inequality and all matched active ends between two marks.
* All active declarations must be canonical and have the stated S0
  strictly below the activity threshold. Every low and high row is
  checked for S0, tag, active index and 12S'. Computing the latter
  with the V and d0 deductions assigned by turns and by ends gives
  the same integer.
* `triangles.rs` starts with the sum of A+F. An active corner adds
  H minus the deduction plus both arms. A cold corner adds at most
  J0 minus Y'. Subtracting the contact credits gives the upper bound
  tested against T. With no active corner the first table suffices.
  For one active corner only positive H needs testing, with all
  possible third records. For two or three, fix an active step and
  align an active predecessor. Even a missing H stays in the list at
  value zero. In the three-active case, use a cyclic minimum and
  evaluate the three contacts with the same flank and tag choices
  at each corner.
