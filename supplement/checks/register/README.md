# One owner register

The full driver runs `search.rs` in `rebuild.sh`, which also creates
the two declaration lists. To check them against the register
in a completed run, use the same absolute path.

```sh
cd "$work/source"
bash supplement/checks/register/one.sh "$work" verify
```

Use `generate` in place of `verify` to repeat the enumeration too.
Both programs use checked integer arithmetic.

## Generation

Stage `initial.txt`, `active`, `owners`, `angles`, `marks`, `extra`, `below`
and `high.txt` in `$work/d`. The first six files fix the owner prices and
activation. The two remaining files are the low and high declarations
to be verified.

The search in `search.rs` attaches the third-contact choices to the
scaffold graph. It applies the cutoff in the roster appendix to each
successive pair of lifted states. At a slot with a distinguished record
the cutoff increases by 34 million parts per billion. The same change
enters the final test after exact restoration. The file `register`
uses the original initial scores for sorting and output.

The program `verify.rs` checks this file with a separate implementation
of the signed action in `model.rs`. It regenerates the fourth-table score,
checks all low and high entries, and writes the other lists below.

| File under `one` | Contents |
| --- | --- |
| `register` | All 15,655,409 declarations below the weighted cutoff |
| `strict85` | The 3,193,929 rows below the initial rate 0.085 |
| `strict` | The 15,578,986 rows below the initial rate 0.140 |
| `ex140.txt` | All 639,008 exterior declarations below the final rate 55,000,000 |
| `outside-active.txt` | The 231 active exterior declarations, ordered by active index |

Each of the first three files records the initial score followed by
alternating slot and third-contact words. The explicit exterior list
begins each row with the scaled final numerator, tag, active index and
a register field of −1. The active exterior list uses zero, tag, active
index and zero. In both files the original score and words follow.
The driver stages these last two lists for downstream use.

## Slot addresses and reserves

The low rows are joined to the default turn prices by rank in the
strict 95 list. See the [generator notes](../../generators/README.md).
The complete weighted register is also used to check the registered
exterior declarations in [Appendix G](../exterior/potentials.rs).
The guard on an omitted declaration reserves 34,000,000 parts per
billion for each distinguished position.

Use `ONE_JOBS` to select 1 through 12 search workers. The default is 4.
Allow about 2.5 GiB for `one/` in addition to compiler temporary files.
