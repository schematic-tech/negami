# Reconstructing the base data

Run `bash supplement/verify.sh "$work"` from the
directory containing `supplement/`. The driver stages the distribution
in `$work/source` and runs `rebuild.sh` there. It then invokes `base.sh`
from that staged root. All stages share the same absolute work directory.
The compiler uses integer overflow checks. The computation requires no
linear optimizer, search checkpoint or previous run.

The Bash driver supports these controls for the base stage.

* The default staggers the larger scans and runs independent branches
  concurrently.
* `NEGAMI_WIDE=1` starts more independent scans concurrently on a large
  machine. The high incidence search can then overlap the other enumerations.
* `NEGAMI_SERIAL=1` runs one program at a time. Choose only one of the
  two schedule flags. Individual Rust programs still use their own
  worker counts. The closed-face enumeration alone used about 26 GiB of
  resident memory in a verification run.
* `ONE_JOBS` gives the number of workers for the register search.
  The default is four and the permitted range is one through twelve.

The schedule leaves the tests unchanged. Both independent enumerations
of closed low faces run in every case. They group quadrangles differently
and have separate transcripts.

Each branch prints a start message and a result. Files in `base/`
include the per-branch logs and expected-output comparisons. A failed
command or comparison stops dependent work and fails the stage. Other
branches already running are allowed to finish.

## Stage dependencies

1. The driver first regenerates the dictionary, arc orbits, tagged
   words, low and high lists, and three index sets. The base stage
   decodes the prices and shared registers in `d/`. The 14,004
   selected rows determine where to refine some later bounds.
   Every low row participates in the unrestricted closed test.
2. The driver invokes `one.sh "$work" verify` with the weighted
   register just produced by `rebuild.sh`. The lifted search
   emits `one/register` in order of restored initial
   score and then canonical word list. The cutoff is strict. In units
   of the first table, retain a degree-`d` row when
   `1000000 S0 < D0 (140175 d + 34000 N)`, where `N` counts
   distinguished slots. The generator checks the declaration lists,
   their fourth-table scores and the exterior reserve, and writes the
   two filtered lists and both exterior lists under `one/`.
   The driver copies `one/ex140.txt` to `d/ex140.txt` and compares
   `one/outside-active.txt` with the exterior list independently formed
   from the active declarations. Keep `one/register` for the later
   exterior potential test in the arms stage.
3. The language check generates the dictionary, arc orbits, triples
   and quadruples from the label set, then compares all four tables
   with the versions used by the checkers. The domain check tests the
   word and chart conventions on the low and high lists.
   The marked check evaluates the initial ledger and
   marked allowances in a separate directory. The unrestricted closed
   checker enumerates contact classes, computes the initial side values and
   allowances, and checks the owner and closed-face prices at all 104290
   low rows. Its register is used to render the dense prices and the
   eligible-contact mask on the selected indices. The closed-domain
   check tests the reversal conventions and tied cases. The marked
   two-step scan then emits the selected quadrangle paths.
   The marked singleton tables and three-low wall bounds feed the
   radial address generator. `generators/observations.rs` then builds
   the reach index and the singleton,
   marked-pair and three-low observation requests used later.
4. Before the owner and local inequalities, `ledger.sh` runs
   `nested.rs` on all 15,655,409 lines of `one/register`. It
   separately tests `1000 S0 < r D0 d` for `r` equal to 85, 95,
   125 and 140. The rows at 85 and 140 must match `one/strict85`
   and `one/strict`, respectively, including score, order and exact
   exhaustion. They contain 3,193,929 and 15,578,986 rows.
   The D4 `correction.rs` reads `one/strict85` directly
   for its active inventory, contact, guard and face checks. The
   subsequent low contact check recomputes every raw contact field,
   and the mixed and passive triangle checks use the boundary
   donor table. The dynamic marked calculation supplies the one-low and
   two-low quadrangle bounds. The radial calculations use the
   high readings and the prescribed observations to compute the chord
   and marked increments.
5. The donor bonus checks regenerate the triangular and
   quadrangular tables on high and exterior views. The ghost and
   singleton estimates precede their refinements, which use the exact
   exterior list. The wall and quadrangle checks use the marked paths
   from step 3. Every numerical transcript in these stages is compared
   with its recorded counterpart.
6. Reconstruct the grants from the preliminary price vectors. The
   exterior iteration produces `ee85.bin` and `e37single.bin`. The
   high search uses the incidence file `arms/audit/high/edges.bin` and
   produces `oePW7.bin`. The incidence file is also used during the
   high-owner audit and is checked in full in the cross stage.
   Generate `synthetic.txt` from the high triangle minima and compare
   all seven reconstructed files against their reference digests.
7. Compare the marked inputs with the corresponding base inputs,
   including the cap and payment tables separately. The final
   third-window test uses the regenerated language tables to check
   eligibility on both sides of every raw low contact and coverage
   of the mixed label keys.
8. The arms stage supplies the radial values and donor requests.
   The open stage invokes `ledger-duty.sh` to check the duties and
   refinements to the triangle bounds.

## Shared names under `d/`

| Files | Meaning |
| --- | --- |
| `below`, `low.txt`, `wide.rows` | Identical native list of 104290 low declarations |
| `high.txt`, `ex140.txt`, `outside-active.txt` | The 542030 high declarations, explicit exterior register and all 231 active exterior rows (including one outside that register) |
| `active` | Tagged fourth angular declarations rebuilt from ranks in the strict 85 list |
| `caps.txt`, `donor.txt` | High caps and boundary payments |
| `closed.txt`, `prices.Y`, `prices.P` | Sparse unrestricted prices and their dense integer views |
| `wide.edges`, `wide.sides`, `wide.grants` | Raw contact register and original signed side and allowance arrays, with index zero reserved |
| `selected.txt`, `selected.mask`, `statall` | 14004 index set, corresponding eligible contact indicator and separate 877-row set |
| `mkeys.all`, `obs.bin`, `tt.txt`, `exterior.txt` | Marked paths and wing observations |
| `parts.txt`, `levels.txt`, `updates.txt`, `reach.bin` | Level address tables and the generated reach index |
| `valHHfull.bin`, `q1exact.bin`, `q1hh.bin`, `q2expanded.bin` | Passive triangular and marked bounds |
| `chord.bin`, `extra.bin`, `wall.rules`, `minhighfull.bin` | Conditional and high-side refinements |
| `e3ghost.bin`, `e3exact.bin`, `ei3.bin`, `ei3exact.bin`, `e4exact.bin` | Exterior tables by stage |

The unrestricted sparse price file is called `low.cols.zst` in its
source directory and `closed.txt` in the shared working directory.
All consumers of `d/low.txt` see the declaration list. All comparisons
operate on the full values or streams.
