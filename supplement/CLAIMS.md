# Reproducing the finite calculations

Run once from the directory containing `supplement/` on 64-bit little-endian
Linux with Bash, GNU utilities including tar, flock, zstd and rustc with
2021 and 2024 edition support. Use an empty absolute work directory with
space for tens of GiB and permission to run the compiled checkers.

```sh
work=$(mktemp -d)
bash supplement/verify.sh "$work"
```

A successful fresh run ends with `All stages passed (fresh verification)`.
The driver sets `AUDIT=1`. A failing assertion, transcript comparison or
digest check fails the run. See the [input inventory](generators/README.md)
for the distinction between chosen prices and computed tables.

## From the paper to the output

Paths in the right column are relative to `$work`. The driver scripts
in [stages](stages) specify the compiler
invocations and comparisons. Each directory named `cross/X` corresponds
to a second implementation in `supplement/cross/X`.
Those directories document which definitions or data the programs share.

| Paper | Calculation | Where to look |
| --- | --- | --- |
| §2 | Derive the word and window tables from the six rim labels, compare the scaffold graph and check both sides of the low contacts | `base/language-tables/`, `base/language.txt`, `base/third-window.txt` |
| Appendices A and B | Evaluate the initial and fourth angular prices, contact and triangle comparisons, and marked walks | `ledger/`, `base/marked-ledger/`, `cross/prices/`, `cross/marked/` |
| Appendix C | Enumerate 15,655,409 canonical declarations under the weighted cutoff. Check the strict sublists, split into 104,290 low and 542,030 high rows and test the exterior reserve | `one/search.log`, `one/generate.log`, `cross/one-register/` |
| §6 | Test 28,997,078 raw contacts for eligibility, price all 19,354,374 eligible ones, check the owner balances and enumerate all-low triangles and quadrangles | `d/wide.edges`, `base/closed.txt`, `base/closed-alt.txt`, `cross/closed/` |
| §7 | Reconstruct observations, compute 2,662 positive compensations and evaluate the signed bounds, including omissions and common corners | `d/obs.bin`, `d/reach.bin`, `arms/pre.log`, `arms/radial.log`, `d/radial.*`, `cross/radial/`, `cross/all-radial/` |
| §8 | Generate the 8,051 conditional transitions, enumerate high incidences and maximize expenses around each high owner | `arms/arms.log`, `arms/audit/high/edges.bin`, `arms/check.log`, `d/high.tsv`, `cross/incidences/`, `cross/donors/` |
| §9 | Check exterior side amounts, transfers and the reserve | `arms/audit/exterior/`, `cross/exterior/`, `extra/exterior-budget.txt` |
| Appendices D and E | Test singleton, pair and three-low allowances. Form 13,811,017 arms and account for 1,444,721,040 products, including those outside the selected set | `base/wall.txt`, `three-low/marks.log`, `three-low/high.log`, `three-low/exterior.log`, `cross/all-gains/` |
| Appendix F | Check both wing accounts and the application of all transfer costs | `d/wings.txt`, `cross/wings/` |
| Appendix G | Check the 374 exterior fees at registered and omitted declarations | `d/angle.fees`, `arms/potentials.log`, `extra/open-domain.txt` |
| §10 | Enumerate mixed openings and long-walk tests. Recompute the 36 classes and reduce them to the six reported counts and minima | `open/check.log`, `cross/final-sum/check.log` |
| §§4, 5 and 11 | Check the low accounts and the strict residuals at lengths five and six and for the increment at all larger lengths | `extra/`, `finish/coefficients.txt` |

For example, the following extracts the six rows of §10.5 from the
[second summation](cross/final-sum/README.md).

```sh
grep -E '^(I3|I4|P3|P4|W|long) [0-9]+ min ' "$work/cross/final-sum/check.log"
```

Each line gives the count, least numerator, location and components.
There are 81,940,982 comparisons. The least numerator is 5,520,828
on the before side of contact 2,530,519. The denominator is
359,251,200,000 per part per billion.

## How the larger tables are made

1. [Rebuild](rebuild.sh) constructs the language and register before
   [base](stages/BASE.md) checks them. The reverse search
   later compares the entire register and four filtered files.
2. The [radial search](generators/radial.rs) builds the price addresses
   by matching high readings in every frame. The
   [exterior grant](generators/exterior-grants.rs) and
   [high grant](generators/high/main.rs) searches propose integer payments.
   Their budgets are tested again with the final prices. The [generator
   notes](generators/README.md) describe those searches and their seeds.
3. [observations.rs](generators/observations.rs) builds
   `reach.bin` from chart matches and constructs exactly the projections
   of `obs.bin` used by the proof. It takes 466,742 singleton pairs
   from the turn blocks, joins 1,285,490 marked pairs at matching chord
   records and tests 10,055,267 selected three-low products against
   the four-word windows. The 3,785,596 admitted exterior keys yield
   3,800,280 occurrences with reversal multiplicity. All 5,552,512
   observation rows have seven signed 32-bit fields. Their row numbers
   are internal to the run. The program computing `extra.bin` uses
   these row indices.
4. [Arms](stages/ARMS.md) checks the donor budgets and computes
   the radial bounds. [The exterior test](checks/exterior/potentials.rs)
   constructs a simultaneous potential for each relevant registered
   declaration and one common potential for the omitted declarations.
5. [Open](stages/OPEN.md) evaluates the mixed inequalities
   and [extra](stages/EXTRA.md) checks their interfaces.
   [Cross](stages/cross.sh) runs all twelve supplementary
   calculations. [Finish](stages/finish.rs) computes the
   concluding coefficients directly.

## Inspecting a run

`verification/` holds compiler information, stage logs and the checksums
of the staged source files and computed tables. To check their integrity
after a successful run, use the following commands.

```sh
(cd "$work/source" && sha256sum --quiet --check ../verification/source.sha256)
(cd "$work" && sha256sum --quiet --check verification/tables.sha256)
```

For a new computation use a fresh directory. The optional `--resume`
argument to the driver reuses completed stages, assumes their outputs
are unchanged and checks the original staged sources. For an individual
checker use the staged tree, `cd "$work/source"`. Use [verify.files](verify.files)
to make a distribution.

The programs check the finite comparisons. The reasons that the tested
configurations cover actual occurrences, and the deduction for arbitrary
covering degree, are mathematical arguments in the paper.
