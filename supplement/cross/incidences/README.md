# Independent comparison of the high incidence file

This check reconstructs the complete ordered file used in the high-owner
audit. Every low–low and low–high candidate is tested for admission.
Every retained record is compared field by field, including both signed
side amounts and the contact grant. The independent high-owner payment
check in `cross/donors` uses these fields as inputs.

## Running the comparison

Use a work directory populated through the high-owner audit of the main
release. Run from the directory containing `supplement/`.

```bash
cd "$work/source"
bash supplement/cross/incidences/replay.sh "$work"
```

`inputs.txt` names the
15 runtime inputs relative to the work directory. All writes go under
`$work/cross/incidences`. The script compiles with Rust 2024 and overflow
checks and compares `check.log` with `replay.txt`. The default number of
workers is 16. Set `NEGAMI_INCIDENCE_THREADS` to an integer from 1 to 16
to change it. The verifier streams the 6,213,663,440 bytes of
`arms/audit/high/edges.bin` in blocks. A 64-bit host with 3 GiB of
available memory gives headroom.

## Inputs and calculation

The fixed owner registers, the price data, and the regenerated language
are inputs. The verifier uses the independent price reader and window
tests from `cross/prices`. It has no dependency on the
main ledger implementation, the contact generator or the low side arrays.

* `amounts.rs` checks canonical readings, active declarations including
  tag zero, the first score and 12S' on the low and high registers. It
  stores both adjacent turn amounts and the end terms P and nu for each
  of the 4,117,996 slots. The two antisymmetric end prices cancel.
* `scan.rs` indexes literal slot records. At each low slot it tries every
  inverse chart on its exchanged record, retaining every matching remote
  slot. For two lows it keeps the lesser of the forward and inverse
  descriptions, including equality. The first chart carrying the
  exchanged record to its minimum is used only to sort the tied matches.
  Composing that chart with the chart from the remote slot gives the
  minimizing chart at that slot in the required file order.
* Each triangle incident to the candidate must pass all three windows.
  At a retained contact the two side keys are formed in the low frame.
  Both prices W are evaluated directly and beta is their sum less the
  two P terms. For two triangles the signed price is queried separately
  on each side with that side's tag order. Using 12W minus 6 beta minus
  12 pi preserves exact halves. For a mark the supplementary term is
  present only with two active ends. The code checks the incidence
  identity and nonnegativity of the grant. The two turn shares use the
  slot and its predecessor at the low end and the corresponding indices
  at the remote end, interchanged for direct charts.

Each 40-byte record has four little-endian unsigned 32-bit fields
(slots, chart with flags, raw low–low index or zero) and three signed
64-bit fields (after, before, grant). The raw low–low count includes
rejected candidates. The verifier checks the index within each block
and then verifies its offset against the preceding blocks' raw counts.
File boundaries found by binary search only divide the work. The
blocks cover every byte from the first record to EOF, and both the
computed stream and the file interval must end together at each block.
The 128-bit sums in the transcript are additional diagnostics.

| Contact | Raw candidates | Retained | Nonzero grants |
| --- | ---: | ---: | ---: |
| Low–low | 28,997,078 | 19,354,374 | 2,540,610 |
| Low–high | 201,925,326 | 135,987,212 | 16,310,165 |
