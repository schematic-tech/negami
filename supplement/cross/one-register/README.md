# Independent checks of the weighted owner register

Run this after the base stage. Use the absolute path `work` of
the same verification run.

```bash
cd "$work/source"
bash supplement/cross/one-register/replay.sh "$work"
```

The script compiles one Rust 2021 program with integer overflow checks.
Its outputs are confined to `$work/cross/one-register`. It compares five
files byte for byte against `$work/one` and checks its transcript against
`replay.txt`. The five comparison files are `register`, `strict`,
`strict85`, `ex140.txt` and `outside-active.txt`. They are read only
after the cross-check program finishes.

The program reads the initial prices, activation and D4 prices,
and the low and high declarations. Its input links are specified
in `replay.sh`. Every comparison uses the full register files.

## What is checked

The bound on the initial owner score is

```text
S0 < D0 (140175 d / 1000000 + 34 N / 1000).
```

Here N counts distinguished slots in the declaration, including all
direct images of the two distinguished records and their reflections.

1. **Prices and placement.** `direct.rs` retains the direct search's
   graph builder and first-table definitions. `projected.rs` retains the
   alternative pricing implementation and single-record lower bounds.
   `compare.rs` checks the underlying triples, options for third words,
   centred prices, losses, path maxima, four-record deductions and the
   union of exceptional step prices. It reconstructs the provisional
   deductions from both readings. `check.rs` tests the shifts and chart
   lookups over the whole step support, including unvisited steps.
2. **Reverse enumeration.** `distinguished.rs` expands all 192 distinguished
   images. It tests that every literal record giving a compressed tag
   entails the same adjustment, then changes that tag's cost.
   `reverse.rs` transposes the complete lifted graph. Consecutive edges
   `a,f` in reverse order use the original join `gain(f,a)`. Suffix
   minima over returns to any start and a minimum prefix cost before
   each edge give nonnegative increments. There is no reachability mask.
   A cached bound omits the last adjustment to the actual first edge.
   A return to the chosen root contributes zero to that bound even if
   exact closure fails. The traversal includes the equality boundary,
   restores the exact score, recounts N, then emits strict rows.
3. **Separate enumeration of every row with N positive.** `anchors.rs`
   starts at each occurrence of a distinguished record in the physical
   pair graphs. It tries all signed maps in both orientations, reversing
   the arcs and barring the reversed pair for a reflected reading. A
   transition consumes the first word's length in crossings. The same
   pair state and third word must recur after one complete rotation.
   Single-record suffix minima from the alternative prices bound all
   continuations. After exact
   closure, the two enumerations must match in canonical declaration,
   initial score and N on all 34,933 such rows.
4. **Rates and omissions.** `rates.rs` expands every unary angular price
   in literal frames. It charges the two active V terms at the slot
   between marks, checks each low and high row by declaration and all
   five header fields, and tests the exterior reserve on the full list.
   It verifies the cold-owner guard and the reserve for omitted owners
   at every degree 4 through 24 and every integer N from 0 to d.
   A distinguished slot meets at most two charged turns, each of cost
   at most 17,000,000. The additional 34,000,000 per distinguished
   slot covers both.

The four class counts correspond to low, high, explicit exterior and
all remaining rows. Cut indices 0–4 in the transcript use the uniform
initial-score thresholds 85, 95, 125, 140 and 140.175 per thousand.
Indices 5–7 use rate thresholds 9,650,000, 39,000,000 and 55,000,000.
Distances use raw integer numerators. The weighted equality count is
reported separately by the reverse traversal.

These tests share the release's physical domain and parts of its price
interpretation. The proof of geometric necessity and the allocation
of payments to faces remain separate arguments.
