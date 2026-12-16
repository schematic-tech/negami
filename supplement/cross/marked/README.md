# Independent check of marked walks and long faces

Run from the proof root with a 64-bit Rust compiler supporting edition
2024, Bash, zstd and standard Unix tools. Supply an absolute work directory.

```sh
cd "$work/source"
bash supplement/cross/marked/replay.sh "$work"
```

The main run includes this check. To repeat it separately, first complete
the arms stage, which supplies the radial tables and exterior fees.
The script compares any relevant files in `$work/d` with their release
inputs. It decodes missing inputs in a temporary directory and leaves the
binary and transcript in `$work/cross/marked`. The transcript must agree
byte for byte with `expected.txt`. The calculations use one Rust thread
with integer overflow checks.

The inputs are the dictionary, the activation and owner lists, and the
price and role tables named in `replay.sh`. The audit assumes the paper's
proofs of register coverage and donor budgets. It independently checks
the following comparisons.

* `common.rs` and `windows.rs` reconstruct the signed maps, records and
  window sets. They use all 4,096 scaffolds, anchoring the first crossing
  at 02 and then restoring every signed image. A two-letter middle leaf
  traversed completely by a word forces both adjacent internal edges
  through the target-set rule.
* `walks.rs` enters both senses of each listed step. Directed anchors
  account for the larger path counts than in the paper. The code prices
  every physical four-step return and tests listed pentagons using the
  lower threshold 7D₀/10 for one doubled join. It constructs an incoming
  potential and checks every arc for
  `c(i,j) <= M + P(j) - P(i)` with `0 <= P <= 2M`.
  In the D4 counts the first entry counts positive increments for a pair
  of active steps. The other two count three- and four-active closures.
* `high.rs` checks activity by declaration. At a marked side with a
  triangle opposite, the only extra window it tests is the one at the
  triangle's third owner. For a quadrangle with three lows, it retains
  the two outer records and both activity bits while maximizing the
  neighbor payments. The peak is the maximum of `U(X_R - h') - 12r_F`.
* `long.rs` rebuilds raw contacts in lexicographic order and reads the
  sparse signed prices directly. The tests include all 7,442,325 raw
  marked sides, before any opposite triangle exclusions. For ordinary
  high charges it uses the signed wildcard as an upper bound on the
  second pricing rule, together with every signed explicit J value for
  that slot under the first rule. This tests all 74,978 high exposures.
  It checks the exterior debit supports and recomputes the long-face
  coefficients at five, six and the constant increment thereafter.

The E, H, LL and turn margins are in units of 1/(2Λ) parts per billion.
The two X margins use integer parts per billion. In each pair of indices
after `at=`, the first identifies a slot or raw contact and the second
is the native side, with one for after and zero for before. On the turn
line the first index alone identifies the turn.
