# Exterior side amounts and grants

This check uses the completed release data. From the release root run

```sh
cd "$work/source"
bash supplement/cross/exterior/replay.sh "$work"
```

The executable `ordering.rs` operates on `$work/d` and the word
dictionary. Its output in `cross/exterior/ordering.log` must match
`ordering.txt`. The signed exterior fees in Appendix G are
checked separately by [potentials.rs](../../checks/exterior/potentials.rs).

## Contact order and side inequalities

`records.rs` reconstructs the chart action, word involutions and slot records
from the dictionary and the alternating declarations. `ordering.rs` generates
all low contacts in the order used to assign donor indices. Each chart list
keeps its insertion order through the join. The program compares every
retained tuple, including the mark and reversal bits, with the independently
sorted `wide.edges`. There are 528,765 additional charts beyond the first for
a fixed pair of slots. The ordering therefore matters even on the fixed
input.

In the notation of the exterior section set
`h[s] = D1 (lambda_s - tau)`. The two physical sides of a low slot have
opposite values. A mark or a triangle with just one low gives an immediate
lower bound `lo[s]` on this quantity. A two-low triangle imposes

```text
h[s] + h[t] >= D1 (2 P - 2 tau + delta_s + delta_t).
```

Here the deltas refer to the two exposed low slots. The checker constructs
the required right side from the raw contact index, tags, signed price,
radial increments and the appropriate duty or binary price. It uses both
physical sides and takes the even price index on a fixed direct reversal.
The `wide.sides` sentinel gives the eligibility test.

If the right side is at most `lo[s]+lo[t]`, the singleton and mark tests
already imply the pair inequality. Keep the remaining constraints. To
construct a witness, propagate lower bounds in reverse order, using
`h[s] >= requirement + h[t xor 1]` and its companion. Take the difference
between opposite lower bounds as the proposed value of `2 h[s]`. Finally
check antisymmetry and all the lower bounds directly in doubled units.
The proof uses these direct checks independently of convergence.
