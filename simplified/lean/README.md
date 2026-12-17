# A Lean proof for the octahedron with an apex

[Claim.lean](Claim.lean) proves the two obstruction theorems in the
[nine-page paper](../negami-proof.pdf).

| Theorem | Lean declaration | Statement |
| --- | --- | --- |
| 1.2 | `Negami.no_planar_cover` | The octahedron with one additional universal vertex has no finite planar cover. |
| 1.3 | `Negami.no_balanced_rim` | A plane cover of the octahedron cannot have one dotted corner per vertex with equal counts of all six labels on every face. |

There is no bound on the number of sheets. Theorem 1.2 implies Negami’s
conjecture by the [published reduction](https://thomas.math.gatech.edu/PAP/cover.pdf#page=4)
cited in Section 1. That reduction is outside this formalization.

## Run the proof

Install Lean and Lake using the version in [lean-toolchain](lean-toolchain).
The only Lean dependency is the standard library. From the repository root,
with Bash and a C++20 compiler, run

```sh
bash simplified/lean/verify.sh
```

This runs the [computational supplement](../supplement/) to construct and
check an integer assignment. Lean reads the generated colours and prices,
checks the assignment independently, and proves the two theorems. The script
uses a fresh temporary directory on each run. It prints the axioms used by
each theorem and exits with status zero on success.

To reuse an assignment, supply it directly to Lean. The first command below
creates a file at a fresh path. The second needs no C++ compiler.

```sh
bash simplified/supplement/verify.sh --save angles.txt
bash simplified/lean/verify.sh --input angles.txt
```

To work on the general proof without generating prices, run `lake build`
in `simplified/lean/`. To open `Claim.lean` in an editor, place a copy of
the generated file at `simplified/lean/assignment.txt`.

## What Lean checks

* [Graphs.lean](Negami/Graphs.lean) defines finite simple graphs and covers
  by surjective vertex maps that induce a bijection on each neighbourhood.
  Planarity uses a cyclic order of edge ends at each vertex and the
  spherical Euler count. The base graph has vertices 0 through 6 in the
  parts `{0,1}`, `{2,3}`, `{4,5}` and `{6}`.
* [Currents.lean](Negami/Currents.lean) proves that every circulation has
  zero net flow through the deleted edge ends in each remaining face.
  Applying this to triangles through the apex gives the equal dot counts,
  even when deletion disconnects the cover. [Deletion.lean](Negami/Deletion.lean)
  constructs the [labelled rim](Negami/Rim.lean) of Theorem 1.3.
* [Strip.lean](Negami/Strip.lean), [Pair.lean](Negami/Pair.lean) and
  [Tips.lean](Negami/Tips.lean) describe the groups of triangles.
  [Projection.lean](Negami/Projection.lean) projects the cubic face walks
  back to the original drawing. [Reduction.lean](Negami/Reduction.lean)
  counts the walks needed for Euler’s inequality.
* [Unbounded.lean](Negami/Unbounded.lean) handles arbitrarily long runs
  of triangles. [Refine.lean](Negami/Refine.lean) proves that every actual
  vertex is represented at each round of colouring. [Walk.lean](Negami/Walk.lean)
  proves that any cheaper face would be detected by the two tables of
  half-walks and the joining test. [Euler.lean](Negami/Euler.lean) sums
  the incompatible price bounds.

## Trust assumptions

[Negami.lean](Negami.lean) proves both implications for **any** input
accepted by [the Lean verifier](Negami/Check.lean). These proofs use the
standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.
The generator and C++ verifier are outside the trusted proof.

The single closed computation `verify assignment = true` in
[Claim.lean](Claim.lean) uses `native_decide`, which also trusts Lean’s
native compiler and runtime. The formalization uses combinatorial
embeddings. The correspondence with continuous drawings and the extension
to loops and parallel edges by subdivision are explained in the paper.
