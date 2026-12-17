# Finite planar covers and the projective plane

This repository contains two computer-assisted proofs of Negami’s planar cover conjecture. Each manuscript has its own computational supplement.

| Manuscript | Date | Length | Verification |
| --- | --- | --- | --- |
| [Original proof](negami-proof.pdf) | 15 December 2026 | 80 pages | [Rust supplement](supplement/CLAIMS.md) |
| [Simplified proof](simplified/negami-proof.pdf) | 16 December 2026 | 9 pages | [C++ supplement](simplified/supplement/README.md) · [Lean proof](simplified/lean/) |

In 1988, [Seiya Negami](https://doi.org/10.1016/0012-365X(88)90090-8) proved that a connected graph has a finite regular planar cover if and only if it embeds in the projective plane. He conjectured that the equivalence holds without the regularity assumption. [Work by Archdeacon, Fellows, Negami and Hliněný](https://thomas.math.gatech.edu/PAP/cover.pdf#page=4) reduced the problem to ruling out a finite planar cover of a single graph, $K_{1,2,2,2}$.

Both manuscripts were prepared with [Schematic](https://schematic.tech)’s proof engine [Hydra](https://github.com/schematic-tech/math).

## Simplified proof

The [short manuscript](simplified/negami-proof.pdf) rules out a balanced choice of one corner per vertex in a plane cover of the octahedron. Groups of triangles give a cubic map. Prices assigned to its angles force incompatible bounds on their total by Euler’s formula.

From the repository root, run

```sh
bash simplified/supplement/verify.sh
```

The command requires Bash and a C++20 compiler. It generates the colours and prices from the graph rules, then checks the resulting integers independently. The [build and verification instructions](simplified/README.md) and [LaTeX source](simplified/negami-proof.tex) are in `simplified/`.

The [Lean proof](simplified/lean/) establishes Theorems 1.2 and 1.3 of the short manuscript. It rules out a finite planar cover of $K_{1,2,2,2}$ and proves the stronger obstruction for balanced corners. The passage from this graph to the full conjecture uses the [published reduction](simplified/notes/literature.md). To regenerate the assignment and check both theorems, run

```sh
bash simplified/lean/verify.sh
```

## Original proof

The [original manuscript](negami-proof.pdf), its [LaTeX source](negami-proof.tex) and its [supplement](supplement/) are at the repository root.

### Abstract

We give a finite system of integer inequalities to exclude every finite planar cover of the octahedral graph with one additional universal vertex. Contracting the stars of the universal label gives a plane map of bounded degree, in which repeated contacts are allowed. Two successive redistributions of the Euler defect give incompatible bounds on the total charge. The first uses local words and turns. The second uses prices for entire vertex neighbourhoods, signed amounts on the two sides of a contact, and coupled bounds on short face walks. All longer faces are handled by a uniform bound per position. The finite verification has no parameter depending on the number of sheets. The published reduction to $K_{1,2,2,2}$ gives the planar cover conjecture for connected graphs.

### Verification

Run the [verifier](supplement/verify.sh) from the repository root on 64-bit little-endian Linux with Bash, GNU utilities, `flock`, Zstandard and a recent Rust compiler (tested with `rustc 1.97.1`).

```sh
work=$(mktemp -d "$PWD/.verify.XXXXXXXX")
bash supplement/verify.sh "$work"
```

Allow tens of GiB of RAM and about 20 GiB of disk space plus temporary space. The [verification guide](supplement/CLAIMS.md) maps each calculation to the paper. Build the [LaTeX source](negami-proof.tex) with `latexmk -pdf negami-proof.tex`.
