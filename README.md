# Finite planar covers and the projective plane

This repository gives a [computer-assisted proof of Negami’s planar cover conjecture](negami-proof.pdf) and the code and data to verify it.

In 1988, [Seiya Negami](https://doi.org/10.1016/0012-365X(88)90090-8) proved that a connected graph has a finite regular planar cover if and only if it embeds in the projective plane. He conjectured that the equivalence holds without the regularity assumption. [Work by Archdeacon, Fellows, Negami and Hliněný](https://thomas.math.gatech.edu/PAP/cover.pdf#page=4) reduced the problem to ruling out a finite planar cover of a single graph, $K_{1,2,2,2}$.

## Abstract

We give a finite system of integer inequalities to exclude every finite planar cover of the octahedral graph with one additional universal vertex. Contracting the stars of the universal label gives a plane map of bounded degree, in which repeated contacts are allowed. Two successive redistributions of the Euler defect give incompatible bounds on the total charge. The first uses local words and turns. The second uses prices for entire vertex neighbourhoods, signed amounts on the two sides of a contact, and coupled bounds on short face walks. All longer faces are handled by a uniform bound per position. The finite verification has no parameter depending on the number of sheets. The published reduction to $K_{1,2,2,2}$ gives the planar cover conjecture for connected graphs.

*This proof and manuscript were prepared with [Schematic](https://schematic.tech)’s proof engine [Hydra](https://github.com/schematic-tech/math).*

## Verification

Run the [verifier](supplement/verify.sh) from the repository root on 64-bit little-endian Linux with Bash, GNU utilities, `flock`, Zstandard and a recent Rust compiler (tested with `rustc 1.97.1`).

```sh
work=$(mktemp -d "$PWD/.verify.XXXXXXXX")
bash supplement/verify.sh "$work"
```

Allow tens of GiB of RAM and about 20 GiB of disk space plus temporary space. The [verification guide](supplement/CLAIMS.md) maps each calculation to the paper. Build the [LaTeX source](negami-proof.tex) with `latexmk -pdf negami-proof.tex`.
