# Finite planar covers and the projective plane

[Manuscript](negami-proof.pdf) · [LaTeX](negami-proof.tex) · [Lean proof](lean/) · [Literature notes](notes/literature.md)

Theorem 1.3 excludes a balanced choice of one corner at every vertex
of a finite plane cover of the octahedral graph. Deleting the vertices
over the apex in a planar cover of $K_{1,2,2,2}$ would give such a
choice. The published reduction in Section 1 then gives Negami’s
conjecture.

## Reproduce the finite calculation

From this directory run

```sh
bash supplement/verify.sh
```

This needs Bash and a C++20 compiler such as GCC or Clang. It builds
in a temporary directory, finds the colour functions and prices from
the graph rules, and checks them with a separate integer program.
A successful run ends with `Verified` and returns zero.

The calculation runs offline. All tables are generated in the run.
The script uses up to eight threads by default when OpenMP is available.
Set `CXX` to select a compiler or `OMP_NUM_THREADS=1` to run serially.

To keep the assignment and then repeat just the integer check, use

```sh
bash supplement/verify.sh --save angles.txt
bash supplement/verify.sh angles.txt
```

Use a fresh path for `--save`. The [supplement guide](supplement/README.md)
describes the exact tests, assignment format and numerical search.

## Check the proof in Lean

With Lean 4.36.0 and Lake installed, run

```sh
bash lean/verify.sh
```

This regenerates the assignment, runs the C++ check, then checks
Theorems 1.2 and 1.3 with an independent verifier written in Lean.
To reuse the assignment saved above, run `bash lean/verify.sh --input angles.txt`.
The [Lean guide](lean/) gives the formal statements, proof structure
and trust assumptions.

## Build the manuscript

```sh
latexmk -pdf negami-proof.tex
```

The sections and figures are in [paper/](paper/). The build uses
pdfLaTeX, New PX for text and mathematics, and TikZ.
