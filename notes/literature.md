# Sources for the planar cover argument

## The published reduction used in the manuscript

Write $A=K_{1,2,2,2}$, the octahedral graph with an extra universal
vertex. **If a connected finite graph has a finite planar cover and
cannot embed in the projective plane, then $A$ has a finite planar
cover.** This implication turns the manuscript's exclusion of $A$
into Negami's conjecture. Hliněný and Thomas state the equivalence
in [On Possible Counterexamples to Negami's Planar Cover Conjecture](https://thomas.math.gatech.edu/PAP/cover.pdf#page=4)
(2004, §1, immediately after Theorem 1.6). Their later classification of
possible counterexamples is unnecessary.

For simple graphs their projection is an onto vertex map inducing a
bijection on every open neighbourhood. A base edge lifts to a perfect
matching between its fibres. Thus every component above a connected
base still covers it, by lifting paths. For loops and multiple edges
we use local bijections on edge ends, counting each loop twice.
Replacing every edge and all its lifts by paths of length three gives
simple graphs and preserves embeddability by subdivision and suppression.
The converse direction of the conjecture follows by lifting an embedded
graph through the antipodal quotient of the sphere.

1. **Connected obstructions.** Theorem 1.3 of [Hliněný and Thomas](https://thomas.math.gatech.edu/PAP/cover.pdf#page=3)
   gives a connected excluded minor. There are 35 excluded minors, 32
   connected. The other three are disjoint unions of two graphs from
   $\{K_5,K_{3,3}\}$ and admit planar covers. In a connected graph
   containing such a minor, contract a shortest path between its two
   models to obtain their one-vertex sum, a connected obstruction.
   The 103 graphs in [Glover, Huneke and Wang](https://doi.org/10.1016/0095-8956(79)90022-4)
   and [Archdeacon's dissertation, Theorem 1.1](https://etd.ohiolink.edu/acprod/odb_etd/ws/send_file/send?accession=osu1487093435463451&disposition=inline#page=7)
   are subgraph obstructions up to homeomorphism.
2. **Cover exclusions.** By Lemma 1.2 the minor inherits a planar cover.
   For a vertex or edge deletion, delete all its lifts. For an edge
   contraction, contract its matching. When simplifying parallel edges,
   retain all lifts of one base edge per class. Theorem 1.6, credited to
   Archdeacon, Fellows, Negami and Hliněný, excludes 26 of the 32.
   Its six exceptions are $A,B_7,C_3,C_4,D_2,E_2$.
3. **Direction of the transformation.** Replace a degree-three vertex
   with distinct neighbours by a triangle on those neighbours. Do this
   at every lift of that vertex. The lifted stars are disjoint and each
   triangle fits in a neighbourhood of its star, preserving planarity and
   local bijectivity. By Corollary 1.5 a cover passes along each arrow
   in $E_2\to D_2\to C_3\to B_7\to A$ and $C_4\to B_7\to A$.
   See [Hliněný, 20 Years of Negami's Planar Cover Conjecture](https://www.fi.muni.cz/~hlineny/papers/plcover20-gc.pdf#page=7),
   Figure 6 and Corollary 9.

### Checking the 26 cases

Hliněný's [Theorems 5–8 and §4](https://www.fi.muni.cz/~hlineny/papers/plcover20-gc.pdf#page=4)
give the breakdown. Nineteen cases contain two disjoint $k$-graphs.
These and $K_{3,5}$ admit no finite planar emulator, even allowing
local surjectivity in place of bijectivity, by
[Chimani, Derka, Hliněný and Klusáček, Theorems 3.4 and 3.6](https://arxiv.org/pdf/1107.0176#page=8).
[Hliněný's Theorem 1](https://www.fi.muni.cz/~hlineny/papers/k44e-cover3.pdf#page=2)
treats $K_{4,4}-e$. Archdeacon's [Two Graphs Without Planar Covers](https://doi.org/10.1002/jgt.10075)
treats $K_{4,5}-4K_2$ and $K_7-C_4$. The remaining $D_3,E_5,F_1$
reduce to $K_7-C_4$ by the same star replacements.
[Hliněný's erratum](https://www.fi.muni.cz/~hlineny/papers/pcg-correction.pdf)
corrects the drawings of $D_{12}$ and $E_{11}$ and states that the
proofs did not use the erroneous drawings.

## Related work that the proof does not assume

[Negami](https://doi.org/10.1016/0012-365X(88)90090-8) proved the
regular-cover case. [Archdeacon and Richter](https://doi.org/10.1002/jgt.3190140208)
proved that nonplanar bases require even fold. Annor, Nikolayevsky
and Payne [exclude folds below 14 for $A$](https://doi.org/10.1007/s00373-025-02983-w).
In [Three Theorems on Negami's Planar Cover Conjecture](https://dmtcs.episciences.org/en/articles/15167/download#page=2)
(2026, Corollary 3 and Theorem 4) they prove 4-connectivity for a
minimum cover of $A$ and exclude the case where every closed apex
neighbourhood induces a wheel. In §4 they contract wheels, combine consecutive
parallel edges and bound triangle incidences to contradict Euler's
formula, following Hliněný's earlier discharging method.

[Cinna Davis's research note](https://itsdavis.com/solved-conjectures/docs/negami-planar-cover-research/)
(20 November 2026) considers mixed neighbourhoods and argues that
strips have length at most five and contracted degree is at least four. Our
manuscript proves these bounds directly and uses its own integer
inequalities for whole neighbourhoods and facial walks.

[Tomás Correia](https://doi.org/10.5281/zenodo.24877091) reports a lower
bound of 30 on the fold of a planar cover of $A$. His argument combines
computational exclusions at folds 18 and 24 with divisibility by six,
a result announced by Josse van Dobben de Bruyn at
[GEMS 2025](https://www.savbb.sk/conf/gems25/abstracts.html#debruyn)
in joint work with David E. Roberson.

[Pavel Klavík and Kamila Klavíková, Theorem 1](https://arxiv.org/pdf/2612.20189#page=2)
give counterexamples on $210k$ vertices to
[Annor et al., Conjecture 2 on semicovers](https://arxiv.org/pdf/2311.01672#page=7).
A semicover allows missing neighbours at its outer boundary. In their
210-vertex example the apex has 36 preimages and each positive label
has only 22, so the example cannot be a cover.
