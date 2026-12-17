# Angle prices

Run `bash verify.sh` in this directory to construct an assignment and
check Proposition 5.1. To save the checked integers, use
`bash verify.sh --save angles.txt`. With an existing assignment,
`bash verify.sh angles.txt` skips the numerical search.

## Checking an assignment

The checker uses [verify.cpp](verify.cpp), [map.hpp](map.hpp),
[motion.hpp](motion.hpp) and [faces.hpp](faces.hpp). It has no
dependency on the search code. For a serial build with a C++20 compiler,

```sh
c++ -std=c++20 -O3 verify.cpp -o verify
./verify < angles.txt
```

1. [map.hpp](map.hpp) builds the five vertex lists and the 58
   initial link symbols. It enumerates all initial triples of
   outward symbols. At each round it collects the two colours at
   each port, including the reverse order for the other side.
   It extends each triple by taking the product of the three lists
   of possible far pairs. Every angle index comes from a complete
   vertex assignment.
2. [verify.cpp](verify.cpp) adds the three prices in each final
   assignment and compares the largest sum with $q/2$.
3. [motion.hpp](motion.hpp) computes the permutations of the 48
   frames induced by these steps. It counts the retained dots, stores
   a subset of the eight repeatable triples and counts corners up to
   four. Each step reads the starting link and the turn at its far end.
4. [faces.hpp](faces.hpp) makes a directed graph using both orders
   at every angle. It orders the symbols by decreasing total degree
   in this graph. For each possible least symbol, start in frame
   $(0,2,4)$. Build
   two tables of walks costing less than $q/2$, one from this state
   and one back to it. In each table, for a given endpoint state
   and record it suffices to keep the cheapest walk. Test all joins
   of two such walks by a middle step. Every nonempty walk costing
   less than $q$ has a step containing its midpoint in price, even
   if it visits its starting state more than once.

All checks use integers. The implementation allows up to 64 rounds, an
even quota $0<q\le 2^{48}$ and prices in $[q/20,q]$. Each of the
two tables uses at most nine steps. A join adds three prices or sums
of prices, each at most $q$. The lower bound test multiplies an
individual price by twenty. These operations fit in signed 64-bit
integers. A step reads at most four corners on a link and one at a
turn, so a join has at most 95 retained dots. Each count fits in
one byte. A failed check gives a nonzero exit status.

## Assignment format

The file consists of whitespace-separated decimal integers. Symbol
indices start at zero. Sort tuples lexicographically, using numerical
order for integers and ASCII order for port letters.

* The first integer gives the number of rounds.
* Each round starts with its number of nonzero colour entries.
  Each entry `t i j v` prescribes $C(t,i,j)=v$ in that round,
  using the symbol indices at the **start** of the round. Entries
  may occur in any order. Other colours are zero.
* Next give $q$, then one price for each distinct final angle in
  increasing order of `(t, min(i,j), max(i,j))`.

The turn codes are 0 for no operation, 1 for a straight corner
without a dot and 2 for a dotted straight corner. The initial symbols
are the distinct tuples `a,b,code,x,y` in the following table.

| Link | Ports a and b | Code | x and y |
| --- | --- | --- | --- |
| Short edge | $y,\ell,d$ with at most one $d$ | Twice the bend bit plus the dot bit | Both $-1$ |
| Edge of $M$ | $e,m$ | Switch bit | Dot bit at an $e$ end and $-1$ at an $m$ end |
| Path link | $P_e,P_y$ | Number $r$ from Section 4.1 | Both $-1$ |

The program uses the letters `d,e,l,m,p,q,y`, with `l` for $\ell$,
`p` for $P_e$ and `q` for $P_y$. On a short edge with an end $d$
the dot bit is zero on both sides. The two sides of a path link use
the same $r$. The side with two $P_y$ ends reads one extra dot.

In a dot bit, 1 means the dot lies on the selected side. For each
following round index the extended symbols in order of parent
index, then the two near colours, then the two far colours, selected
side first at each end. These are the columns of (4.2). The sets
of possible pairs come from the preceding assignments as in Section 5.1.

## Finding an assignment

[search/generate.cpp](search/generate.cpp) starts from the graph rules
without an input file. It alternates between improving the prices and
refining the link symbols. It passes the integer checker only the
functions and prices. The computation proves an existence statement,
so any assignment passing the checker suffices. The table in Section 5
records one such run.

The numerical search is a heuristic. It takes 12 as the face quota.
Initially assign weight 2 to an $e$ port, zero to a path port
and 1 to every other port. The starting price of a turn is the sum
of its two weights, so each vertex spends exactly 6. The first
colour rule records features of the adjacent link, for example
whether the edge of $M$ at an end of a path with $r=0$ is a switch.

* [system.hpp](search/system.hpp) maintains inequalities $Ax\ge b$.
  A row records an excessive vertex sum or a deficient face sum.
  The search also calls the integer walk test, using trial prices
  on a grid with spacing $2^{-32}$. [walks.hpp](search/walks.hpp)
  traces predecessors in the two tables to recover the inequalities.
  During the fit it samples violations and reuses walks near the
  target.
  [project.hpp](search/project.hpp) uses accelerated gradient steps
  to reduce the sum of squared violations, with a penalty for large
  moves.
* [colours.hpp](search/colours.hpp) uses violations as votes for pairs
  of consecutive angles. Name the four positions of (4.2) $A,B$ above
  and $C,D$ below. Face inequalities vote on $AB,CD$ and vertex
  inequalities on $AC,BD$. For example $w(X,b)$ is the weight of votes
  with an angle from class $X$ at $A$ and angle $b$ at $B$.
  If all four tables came from one joint distribution, its weight
  with $A$ in $X$ and $D=d$ would be at most
  $\sum_b\min(w(X,b),w(b,d))$. Passing through $C$ gives a second
  bound. Sum the smaller bound over $d$. If it falls short of the
  votes for $X$ at $A$, the search considers a colour that tells the
  other three positions whether $A$ belongs to $X$. The next round
  starts from the prices of the parent angles.
* [round.hpp](search/round.hpp) looks for inequalities forced to
  equality. A nonnegative dependence among the rows of $[A,-b/6]$
  would force every row receiving positive weight to be tight.
  A least-squares calculation suggests rows of this kind. Gaussian
  elimination expresses the corresponding prices in terms of free
  entries. The search projects onto the remaining half-spaces with
  room for rounding, rounds the free entries to multiples of
  $1/8192$ and evaluates the dependent prices. The search
  doubles the denominator when rounding has left fractions of
  a grid unit.
* [finish.hpp](search/finish.hpp) looks for violated rows after
  rounding and repeats the construction as needed. Only the
  separate integer check certifies the result.
