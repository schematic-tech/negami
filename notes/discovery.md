# Finding the prices

Which inequalities *must* hold with equality? This question turns
part of the search for a discharging proof into linear algebra.

## Start with information shared by two owners

In a hypothetical plane cover of $K_{1,2,2,2}$, contract each star of
the singleton label to an *owner*. Delete loops and merge strips of
edges bounding empty digons. A remaining edge is a *contact*, and its
place at either end is a *slot*. A turn goes from one slot to the next.
Mark the turns on faces of length at least four. Call triangles and
quadrangles short, and faces of length at least five long.
For degree $d$ and $m$ marks, set $c=12-2d-m$.
Euler's formula gives

$$
\sum_v c(v)=24+3\sum_{k\ge5}(k-4)f_k,
$$

where $f_k$ counts faces of length $k$. Start with the charge $-c$.
Even a tiny loss per owner could consume the constant 24 as the
number of sheets grows.

Give one end of a contact a price and the other its negative.
What information can both ends use? Record the ordered word of leaf
label pairs in the strip. At the far end the word is reversed and
the coordinates exchanged. On a triangular side the third contact
lies immediately beside the strip at the far owner. Thus a cancelling
price can depend on several consecutive words. A *declaration* records
the cyclic list of strip words and, between them, the third words or
marks.

Next price a turn. Add its price at the owner and bound the sum
around each face. Also price both sides of a contact, requiring
their sum to cover the two ends. Keep the unused amounts in these
inequalities. They give a face allowance $b(F)\ge0$, including half
the contact slack on each incident side. Some prices depend on a
tag chosen once for the whole declaration.

Measuring one unit of defect in billionths and adding $209\,000c(v)$
back at each owner gives balances $a(v)$ satisfying

$$
\sum_v a(v)+\sum_F b(F)=-24c_0-\sum_{k\ge5}W_k f_k,
\qquad c_0=999\,791\,000.
$$

If $b$ and the additional $W_k$ per long face cover the cost of
making every balance nonnegative, the constant term gives a
contradiction. Thresholds on score per slot divide the work.
Give 104,290 low declarations individual corrections. Let 542,030
high declarations and the remaining class, called exterior, fund
payments. The thresholds are design choices. Coverage of the specified
ranges requires a separate enumeration.

## A square that forces equality

At a low turn following slot $i$ write $t_i=X_i+y_i$ for the
default amount plus its correction. At a contact between lows add
the combined price $P=p_D+p$ on the side after its first slot and
subtract it before. The owner and the short all-low face require

$$
\sum_{i\text{ at }v}t_i\ge -a(v),\qquad
\sum_{i\text{ on }F}t_i+\sum_{s\text{ on }F}\chi_s P_s\le b(F),
$$

where $\chi_s$ is the side sign. Count each occurrence. The price for
the reverse reading must give the same charge on the same side.

Low declaration 0 has four marks. Its strip words have dictionary
indices $38,488,1024,805$. The first and third are opposite readings,
as are the second and fourth. On copies
of the declaration match slots $0$ to $2$ and $1$ to $3$ with no
change of frame. Crossing a contact and leaving by the preceding
slot gives the successive departures $0,1,2,3$ and returns to $0$.
This formal quadrangle uses each turn once and both signs of each
contact type. The signed prices disappear.

Here $d=m=4$, so $c=0$. The four sides account for all ends and
the four turns use one quadrangle allowance. Hence $b(F)=-a(v)$.
In the supplied tables the two
bounds on $\sum_i t_i$ are both $3\,502\,172\,229\,348/2\,395\,008$.
The first four defaults sum to $823\,897$. Subtraction determines
$\sum_i y_i$ exactly before deciding any one $y_i$. No extension of
this square to a plane cover is assumed.

The search generalizes the square by putting nonnegative weights $w_F$
on short all-low walks. Balance the two signs of each free contact price.
Then each turn of a declaration $v$ has the same weighted count
$n_v$. Indeed the counts before and after each slot agree. A contact
fixed by direct reversal contributes one of each at the same slot.
Whenever

$$
\sum_F w_F b(F)+\sum_v n_v a(v)=0,
$$

the weighted sum of the nonnegative face and owner slacks is zero.
Every inequality with positive weight is forced tight. One can solve
these equations by sparse elimination and search in the remaining
variables.

One freedom is easy to exploit. Give each low slot a number $u_i$.
For a contact from $i$ to $j$ with chart $g$ taking the second frame
to the first, make the changes

$$
\Delta t_i=u_i-u_{\mathrm{next}(i)},\qquad
\Delta P(i,j,g)=-u_i+\sigma(g)u_j,
$$

where $\sigma(g)$ is $+1$ for a direct chart and $-1$ for a reflection.
Owner sums telescope. On a side the signs at its ends differ by the
factor $-\sigma(g)$, so the change in price cancels the two endpoint
terms. Every all-low face cost stays fixed. Along a run of lows on a
mixed face only the two exposed ends remain. Thus we can adjust the
boundary terms without disturbing the closed equations.

## What to remember at an exposed end

A mixed short face has maximal runs of one, two or three low turns.
Each run must fit within its share of $b(F)$ plus grants. Net grants
over the map must fit within the high and exterior balances.
Put a level at each contact leaving a run and charge it with
opposite signs on the two sides. More generally, use $-A$ before
and $B$ after, requiring $A\le B$ for each possible pair of
observations. Both sides may now use information about the adjoining
high slots. If a refinement reverses this inequality, add $(A-B)^+$
to both a charge and its grant and bill the high owner for the grant.
This restores a nonnegative sum across the contact. Adding all such
charges to the face costs therefore preserves the summation argument.

Consider a triangle with two lows and one high. Maximizing the two
exposed charges independently can use incompatible high declarations.
Maximize their sum over one common high corner, deducting its available
payment once. To bound the high owner's total bill, maximize around its
cyclic list, keeping one neighbour choice at a slot for both adjacent
turns. A dynamic program fixes the starting state, extends by one slot
at a time and closes at that state.

At an exterior owner, start with a budget $2h$ for each contact.
Give the two sides $s,\bar s$ amounts $\lambda_s,\lambda_{\bar s}$
with that sum. A turn seeing two sides $s,t$ can require
$\lambda_s+\lambda_t\ge D$. If the current lower bound on the
opposite side $\bar t$ is $\ell_{\bar t}$, side $t$ can provide
at most $2h-\ell_{\bar t}$. Thus we can raise the lower bound on
$s$ to at least $D-2h+\ell_{\bar t}$, and likewise with $s,t$
interchanged. If the bounds settle with every opposite pair within
budget, take the midpoint

$$
\lambda_s=h+(\ell_s-\ell_{\bar s})/2.
$$

Adding the two inequalities just used gives the required lower
bound on the sum. For the ordinary payments a single choice of
amounts works for every exterior owner.

We can use the same calculation with $h=0$. Now the two amounts
are opposite and cancel when added to the fees on a contact.
Suppose the default fee at side $s$ is $f_s$. Begin with
$\ell_s=-f_s$ so each adjusted default is nonnegative. On certain
triangles and quadrangles the low run needs a different fee. If
the fees there are $f_s(F),f_t(F)$ and an amount $J_F$ remains
available at that corner, require

$$
\lambda_s+\lambda_t\ge -f_s(F)-f_t(F)-J_F.
$$

The two adjusted fees then total at least $-J_F$. The cancellation
works even if some of the actual fees are negative. We can choose
the amounts separately for each registered exterior declaration
provided the choice works for *every* placement at *every* turn of
that declaration. The common choice for omitted declarations uses
a reserve at the distinguished slots. This is how the 374 fees in
[Appendix G](../paper/potentials.tex) enter the proof.

For long walks, split a side cost between its two ends.
Charge each low turn for its correction and its two incident bounds.
After direct payments the resulting cost is at most $67\,000\,000$
per position. Adding the default bound gives $86\,057\,632$, less
than $W_k/k$ even at $k=5$. This avoids a cutoff on face length.

## From a numerical search to integers

With lookup rules fixed, a particular walk or bill can give a sparse
linear inequality in the prices. The two bounds at an exterior turn
are examples. Projected Newton steps and linear optimization on
reduced lists give candidate prices. To reduce the largest violation,
vary prices appearing in the troublesome rows and use dual weights
to select further variables. A recurring violation can suggest
which information to keep in a finer lookup.

Rounding each entry separately risks breaking an equality. Keep
affine formulas for dependent prices, round free values on a grid
and solve smaller correction problems for any remaining violations.
The low table uses denominator $179\,625\,600\,000$,
a common multiple of $2\,395\,008$ and the $28\,800\,000$ used for
boundary prices. In this solution the 14,004 low declarations selected
for finer lookups have zero owner balance. The other 90,286 have
positive balance. All enter the comparisons.

The numerical search supplies candidates. The proof takes the
resulting integers as given, establishes coverage of the local tests
and checks the inequalities with exact arithmetic. It needs neither
optimality nor a bound on the numerical error of the search.
