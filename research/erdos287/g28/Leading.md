# A short route to the two leading terms

The main comparison needs neither the parity correction nor any estimate on adjacent primes. Here is that argument in full. It uses the grid and prime reserves from [Return](d/Return.md) and the digit descent from [Optimal](Optimal.md). These matching upper bounds are paper proofs.

For an exact list with first term $m$ and maximum $N$, let $g$ count the starts $i\in[m,N-1]$ with both $i,i+1$ absent. Let $L=\log N$, $\ell=\log L$, $c=\exp(-2)$ and $c_m=\exp(-2+2/m)$. Write $x_+=\max(x,0)$. As $N$ tends to infinity,

* at an attainable maximum the fewest misses are $(cN-\Phi)_++O(N\ell/L)$, where $\Phi$ is the best minimum on the endpoint row defined in [Optimal, §1](Optimal.md#1-an-endpoint-test-with-an-attainable-bound),
* with prescribed feasible endpoints $2\le m\le .36N$ the fewest are $(c_mN-m)_++O(N\ell/L)$. One can keep the prescribed rows of [Fixed](Fixed.md) as well.

The error is uniform. Indeed $c\le c_m\le1/\mathrm e<.37$. For lower bounds use $N+1\le\exp(2)(m+g)$ and $m\le\Phi$ in the first case. For the second, spend $1/m$ before applying the same charge to the rest of the list, as in [Fixed, (1)](Fixed.md#charging-a-specified-subset). This gives $g\ge c_m(N+1)-m-2$. In either case $g\ge0$.

## An inexpensive alternating tail

In the first case fix the whole maximizing grid mask, including the omitted sites. If $N$ itself divides the least common multiple through $\lfloor\sqrt N\rfloor$, fix just $N$ and take $\Phi=N$. In the second case fix the two ends and compatible grid masks at all the prescribed bases. Retain the masks throughout, even where a site falls before the tail. Use the following parameters.

| Endpoints | Mass spent separately $r$ | $z$ | Earliest fixed selection $f$ |
|---|---:|---:|---:|
| Maximum only | 0 | $c$ | $\Phi$ |
| Both | $1/m$ | $c_m$ | $m$ |

Set $a_0=\lceil z N(1+\ell/L)\rceil$. Start with an alternating pattern on $[a_0,N]$ ending in a selection, and when $m$ is prescribed truncate it below $m$. Write $a$ for the left endpoint of the resulting interval. It lies in $[.13N,.37N]$ eventually. Pairing consecutive terms bounds its alternating mass above by

$$
         \tfrac12\log(N/a_0)+O(1/N)
         \le 1-r-\tfrac12\log(1+\ell/L)+O(1/N).
$$

Impose the fixed bits. Empty the remaining proper-power rows above the square root and the unassigned ordinary rows of primes above $N/H$, where $H=5\cdot10^{11}L\ell^6$. Put in the two reserves for the remaining rows and for the final grid correction. The total upward change in mass is at most $r+o(\ell/L)$. Indeed the fixed masks apart from the separately charged first term have negligible mass by [the row bounds](Fixed.md#cost-of-fixing-the-masks). The prime reserves have mass $O(1/(L\ell^2))$ and the final grid reserve has mass $O(N^{-.095})$. The resulting mass is strictly below one.

All the emptying or overriding together touches only $O(N\ell/L)$ sites. For the short prime rows, sum the prime-count upper bound

$$
             \sum_{j\le H}\pi(N/j)
              \ll \frac{N}{L}\sum_{j\le H}1/j=O(N\ell/L).
$$

The proper powers and fixed rows together contribute $o(N/L)$ more by the bounds above. Therefore on the alternating tail the number of new misses is $O(N\ell/L)$. This is the step at which the finer argument in [Parity](Parity.md) instead keeps track of the order of the compulsory zeros.

## Return to an exact sum

Fill every remaining free site in the tail, one at a time, recomputing each affected ordinary prime correction within its own reserve. The final corrected mass exceeds one by a fixed positive amount for large $N$. Indeed if $m\ge3$ is prescribed then $a\le .36N$ eventually, and this bound also holds for a free start. The full harmonic mass is at least $\log(1/.36)>1$, with $o(1)$ losses. For $m=2$ the full tail alone has mass $1+o(1)$ and the separate first term supplies $1/2$.

The [crossing argument](d/Return.md#3-one-path-to-exact-mass) gives exact mass one. No deletions accumulate. The final deletions are confined to the two reserves, costing at most twice their size in pairs. The additions cannot spoil any existing pair inside the tail. Pairs beginning before the tail, including the edge into the tail, cost at most $(a_0-f)_+$, because no selected site lies below $\min(f,a)$. Thus

$$
                       g\le(zN-f)_++O(N\ell/L).
$$

This proves both formulas. It also proves their versions for an individual endpoint mask with its own minimum in place of $\Phi$.

For the two examples the grid minimum can be $N/8$ and cannot be any larger. Hence the limits of the two minimum fractions are $\mathrm e^{-2}-1/8$ with a free start and $1/\mathrm e$ at start 2. No assumption on the distribution of parity changes, a prime-pair count or Sloan's lower bound is needed for these two limits.
