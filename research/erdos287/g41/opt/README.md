# Signed correction for the fixed table

The [integer routines](bound.py) in this directory implement the correction used in [the final assignment](../assign/Packing.md). Use the [final table](../assign/signed.json) and its emitted levels for G41. Earlier fitted parameters are exploratory.

## Checking a fixed table

The [integer replay](bound.py) reads just the fixed table. It enumerates every sorted profile with $r\ge2$, entries at least 4 and $0\le j=n-\sum_i\lambda_i<r$. For each $r,j$ it checks the sum of the ordering counts against the corresponding number of ordered compositions. It computes the marked subsets by processing one occurrence at a time. This counts each subset once even with repeated bins. It checks the minimum factor and number of factors of each negative profile.

For the switched integral let $u_i=n\alpha_i-\lambda_i$ and $0\le\delta=n(t-1)\le n\,10^{-10}$. The cube slice at $\sum_i u_i=j+\delta$ has all vertices of the form $j$ ones, one $\delta$, and zeros up to permutation. A fractional pair could be perturbed in both directions, so it cannot occur at a vertex. Convexity of $\prod_i(\lambda_i+u_i)^{-1}$, followed by permutation averaging of each vertex, bounds its slice average by

```math
B(\lambda,j)=
 \frac{[z^j]\prod_i(\lambda_i+1+\lambda_i z)}
      {\binom{r}{j}\prod_i\lambda_i(\lambda_i+1)}.
```

Indeed discarding the displaced coordinate $\delta$ in the vertex only increases the integrand. For the slice volume $p_r$, the density of the sum of $r$ independent uniform variables on $[0,1]$, convolution gives $0\le p_r\le1$ and $p'_r(u)=p_{r-1}(u)-p_{r-1}(u-1)\le1$ almost everywhere. Hence the contribution is at most

```math
\frac{n(-A(x))_+ B(\lambda,j)}{\prod_i\operatorname{mult}_i(\lambda)!}
 \left(\frac{\sum_{a<j}(-1)^a\binom ra(j-a)^{r-1}}{(r-1)!}
 + n\,10^{-10}\right).
```

This includes profiles entering at $j=0$. A single factor has no marked bin at the required total. Only totals at least one are covered here.

For the direct estimate use the [G23 curves and monotonicity](../../g23/packing/prices.md). With $A=sU$, $B=sL$ for the two normalized curves, the increments of $A$ between grid indices $i,i+1$ above 2 are between $B_j/(j+1)$ and $B_{j+1}/j$, where $j=i-H,\ H=200000$. The increments of $B$ have the same bounds with $A$ in place of $B$. The initial numerators through 2 are 2 and zero. These bounds follow by integrating the delayed equations over the grid interval. Round outwards at scale $10^{15}$.

Split each mark bin into eight equal pieces. The logarithmic mass of a piece with endpoints proportional to $a,a+1$ is bounded using $2\sum_{k=1,3,\ldots,23}t^k/k$ with $t=1/(2a+1)$ and remainder at most $2t^{25}/(25(1-t^2))$. Within each piece a uniform variable stochastically dominates the normalized logarithmic law. Using the uniform variable raises the cost of either sign because the upper curve decreases and the lower curve increases in the remaining level. Group pieces by their summed lower endpoints using convolution of the absolute volume bounds. Within each group the remaining offsets sum to a sum of $r$ independent uniforms in sub-bin units. Integrate by the exact cumulative distribution at multiples of $1/512$, from inclusion-exclusion on the cube, charging each interval at its largest total mark and rounding the resulting $s$ down to the curve grid. The sign determines both the curve enclosure and the volume enclosure. Explicitly divide by the factorials of the bin multiplicities.

See [the final outputs](../assign/full.txt) and [the separate integration](../second/README.md) for the numerical results.
