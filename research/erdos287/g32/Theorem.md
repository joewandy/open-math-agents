# A forced gap when the first denominator is small enough

**Paper theorem.** Take any integer $M$ with $\log\log\log M\ge300$, in natural logarithms. Then

1. There are two consecutive integers $z,z+1$ with $.16M<z<z+1\le M$ omitted by **every** subset of $\{2,\ldots,M\}$ of reciprocal sum one.
2. Consequently any exact unit sum with largest denominator $M$ and first denominator $A\le .16M$ has a gap at least three.
3. In particular for **every** $M=7\cdot131^r$ in this range, $r$ a positive integer, **every** strictly increasing list of distinct denominators above one ending at $M$ and summing reciprocally to one has such a gap. These maxima really occur.

This is partial progress on Erdős 287. The theorem leaves starts above .16 of the maximum for the general case. The proof uses published unconditional bounds on primes. Their use and the analytic estimates in this argument are on paper. The finite implication from the moments and placement can be checked separately.

## Proof

For the first assertion use the integer construction in [Forms](Forms.md), the weighted classical prime estimate in [Distribution](Distribution.md) and the simultaneous seven-group bound in [Moments](Moments.md). The latter produces a common parameter for primes in two groups. Every such pair gives two adjacent compulsory omissions at the prescribed locations. No assumption of independence of the primalities is made.

For the second, the span of the list contains those two sites. Each endpoint of the span is selected. Thus a selected entry precedes the pair and another follows it. Two successive entries straddling the pair differ by at least three.

For the third write $P=131^r$. In a list ending at $7P$, let $J$ contain the cofactors of the selected multiples of $P$. Multiplication by $P$ and reduction modulo 131 kills all terms outside that row, after cancellation, and gives $\sum_{j\in J}1/j=0\bmod131$. Also $7\in J$. The cleared numerator on that row, using denominator 420, is $131m$, where $1\le m\le8$ since all seven weights sum to 1089. The weights in order are $420,210,140,105,84,70,60$. Reduction modulo 7 now gives $5m=4\bmod7$, hence $m=5$. Remove the mandatory weight 60 and divide by 7. We need 85 from $60,30,20,15,12,10$. Reduction modulo 5 excludes 12. The sum excluding 60 is now only 75. To finish, 25 must be $15+10$. Hence $J=\{1,4,6,7\}$. This gives $A\le P=M/7<.16M$. The first two assertions apply to this very list.

For attainability take the disjoint union

```math
\{2,3,7,84\}\ \cup\
 \bigcup_{i=1}^{r-1}131^i\{1,2,21\}\ \cup\
 131^r\{1,4,6,7\}.
```

The packets have different 131-adic valuations. Their unscaled reciprocal sums are $83/84,\ 130/84,\ 131/84$. Since $130/131^i=1/131^{i-1}-1/131^i$, the scaled total is exactly one, including $r=1$. The maximum is $7P$ and the minimum is 2. This explicit construction does not use the earlier asymptotic results. For the particular registered band the exponent interval is

```math
\left\lceil\frac{\exp(\exp(300))-\log7}{\log131}\right\rceil
 \le r\le
 \left\lfloor\frac{\exp(\exp(301))-\log7}{\log131}\right\rfloor .
```

It is nonempty since the difference of the unrounded endpoints exceeds two. The band itself is finite. The first three assertions have no upper cutoff.

## A criterion for other maxima

For any $M=Kp^r,\ 1\le K<p,\ p$ prime, $r\ge1$, in the same range, examine the subsets $J\subseteq\{1,\ldots,K\}$ with $K\in J,\ \sum_{j\in J}1/j=0\bmod p$. If every such $J$ has $\min J\le .16 K$, the proof works without further assumptions. Require a nonempty collection of masks for credit as an attainable family. The earlier [G28 exactMask theorem](../g28/proof/G28Rows.lean) realizes each such mask for $M\ge2^{17000}$. Only the explicit family above is needed for the main example.

## Comparison with earlier tests

The usual harmonic argument for a list with all gaps at most two gives $\log(M/A)\le2\sum_{s<M,\ s\ {\rm selected}}1/s<2$, so $A>e^{-2}M$. At $K=7,\ p=131$, the forced site $M/7$ is **above** that lower bound. G28's cutoff is zero here. Even the exact harmonic comparison leaves room since $7<e^2$. In fact the earlier [G28 written latest-start result, equation (2)](../g28/Optimal.md) gives an exact list with first term $P$ at this scale. We do not need that stronger realization for the theorem. Applying G28 alone to the two blind examples with cofactor 8 already rules out those maxima.

The [G30 window bounds](../g30/Sharp.md) allow isolated holes. Neither those density estimates nor the listed upper cutoffs give a uniform theorem on this family throughout the band. Some individual maxima could already be covered by other pairs. We claim a uniform family conclusion relative to the results inspected, without a count of individually new integers or a priority claim. The two missing sites in this proof may be below $M/e$, which is precisely why the prime argument alone does not decide arbitrary starts.

The change of framework matters in both directions. The endpoint carries the allowed start to the distance graph. The graph returns *positions of omissions* to the same ordered list. Deleting the forced start loses the guarantee those sites are in the span. Deleting the graph leaves the harmonic overlap $e^{-2}M<A\le M/7$. The [original rough-number graph](Graph.md) remains a different and unproved sufficient condition.
