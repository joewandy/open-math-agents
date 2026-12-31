# G36 · A specified maximum at a substantially smaller scale

For every integer $r\ge1$ put $p=485432477$ and $M=22p^r$. There is a strictly increasing list of integers greater than one with reciprocal sum one and last entry $M$. **If $\log\log\log M\ge65$, every such list has a successive difference of at least three.** All logarithms are natural. This is a written proof using explicit classical estimates. The Lean proofs establish attainment and the small first entry unconditionally and the gap conditional on the sample geometry and three score bounds.

An individual example fixed without selecting any prime hits is

```math
M_*=22\cdot485432477^{\,2^{\,2^{95}}}.
```

Indeed $2^{95}\log 2<\log\log M_*<2^{95}\log 2+5$, since $1<\log p<\log(22p)<100$. Thus $65.47<\log\log\log M_*<65.50$ by rational bounds.

## The guarantee at every cap

At every integer cap $M$ in the stated logarithmic range, two consecutive integers $z,z+1$ satisfy

```math
.139M<\frac{.98}{7.0001}M<z<z+1\le M
```

and are absent from **every** exact sum through that cap. The pair can depend on the cap. A list ending at $M$ and starting at or below $.139M$ must cross both omitted sites. Take the last selected entry below the pair and the next one, which exists since $M$ is selected. Their difference is at least three.

Here is the proof. On the [eight groups of forms](Sample.md), use the [signed scores](Scores.md) and [transfer to the actual arithmetic sums](Estimates.md). Their common normalization is positive and

```math
[2S_1H-H^2]\ \ge 2.62
                      > 1.214+1.392 \ \ge [D_1+U_1].
```

If all hits at each sample integer were confined to one group, Cauchy's inequality would give the reverse comparison. Thus there is an integer $n$ with prime values $P=T_i(n),\,Q=T_j(n)$ in distinct groups, $g_i<g_j$. Put $\Delta=h_j-h_i$. Then $.9999S<\Delta<7.0001S$ and $\Delta$ divides both $d_i$ and $d_j$. Hence

```math
z=\frac{Dn+u+h_i}{\Delta}=\frac{d_i}{\Delta}P,\qquad
 z+1=\frac{Dn+u+h_j}{\Delta}=\frac{d_j}{\Delta}Q .
```

Use $.98SM<Dn\le.99SM,\ 0<u+h_i<u+h_j<.0001 SM$ for the claimed positions.

For each hit $P$, we have $P^2>M$ and $m!\,m<P$ for $m=\lfloor M/P\rfloor$ by [Sample §3](Sample.md#3-check-both-sizes-separately). If any multiple of $P$ is selected, multiply the reciprocal identity by $P$ and reduce modulo $P$. The inverses of the selected cofactors $j\le m$ have sum zero in that field. But multiplying by $m!$ gives a positive integer at most $m!\,m<P$, impossible. The same applies to $Q$. This proves the common omission.

The new step in the prime argument assigns the length of the test for a second hit to each term **after retaining the actual product at the remaining ordinary coordinates**. Every crossed term fits the distribution bound. Only then do matching coordinates permit integration with their shared length. Holding the short budget at its maximum fails the scalar comparison with these same coefficients. The proof uses no estimate of primes in progressions beyond the square-root level. Its external inputs are [listed here](../g32/Inputs.md) and used with explicit parameters in [Sample](Sample.md).

## Why the assigned maximum is decided

Set $C=232792560=\operatorname{lcm}(1,\dots,22)$. Primality of $p$ and all numerators used here have direct checks and [kernel proofs](lean/G36End.lean). At an exact list ending at $M=22p^r$, let $A$ consist of the cofactors $j$ with $jp^r$ selected. Multiplication by $p^r$ and reduction at $p$ gives

```math
22\in A,\qquad \sum_{j\in A} C/j=0\bmod p .
```

All other terms vanish on reduction. But $\sum_{j=4}^{22} C/j=432407505<p$. Thus $A$ contains some $j\le3$. This puts the start at or below $3M/22<.139M$ and proves the gap assertion.

For attainment take the union of the packets

```math
\begin{split}
 &\{2,3,7,44,935,79560,6466460,232792560\},\\
 &p^j\{1,2,3,4,520,813960,19399380\}\quad (1\le j<r),\\
 &p^r\big(\{3,4,\ldots,22\}\setminus\{18,20\}\big).
\end{split}
```

Multiplication of a packet scales each entry. The packets are strictly separated. Before scaling, their reciprocal sums over denominator $C$ have numerators $C-1,p-1,p$ respectively. After scaling the total numerator is $C-1+(p-1)\sum_{j=1}^{r-1}p^{-j}+p^{1-r}=C$, also for $r=1$. The maximum is exactly $M$.

## What this gains and what it leaves

The top packet witnesses a legal top row with minimum cofactor 3. By the additional paper construction in [G28, equation (2)](../g28/Optimal.md#2-computing-the-part-of-the-endpoint-bound-relevant-to-coverage), at these scales there are exact lists whose **first** entry is $3M/22$. This exceeds $M/e^2$, so the elementary bound $\log(M/\min A_{\rm list})<2$ for lists without a large gap does not settle all starts here. This latest-start comparison is independent of the gap proof above.

The example was correctly discarded by G34 in the range beginning at third logarithm 300, where G33 already reached beyond $3/22$. The prescribed integer $M_*$ lies below that range. G36 removes this example and a family of others from those left undecided by the earlier criteria. More generally, the same argument applies at any attained maximum in the new range where an independent argument forces the first entry at or below the position guarantee. The common pair alone need not lie above later starts. The proof does not settle arbitrary late starts, the continuous range left by existing finite certificates or Erdős 287 in full. We make no claim of priority over other work.
