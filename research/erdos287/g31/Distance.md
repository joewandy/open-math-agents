# Same optimal missed pairs, different lists

Here is a matching-order distance statement for the exact comparison. It uses [the sparse return](Return.md), [the full grid](Exact.md) and [compression of the reciprocal count](Compression.md) as paper results. We count a changed site once, so distance is the size of the symmetric difference of two selections. Take $I=[m,N]$, $.15N\le m\le.35N$, with $N$ sufficiently large. Write $G$ for the minimum number of missed pairs on **exact unit** lists with both endpoints fixed. Suppose $G<\infty$. This includes the family $N=30^j,\ m=N/5$ for large $j$ without a hypothesis about gaps.

There is a squarefree integer $P$, with

```math
\log P=(1/1.96+o(1))W ,
```

such that every target in $[.99,1.01]$ of the form $n/P$ has minimum $G$. Consider the three targets

```math
1-1/P,\quad 1,\quad 1+1/P.
```

1. **Universal separation.** Any two lists at different targets of the three differ at $\Omega(W)$ sites. This holds even if either list ignores the endpoints and the missed-pair condition and uses arbitrary distinct denominators from 2 through $N$.
2. **Joint attainment.** There are three actual lists on the original interval with those masses, using the same set of $G$ missed pairs, with pairwise distances $O(W)$.

Thus the minimum possible distance has order $W$, even requiring the **same optimal set of missed pairs**. These are the two nearest other points of that grid. This is not a claim of nearest masses without the grid constraint. All constants are uniform over the indicated endpoints. The denominator can depend on both endpoints.

## Choosing just one prime to remove

Use $\mathcal F$ from (E1) with the compressed support guarantee. Let $P_*=\prod_{p\in\mathcal F}p$. Consider $P=P_*/r$ with $r\in\mathcal F\cap[W/5,W/4]$, and test primes $p\in\mathcal F\cap[W/3,W/2]$. There are $\asymp W/L$ choices in each set by (E1) and its exceptional-site estimate. For a difference $a/P$, $a=\pm1,\pm2$, the signed row mask at $p$ must have

```math
\sum_{j\le N/p}(x_{pj}-x'_{pj})/j
                       \equiv a r (P_*/p)^{-1}\pmod p.               \tag{D1}
```

This follows by multiplying the mass difference by $p$. The denominators $j$ are units. All other terms vanish modulo $p$.

For these tests $K_p\le3T$. In the **full** initial interval of cofactors, $c_0(3T)\le 6L$ eventually, by (1) of the moving-window count and $H_0(\ell)\le H_\alpha(\ell)/(1-\alpha)$ as in [Exact](Exact.md). Apply (C1) with $\alpha=0,\ \delta=1/100$, and take an absolute $\kappa>0$ so small that $t_\delta\kappa<.04$. There are at most $e^{.1L}$ rational values of the left side using at most $\kappa L$ signs, hence at most that many residues. For a fixed $p,a$, the right sides are distinct as $r$ varies, since $r<p$. Thus at most $4e^{.1L}$ choices of $r$ fail at this $p$ for any of the four differences. Averaging over $r$, some $r$ fails at only $o(W/L)$ tested primes. Keep it. At each of the other tested primes (D1) requires more than $\kappa L$ changes. The rows are disjoint. This proves the lower bound simultaneously, with the same $P$ and no optimality assumption. Dropping a single prime cost $O(L)=o(W)$ in log. Equation (E3) gives the common minimum.

## Coupling three exact returns

Let $\mathcal B=\mathcal F\setminus\{r\}$. Pick one optimizing mask on the system with these rows removed. At all three targets use the same mask there. On each replaced row, fix everything except the $O(L)$ switches of [Compression](Compression.md) and keep every guard selected. That result and (E2) give three completions differing on altogether $O(|\mathcal B|L)=O(W)$ possible sites. The [omissions on the excluded rows](../notes/sparse.md#omitting-sites-on-the-remaining-rows) can be identical for the three inputs, since those choices serve their own row tests and avoid all of $H$ and its neighbours. This gives sets $S_i$, $i=-1,0,1$, at the start of the adaptive return. Their excesses over $y_i=1+i/P$ have denominator dividing $P_0$. To get the desired upper bound we must control the edits *after* this stage. Separate existence of three returns would not suffice.

**Choose the denominator chain once.** Use the common set $S_*$ formed by putting zeros at *all* the unguarded switches on the replaced rows, with everything else as above. Every such switch has both neighbours selected. It has no neighbour in $H$ and no omission on an excluded row touches it. The endpoints are unaffected. Thus $S_*$ has the same defects. Build the denominator chain, directed centres and central reserve from $S_*$ as in [Return](Return.md). The chain is chosen before doing any arithmetic correction, so $S_*$ need not be on the grid. Each $S_i$ differs only by filling some of these holes. No switch divides the final multiplier $D'$. Consequently no centre is a switch, and no required filling of a neighbour of a selected centre in $S_*$ can be a switch. The available centres, signs and permitted fillings work for all three. Every added one only helps adjacency. The central reserve was already separated from the unfilled switch holes.

**Count the corrections.** The [.58 schedule](../notes/averaged.md) uses exponent $.667$ in the signed-inverse step. Use only $\lceil K_q^{.667}\rceil$ recorded centres per enlargement. Their cofactors are distinct units for the prime power of that step, and the signed-inverse lemma applies to any such set. Using [the adaptive lower cutoff](../notes/adaptive.md#no-initial-power-cutoff-is-needed) $K_q=N/q\ge N^{.008}$, there are at most

```math
2\sum_q K_q^{.667}
             \le 2N^{1-.008(1-.667)}\sum_{q\le N}1/q=o(W)
```

centres across all enlargements, even bounding the last sum by the harmonic sum over integers. Each power can enlarge only once. Each toggle needs at most two neighbouring fillings. Hence all three reverse corrections together change $o(W)$ sites. Filling all remaining holes that divide the initial $Q'$ is the same pointwise operation in each list and cannot increase the distances.

**Use a common order for coarse deletions.** For each list the remaining holes are $o(N)$ in number and at distance at least two from the central reserve $B_0$. Exclude their union and its neighbours, the reserve and its neighbours, the boundary and all nondivisors of $Q'$ when choosing the common even deletion pool. The losses are still $o(N)$, and the constant real margins of [the return](Return.md) still apply. Use the same ordering, stopping separately at residual excess $z_i\le R(B_0)/2$, where $R$ is reciprocal mass. The starting excesses differ by $O(W/N)$, since each changed site costs at most $7/N$ and $1/P=o(W/N)$. Each coarse deletion costs at least $1/N$. Therefore the stopping indices differ by $O(W)$. Moreover

```math
R(B_0)/2-7/N\le z_i\le R(B_0)/2,\qquad Q'z_i\in\mathbb Z .
```

**Keep the final fine corrections close.** Put $b=|B_0|\asymp N L^{-1/16}$. This reserve can be much larger than $W$. For each $i$ use independent bits on $B_0$ of mean $\theta_i=z_i/R(B_0)$. By the [frequency count](../notes/grid.md#counting-frequencies) the probability of matching the desired mass modulo one is at least $1/(2Q')$, uniformly in $\theta_i\in[1/3,2/3]$. The whole reserve has mass $o(1)$, so this is equality of masses. In the **same fair product measure** on the $b$ bits the event $E_i$ of an exact match has probability at least $e^{-O(1)}/(2Q')$. Indeed $R(B_0)\ge b/N$ and $|\theta_i-1/2|\le7/b$, so the likelihood ratio of the biased law to the fair law is at most $(1+14/b)^b$.

Let $D_i(X)$ be the Hamming distance of a fair random vector $X$ to $E_i$. Changing one coordinate changes this function by at most one. Revealing the bits in order, the successive conditional means have increments of conditional mean zero in intervals of length at most one. This follows by coupling the unrevealed bits identically in the two branches. The exponential-moment bound for a centred variable in such an interval is $e^{t^2/8}$, by the variance argument in [the grid proof](../notes/grid.md#exact-equality). Iterating this bound and optimizing gives

```math
\Pr(D_i-\mathbb E D_i\le-u)\le e^{-2u^2/b}.
```

At $u=\mathbb E D_i$ the left side equals $\Pr(E_i)$. Therefore

```math
\mathbb E D_i\ll \sqrt{b(1+\log Q')}=o(W)
```

since $\log Q'=O(N\exp(-3L^{9/10}))$. Some single $X$ has $\sum_iD_i(X)=o(W)$. Choose a nearest exact deletion subset in each event. They are pairwise $o(W)$ apart. This last choice needs the lower bound on the probability of a match. The statement that a representation exists would give no such bound.

All three resulting lists are genuine, and no step introduces a miss. The common minimizing set of misses therefore survives exactly by (E3). Combining the changes proves the upper bound. The argument establishes a distance **between families**, with a lower bound for every pair and an upper bound on three simultaneous representatives. It makes no claim about the nearest exact list to every individual realization, or about its uniqueness.
