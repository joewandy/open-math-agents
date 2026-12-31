# What one prime can rule out in Erdős 287

A partial result for the original denominator problem. All logarithms are natural unless a base is shown. The asymptotic arguments use an external theorem with no numerical onset. A separate finite argument has a Lean-checked transfer and a Python arithmetic certificate.

## Why the cofactor range matters

Let $M$ be the largest allowed denominator. Consider a prime $p$ and a power $p^e$ with $e\ge1$. At the highest power dividing a proposed denominator, integrality of the reciprocal sum at $p$ implies

```math
\sum_{j\in J} j^{-1}=0\quad\text{in }\mathbb F_p,
\qquad J=\{j:p^e j\text{ is used},\ p\nmid j\}.
```

This follows by multiplying by $p^e$ and reducing modulo $p$. At lower powers, once the higher levels have been cleared, the condition at this level has a prescribed right-hand side in $\mathbb F_p$. The cofactors up to $K=\lfloor M/p^e\rfloor$ are candidates for that level.

For $e=1$, [Peng, Lemma 2.1](https://hexagonmath.org/pdf/2612.00039v1#page=3) forces $J$ empty if
$p>\operatorname{lcm}(1,\ldots,K)\sum_{j=1}^K 1/j$.
This condition requires $K$ at most logarithmic in $p$, since the logarithm of the lcm is asymptotic to $K$. A claim that all such positions are excluded simply because $p$ exceeds a fixed power of $M$ would require far more. The results below explain a concrete obstruction.

## Robust inverse sums

**Claim.** Fix $0<a<b\le1$ and $\delta>0$. There are constants $\kappa>0$ and $K_0$, depending only on these parameters, with the following property. Suppose $p$ is prime and $K$ is an integer with

```math
K\ge K_0,\qquad K\ge(\log p)^{1+\delta}.
```

Take the $p$-units of either one prescribed parity in $[aK,bK]$, requiring odd parity if $p=2$. Delete any further $\le\kappa K$ of them. There is a common pool of at most $K/(\log K)^{1/20}$ remaining cofactors whose distinct-element reciprocal subset sums in $\mathbb F_p$ cover every residue, including a nonempty representation of zero. The statement is uniform in $p$ and allows $K\ge p$.

For instance, prescribe the presence or absence of any $o(K)$ positions. The remaining free positions can realize any compensating residue. One can also start with every denominator present and choose a sparse set to omit. Choosing even denominators for the changes avoids two adjacent omissions among those changes. Compatibility with pre-existing omissions needs its own argument.

### Input and parameter check

We use [Liu and Sawhney, *On further questions regarding unit fractions*, Proposition 5.2, pp. 16–19 of arXiv v1](https://arxiv.org/pdf/2404.07113v1#page=16) ([journal article](https://doi.org/10.1093/imrn/rnaf382)). The following specialization suffices. Write $L=\log N$, $R(A)=\sum_{n\in A}1/n$, $A_d=\{n\in A:d\mid n\}$, $Q=\operatorname{lcm}(A)$, and $\Omega(n)$ for the number of prime factors with multiplicity. For fixed $0<a<1$, assume $A\subseteq[aN,N]$ has $|A|>N^{0.95}$ and

* every prime power dividing a member is at most $S=\lfloor N\exp(-3L^{9/10})\rfloor$,
* $\Omega(n)\le5\log L$ for every $n\in A$,
* $dR(A_d)\ge\eta=L^{-1/8}$ for every prime power $d$ appearing.

Then, for $N$ sufficiently large in terms of $a$, every point of $Q^{-1}\mathbb Z$ in $[R(A)/3,2R(A)/3]$ is $R(B)$ for some $B\subseteq A$. In fact their statement permits targets from $R(A)/L$ through $R(A)/(1+1/L)$.

Here are the remaining parameters in Proposition 5.2, denoted with stars to avoid confusing them with the denominator and cofactor bounds. Take

```math
M_*=\lfloor \min(a/2,10^{-5})N\rfloor,\qquad
 K_*=\lfloor M_*e^{-L^{9/10}}\rfloor,\qquad
 \delta_*=1/10,\qquad\varepsilon_*=1/100.
```

Eventually $\eta\ge L^{-1}$, $N^{0.99}\le S\le K_*\le M_*\le N/10^4$. For any fixed absolute constant $C$ from the proposition,

```math
S\le \min\{M_*^2/(CN),\eta M_* K_*^2/(N^2 L^3)\},
```

since the latter two terms have respectively zero and two exponential losses against three for $S$. Their parameter is

```math
\Gamma=\max\left\{\frac{\eta}{L^{\delta_*}(\log L)^3},
 \frac{\eta^2 L^{1-2\delta_*}}{(\log(N/M_*))^2(\log L)^5}\right\}.
```

The second term alone is $\gg_a L^{11/20}/(\log L)^5$, so
$\Gamma^2/[L^{2\varepsilon_*}(\log(N/M_*)+L^{1-\delta_*})]\gg_a L^{9/50}/(\log L)^{10}\to\infty$, as required.

The [Erdős Problems reading notes on Proposition 5.2](https://erdosproblems.ai/wiki/library/unit_fractions/liu_2024_further_questions_regarding_unit_fractions/proposition_5_2) explain corrections to the v1 proof, including centered residues in absolute value, the Fourier threshold with $\tau(1-\tau)$, dyadic endpoints, and the restricted application of Lemma 5.1. Here $\delta_*<1/2$, and the corrected divisor scale satisfies

```math
\log H_*=\frac{\eta L^{1-\delta_*}}{2(\log L)^3\log(N/M_*)}
 \asymp_a \frac{L^{31/40}}{(\log L)^3}\to\infty.
```

The prime-factor bound is inherited by subsets. The cardinality needed in the major-arc argument holds directly in both applications, and our targets have $1/3\le\tau\le2/3$. This note uses the proposition as an external mathematical input with those proof corrections in view. I have not checked the journal version for corresponding revisions or reproduced a formal proof.

### Proof of the robust claim

Set $N=K$, $\beta=(1+\delta/2)/(1+\delta)$, $\gamma=(1+\beta)/2$. Thus $1/2<\beta<\gamma<1$. Use only numbers $n=rj\in[aN,bN]$ with prime $N^\beta<r\le N^\gamma,\ r\ne p$, and $j$ a $p$-unit of the prescribed parity. These numbers have unique such $r$. For each $r$, there are at least $(b-a)N/(3r)-O(1)$ available $j$, by counting the parity class and removing multiples of $p$. This also holds for $p=2$ and odd $j$. Mertens' estimate for the sum of prime reciprocals gives at least

```math
\bigl((b-a)\log(\gamma/\beta)/3-o(1)\bigr)N
```

available numbers. For example take $\kappa=(b-a)\log(\gamma/\beta)/12$.

After the prescribed deletions we can also discard $o(N)$ exceptional numbers before choosing a smaller pool. Those exceptions are as follows.

* A prime power above $S$ divides the number. The fraction of such integers is at most $\sum_{S<r\le N,\ r\ {\rm prime}}1/r+O(S^{-1/2})=o(1)$. For powers with exponent at least two, sum the geometric tails separately over bases below and above $\sqrt S$.
* The number has $\Omega(n)>5\log L$. For $2\le Y\le N$, $z=3/2$, the divisor expansion of $z^{\Omega(n)}$ has nonnegative coefficients and gives

```math
\sum_{n\le Y} z^{\Omega(n)}
 \le Y\prod_{r\le Y,\ r\ {\rm prime}}\frac{1-1/r}{1-z/r}
 \ll Y L^{1/2}.
```

The coefficients at $r^j$ for $j\ge1$ are $z^j-z^{j-1}$. Even the weaker cutoff $2\log L$ excludes only $O(Y L^{1/2-2\log(3/2)})=o(Y)$, uniformly for $2\le Y\le N$.

Choose $\lfloor N/L^{1/20}\rfloor$ survivors. While any appearing prime power $d$ violates $dR(A_d)\ge\eta$, delete its entire remaining fiber. Each $d$ can be charged once, so the total reciprocal mass lost is at most
$\eta\sum_{d\le N,\ d\ \text{prime power}}1/d=O(L^{-1/8}\log L)=o(L^{-1/20})$.
This leaves a set $A$ of size $\asymp_{a,b} N/L^{1/20}$ and mass $\asymp_{a,b}L^{-1/20}$.

Every remaining number still has the chosen large prime divisor, and each such prime divides at most $N^{1-\beta}$ of them. Therefore

```math
\log Q\gg_{a,b,\delta}N^\beta L^{19/20},\qquad
 \log p\le N^{1/(1+\delta)}.
```

Since $\beta>1/(1+\delta)$, the interval $[Q R(A)/3,2Q R(A)/3]$ eventually contains more than $p$ consecutive integers. The grid input realizes all those numerators. Since $p\nmid Q$, reduction modulo $p$ gives all residues, with strictly positive mass even for zero. This proves the claim.

## Sharper coverage with fewer deletions

We can get close to the scale of the information bound by performing the modular correction twice. The construction uses the same idea as the grid projection and modular repair arguments in the literature cited below. It allows both a proportional interval and prescribed parity.

**Claim.** Fix $0<a<b\le1$, $0<\epsilon<1$. There exists $d_*>0$, depending only on $a,b,\epsilon$, such that for $N$ sufficiently large and $p$ any prime satisfying

```math
\log p\le N/(\log N)^{1+\epsilon},
```

one may remove at most $d_*N\log\log N/\log N$ integers from the $p$-units of either prescribed parity in $[aN,bN]$, again using odd parity when $p=2$. The remaining set contains a pool of $O_{a,b,\epsilon}(N/(\log N)^{1/20})$ cofactors whose reciprocal subset sums cover every residue modulo $p$, including a nonempty sum for zero. The deletion allowance is smaller than in the robust claim. It is useful to keep the two versions separate.

**Proof.** Let $L=\log N$. We first choose a set $A$ in the required interval of the required parity, avoiding the prescribed deletions and multiples of $p$, with the following properties.

1. The grid input above applies, $R(A)\asymp L^{-1/20}$, and $Q_0=\operatorname{lcm}(A)$ has no prime divisor greater than $S$.
2. Except for a collection of prime powers $d$ with $\sum_d1/d=o(1)$, every prime power up to $T=L^{1+\epsilon/2}$ that is coprime to $p$ and compatible with the parity divides $Q_0$. Compatibility here excludes powers of two if all candidates are odd.

To prove this, start before deletions, requiring the smoothness and $\Omega$ restrictions of the input. For each compatible prime power $d=r^j\le T$ coprime to $p$, at least $c_0 N/d$ elements are multiples of $d$, for some $c_0=c_0(a,b)>0$. Indeed, put $n=dm$, require $m$ coprime to $pr$, and choose its parity to put $n$ in the required class. For $d$ even take $m$ odd. These conditions retain at least a quarter of the cofactor interval up to $O(1)$ by inclusion–exclusion. Discard $m$ with a prime power above $S$ or $\Omega(m)>2\log L$, costing $o(N/d)$ uniformly by the estimates above. The product still has $\Omega(n)\le5\log L$, because $\Omega(d)\le (1+\epsilon/2)\log L/\log 2$, and is still $S$-smooth. The same lower count holds for $d=1$.

Now implement the prescribed deletions. The sum of $1/d$ over those prime powers losing at least $c_0 N/(2d)$ elements is $O((\log L)^2/L)=o(1)$ because each deleted eligible element was incident with at most $5\log L$ prime powers. Thin the remaining set by retaining each element independently with probability $L^{-1/20}$. There exists a choice of size $\asymp N/L^{1/20}$ with at least $c_0 N/(4dL^{1/20})$ elements in every surviving class of multiples. Indeed the binomial variance bound and a union bound give an error probability $O(T^2 L^{1/20}/N)=o(1)$, including the size condition. Finally, prune low-mass fibers as before. At most $O(N L^{-1/8}\log L)$ further integers are removed. Counting lost incidences once more, the sum of $1/d$ over additional classes lost entirely is $O(L^{1/20-1/8}(\log L)^2)=o(1)$. This gives both properties.

Next take primes

```math
r\in\left(\frac{N}{L^{1+\epsilon/2}},
             \frac{N}{L^{1+\epsilon/4}}\right],\qquad r\ne p,
 \qquad T_r=\lfloor N/r\rfloor.
```

They exceed $\max(S,\sqrt N,T)$ eventually. Thus no integer $\le N$ carries two of these primes, and their multiples are disjoint from $A$. Their reciprocal sum is

```math
\sum_r 1/r=(\epsilon/4+o(1))\,\log L/L
```

by Mertens' estimate with error $O(1/\log x)$. Removing the possible single prime $p$ is negligible.

Fix $a<a'<b'<b$. With each $r$ use numbers $rt$ with $t\in[a'T_r,b'T_r]$ a $p$-unit of the prescribed parity. These are in the desired interval eventually since $T_r\to\infty$ uniformly, and $r$ is odd. Exclude $t$ that do not divide $Q_0$. They number $o(T_r)$ uniformly among the eligible $t$, by the second property and $T_r\le T$. If $p$ is odd and its multiples in the cofactor interval have positive density, we must also account for them before applying the robust claim with modulus $r$. The robust proof allows a second distinct prime by omitting that prime in the large-divisor count and excluding its multiples in the small-cofactor count. The factor $1/3$ there can be replaced by $1/4$, and the sieve and pruning bounds are unchanged. When $p=2$ the parity already enforces the restriction.

Use this two-prime version with modulus $r$, parameter $\delta=\epsilon/8$ and deletion allowance $\kappa' T_r$, where $\kappa'>0$ depends only on $a',b',\epsilon$. Indeed $T_r\ge(\log r)^{1+\epsilon/8}$ for large $N$. Drop any prime $r$ for which the original prescribed deletions eliminated at least $\kappa'T_r/2$ members of its interval. Since the intervals of multiples are disjoint and
$\sum_r T_r=(\epsilon/4+o(1))N\log L/L$, taking $d_*<\kappa'\epsilon/32$ leaves a set $\mathcal R$ with

```math
\sum_{r\in\mathcal R} T_r\gg_\epsilon N\log L/L.
```

For each retained prime we can thus realize any desired residue modulo $r$ by reciprocals of distinct $t\mid Q_0$ from that cofactor interval.

Let $P=\prod_{r\in\mathcal R}r$. Since $\log r\sim L$ and $T_r\le L^{1+\epsilon/2}$,

```math
\log P\gg_\epsilon N\log L/L^{1+\epsilon/2}\gg\log p,
 \qquad \log P/\log p\to\infty.
```

Fix $w=h/(P Q_0)\in[R(A)/2,3R(A)/5]$ for an integer $h$. For each $r\in\mathcal R$, choose a subset $B_r$ of the eligible $t\mid Q_0$ with

```math
R(B_r)\equiv h\left((P/r)Q_0\right)^{-1}\pmod r.
```

The denominator of

```math
w'=w-\sum_{r\in\mathcal R} R(B_r)/r
```

divides $Q_0$. Indeed, after multiplication by $P Q_0$, the numerator is zero modulo each $r\mid P$ by the chosen congruence, as $r\nmid Q_0$. The amount subtracted is $O_{a',b'}(\log L/L)=o(R(A))$, so $w'$ lies in the range of the grid input for $A$. This realizes $w$ exactly by a subset of $A$ together with the distinct multiples $rt$. The whole available pool, even counting all eligible multiples, has the claimed size. Finally, the specified interval for $w$ allows more than $p$ consecutive numerators $h$, and $p\nmid P Q_0$. Reducing modulo $p$ proves the claim.

### What is close to sharp

Write $F_N$ for the number of distinct rational reciprocal subset sums from $[1,N]$. Put $Y=N/(\log N)^2$. Terms carrying a prime power above $Y$ number $O(N\log\log N/\log N)$, by the same Mertens and higher-power estimates. The other terms have sums between $0$ and $1+\log N$ with denominator dividing $\operatorname{lcm}(1,\ldots,\lfloor Y\rfloor)$, whose logarithm is $O(Y)$ by Chebyshev's estimate. Counting these grid points and allowing arbitrary choices of the exceptional terms gives

```math
\log F_N\ll N\log\log N/\log N.
```

Consequently full coverage modulo $p$ needs $N\gg \log p\,\log\log p/\log\log\log p$, even with no interval or parity restrictions. For this deduction one may restrict to $N<(\log p)^2$, since larger $N$ already satisfy the lower bound. The upper result therefore places the full-coverage length in a fixed proportional interval with prescribed parity at $\log p\,(\log\log p)^{1+o(1)}$. This information bound is for *all* residues. A single nonempty zero sum could occur earlier.

The deletion scale near this threshold also has a simple obstruction. For fixed $u>1$ take $N=\lceil\log p\,(\log\log p)^u\rceil$ and remove all numbers carrying a prime power above $(\log p)/2$. This costs $O_u(N\log\log N/\log N)$ deletions and leaves a set whose positive reciprocal sums have cleared numerators below $p$, by the prime number theorem. Hence the order of the permissible deletion count at this scale is best possible up to constants, using the upper result with $0<\epsilon<\min(1,u-1)$.
