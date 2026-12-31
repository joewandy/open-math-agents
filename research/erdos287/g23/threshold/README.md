# Two independent choices can share a denominator pair

**G23 paper result for review.** At the logarithmic scale where almost all large primes first admit almost all residues, a factor of **1.96** in the height suffices for **every residue** at almost every prime, even after adversarial deletions. This holds for any proportional window with lower endpoint at most $.37$ of its upper endpoint. This includes the relevant ratios from the gap problem. The cutoff follows the number of distinct rational sums on that very window.

The main gain comes from sharing the two terms $1/j,1/(2j)$ between the two independent choices, then decoding back to a legal subset. One choice has two values, the other has three. The overlap does not require any disjointness of the rational sums of the paired and remaining sites. The resulting law gives unequal weights to distinct rational sums. This distinction matters when comparing with the uniform law.

## Statement

Fix $C>1,\ 0<\epsilon<1$. Put $L=\log N,\ \ell=\log L$ and take $0\le\alpha\le.37$. Set

```math
W(x)=(\alpha x,x]\cap\mathbb N,\quad
 c(x)=\log\#\left\{\sum_{j\in E}1/j:E\subseteq W(x)\right\},\quad
 H(y)=\int_1^y c(t)\frac{dt}{t^2},\qquad T=\frac{L\ell}{H(\ell)} .
```

All estimates are for sufficiently large $N$, uniformly over the choice of $\alpha$. The same exceptional set can be taken for all such windows. Test the primes $N/L^C<p\le N$.

* For $0\le x\le (1-\epsilon)T$, no nonempty reciprocal subset sums to zero modulo $p$, apart from at most $N^{1-\epsilon+o(1)}$ primes.
* For $(1+\epsilon)T\le x\le L^C$, reciprocal sums give a proportion $1-o(1)$ of all residues.
* For $1.96T\le x\le L^C$, reciprocal sums give every residue **including zero by a nonempty subset**.

In the last two conclusions the number of exceptional primes is at most $N e^{-Z/5}$ for

```math
Z=\exp(.0001\ell/\log\ell).
```

Both conclusions hold **after any $\lfloor Z/100\rfloor$ deletions**, which may depend on the prime. In particular one may require an arbitrary pattern on that many specified sites, shifting the residue by the prescribed selections. The full-coverage part gives a law within $e^{-Z}/p$ of $1/p$ at every residue. The near-coverage part misses at most $p e^{-2Z}$ residues. The statements remain true if the lower endpoint is included instead, by adding or removing one term, with the spare margins below.

For an exact Egyptian sum supported in $(\alpha N,N]$, set $x=N/p$. Its selected multiples $pj$ must satisfy $\sum 1/j=0\bmod p$. Thus below the exclusion threshold all such multiples are forbidden simultaneously in every exact set for each good prime. Above the coverage threshold a small prescribed pattern on that prime always extends **on its own row**. This does not give an exact set with no two adjacent omissions. The exceptional primes, interactions among rows and the interval between the two cutoffs are still relevant.

## Origins and differences

The large-prime decomposition, generic coverage strategy and rational reconstruction follow [Chen, Sections 2–5](https://hexagonmath.org/pdf/2611.01291v1#page=5) and [Allen, Sections 3–4 and 6](https://hexagonmath.org/pdf/2612.02249v1#page=5). See also our previous comparison. Chen's factor $9200/4601$ in the initial segment includes mixing for the uniform distinct-value law. The factor here concerns ordinary coverage and a different law. The digit split can be used throughout a recursive tree, including where several small denominators are in the same component.

A separate 34-bit inequality improves the exponent $1/2$ for isolated bits without a digit pair, using doubled frequencies. It is independent of the proof of 1.96. We include the numerical search that suggested the weights $1,2,2,1$ for four values. In fact the absolute transform for those weights is

```math
\left|\cos(\theta/2)\,\frac{1+2\cos\theta}{3}\right|.
```

The arithmetic mean of the squares of the two factors has constant coefficient $5/12$. The independent digit construction uses the geometric mean, by balancing the two sides before applying Cauchy–Schwarz. No numerical search value is needed.

## Rational count and the lower cutoff

For $x$ large we have

```math
c(x)=\frac{x}{\log x}\big(H(\log x)+O(1)\big).               \tag{1}
```

Here is the moving-window argument. With $b=(\log x)/2$, separate rows $qW(x/q)$ over primes $x/b<q\le x$. They are disjoint. The other terms have common denominator of log size $O(x/\log x)$ by counting first powers and higher powers separately as in the pair proof. Their mass is at most $1+\log x$. On the rows the log counts add exactly. In a rational equality of two sums, clear by the product of the row primes times the common multiple through $b$ and reduce at each $q$. The absolute size of the cleared inner difference is at most $4^b(1+\log b)<q$, so it vanishes.

Consequently $c(x)=\sum_q c(x/q)+O(x/\log x)$. The function $c(t)$ on $[1,b]$ has size and total variation $O(b)$. Each entering or departing index changes the log count by at most $\log 2$. The prime number theorem with error $O(z/\log^2 z)$ against the logarithmic integral, also immediate for this purpose from the explicit prime estimates, allows replacement of the sum by the integral to within $O(x/\log x)$ by partial summation. Substitute $t=x/q$. Replacing $\log(x/t)$ in the denominator by $\log x$ costs $O((\log\log x)^2/\log x)$ inside the parentheses in (1), by $c(t)\le t\log2$. Extending the integral to $\log x$ costs at most $(\log2)^2$.

Primes in $(t/2,t]$ give distinct sums by clearing and reducing. Thus $H(\ell)\gg\log\log\ell$ eventually, while $H(\ell)\le(\log2)\log\ell$. At $x=\gamma T$ with $\gamma>0$ fixed, $\log x=\ell+O(\log\ell)$, giving $c(x)=(\gamma+o(1))L$. These estimates are uniform. Although $c(x)$ can fall, the main expression in (1) is increasing for $x>e$. Hence

```math
\sup_{x\le(1-\epsilon)T}c(x)\le(1-\epsilon+o(1))L,\qquad
 \inf_{\gamma T\le x\le L^C}c(x)\ge(\gamma-o(1))L .
```

For the upper estimate bound $x\le\sqrt L$ by the bit count. For the lower one take the uniform relative error in (1) over all $x\ge\gamma T$.

Each nonempty sum in the first range has a positive numerator after clearing by the common multiple through $x$. Its logarithm is $O(T)$, so $O(T/L)$ tested primes can divide it. For all windows, even for changing $\alpha$, there are only $O(L^{2C})$ different integer intervals. Summing proves the exclusion assertion. An extra endpoint costs at most a factor of two in the count.

## A reserve on all the larger windows

For $T\le x\le L^C$ put $d=\lfloor x/T\rfloor$. Reserve the terms $drs$ where the ranges are prime,

```math
20L<r\le23L,\qquad .038T/L<s\le .041T/L .
```

They are distinct, strictly above $.38x$ and below $.943x$. The prime estimates give $n_R=(3+o(1))L/\ell$ rows and column product $D$ with

```math
\log D=(.003+o(1))\ell/H(\ell)=o(\ell),\qquad
              \log D\ge .003\ell/\log\ell
```

eventually. All column primes are at most $\ell$.

For all but at most $N e^{-Z}$ tested primes, every nonzero frequency $h\bmod p$ has

```math
\sum_{r,s}\|h(rs)^{-1}/p\|^2>Z .                        \tag{2}
```

The norm is distance to an integer and the inverse is taken modulo $p$. Multiplication of the denominators by $d$ only permutes the nonzero frequencies.

To see (2), assume the opposite, with $0<h<p$. Take the first $m=\lceil2L/\ell\rceil$ rows of energy at most $8Z/n_R$, available by averaging. Write $u_{rs}$ for the centered integer representing $h/(rs)$ modulo $p$. Then $s u_{rs}$ is independent of $s$, since it has fixed residue and absolute value at most $p\ell\sqrt{8Z/n_R}<p/2$. Write $v_r$ for its value. We get

```math
D\mid v_r,\qquad k_r=(r v_r-h)/p\in\mathbb Z,\qquad
         |k_r|\le\sqrt{LZ}\,\ell^3 .
```

All $k_r$ have the same residue modulo $D$. Record that residue, the chosen rows and the $k_r$'s. If $(p',h')$ has the same record, every chosen row prime divides $hp'-h'p$. Their product exceeds $N^2$, so this determinant vanishes. As both fractions are reduced they agree exactly.

The log number of records is bounded by

```math
\log D+n_R\log2+m\log(1+2\sqrt{L Z}\,\ell^3/D)
        \le L-\Omega(L/\log\ell).
```

Indeed the positive part beyond $m\ell/2$ in the last term is at most $m(\frac12\log Z+O(\log\ell))$ before the subtraction $m\log D$. This proves (2). Even summing over all possible placements costs at most a polynomial in $L$, since the two integer endpoints of the column range determine it.

After deletions choose independent fair bits on the remaining reserve. By $|\cos(\pi t)|\le e^{-2\|t\|^2}$ the absolute nonzero Fourier coefficients are below $e^{-1.99Z}$. Each deletion costs at most $1/4$ in (2).

## The source of distinct rational sums

Use the rows from (1), omitting any containing a reserved term. Their total remaining log count is $(1-o(1))c(x)$. In fact a lost row prime divides $d$, belongs to the range for $r$, or is a column prime. Column primes are much smaller than $x/b$. Row primes dividing $d$ cost $O(\ell^2)$ by the bit count and $d\le L^C$. Primes in the range for $r$ together cost $O((L/\ell)x/L)=O(x/\ell)$, which is $o(c(x))$ by (1). We can also discard all rows with $x/q<10^6$, at cost $O(x/\log x)$. All estimates include the case $\alpha=0$.

For near coverage take the single source consisting of all remaining rows. It has at least $e^{(1+\epsilon/2)L}$ distinct rational values for $x\ge(1+\epsilon)T$.

For full coverage split every remaining row as in the pair lemma. Each side is itself a subset of the attainable rational values. The argument for (1) therefore gives exact multiplication across different rows on each side. Assign each row's larger side to the source with smaller log count so far. Each increment is $O(\log x)$, so the two final log counts differ by at most $O(\log x)$. Their sum is at least

```math
(1+.051\log(3/2))(1-o(1))c(x).
```

Since $1.96(1+.051\cdot.405)>2.0004$, each source has at least $e^{1.0001L}$ values for $x\ge1.96T$ eventually. Make a single deterministic assignment and fix one digit description per distinct rational value in each source before testing primes.

## Collisions, deletions and actual subsets

Use the uniform law on the distinct values in each source, independently. For a given source let $X,X'$ be independent samples and $\phi_p$ its characteristic function after reduction at $p$. Then

```math
C_p=\sum_{h\bmod p}|\phi_p(h)|^2=p\Pr(X=X'\bmod p).
```

If the source has $M$ values, summation over tested primes gives

```math
\sum_p C_p\le N^2/M+O(N x/L).
```

The rational diagonal costs the first term. A nonzero difference has log height $O(x)$ after clearing, so at most $O(x/L)$ tested primes divide it. Discard primes with $C_p>e^{Z/2}$ for any tested source. The number of sources to consider grows at most polynomially in $L$. The rounded window, row list and split use integer endpoints and the two cases for $\beta$. For each row the split at height $x/q$ can use a fixed choice of sufficiently many independent bases from the interval with endpoints $\beta x/q,x/(2q)$. Those floors are determined by the integer parts of $\beta x$ and $x$ respectively. The original row endpoints are similarly determined by the original window. The row cutoff $x/b$, the reserve ranges and $d$ also use only polynomially many choices. Markov's bound and (2) together cost at most $N e^{-Z/5}$ tested primes since $Z/\ell\to\infty$.

If one member of a shared pair is deleted, discard the entire pair. In each source independently condition on its most likely list of digits at every affected position, then subtract the corresponding fixed rational contribution. For any $s$ deletions the conditioning event in each source has probability at least $3^{-s}$. Every remaining outcome still decodes to a legal subset. The translations preserve modular collisions, and conditioning the two samples increases $C_p$ by a factor at most $3^{2s}$. This estimate holds without discarding any additional prime.

In the single-source case the sum of squares of nonconstant Fourier coefficients of the combined law with the reserve is at most $e^{-3.98Z}3^{2s}e^{Z/2}<e^{-2Z}$. Parseval bounds the fraction of missing residues by this quantity. In the two-source case Cauchy–Schwarz bounds the sum of absolute values at nonzero frequencies by $e^{-1.99Z}3^{2s}e^{Z/2}<e^{-Z}$. Fourier inversion gives the stated pointwise estimate. The empty outcome has probability at most $3^s e^{-1.0001L}$, using one source since its remaining rational value must be zero and its digits were fixed at the dropped sites. This is $o(1/p)$. This also leaves room to force a nonempty answer for every target. All estimates tolerate one extra deletion for large $N$.
