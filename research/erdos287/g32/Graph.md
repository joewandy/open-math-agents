# What would the graph prove?

Use the registered band and graph. Let $N=|V|$ and $P\subset V$ be the primes. Put $R=\lceil M^{.99}\rceil$. Throughout the band

```math
N<2.841X/L,\quad |P|>.999X/L,\quad R<.001X/L.
```

If an exact counterexample exists then

```math
\alpha(G)\ge |P|-R+1 > .351\,N.
```

In particular $\alpha(G)\le N/3$ would suffice. The graph inequality itself is an **unproved target**. The integer threshold for excluding a counterexample by this test is $\alpha(G)\le |P|-R$. There is no assumption that arbitrary large independent sets consist of primes.

## Counts on the actual band

Here $e^{300}\le\ell\le e^{301}$ and $L=e^\ell$. Use $K+1<L^2,\ X>\sqrt M,\ 2X<M,\ \log X>.99999L$. Since $\log(2000 L^3)<.01 L$, the rounding in $R$ is harmless. The [Rosser and Schoenfeld bounds (3.2) and (3.5)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6) at $X,2X$ give

```math
\pi(2X)-\pi(X)\ge \frac{2X}{L}-\frac X{\log X}\left(1+\frac{1.5}{\log X}\right)>.999X/L.
```

All these primes exceed $y$.

Apply [Fan, Corollary 1.2](https://arxiv.org/pdf/2306.03347v6#page=4) unconditionally at **both** endpoints with the same $y$. Write $w=\log y=L/5$. The main term of $\Phi(x,y)$ is
$\int_1^{(\log x)/w} y^t \omega(t)\,dt$.
The difference uses only $t>2$, where Buchstab's function is at most .568. Indeed on [2,3] use $1+\log(t-1)\le .568(t-1)-\log .568\le .568t$, since $.568e^{.568}>1$ by the fourth Taylor sum. Then integrate $(t\omega(t))'=\omega(t-1)$ one unit at a time. Hence the main difference is at most $.568 X/w$. The two errors together cost at most
$3\cdot4.435 Xw^{-3/4}e^{-\sqrt{w/6.315}}<.001X/L$.
For instance $67w^{1/4}e^{-\sqrt{w/6.315}}<.001$ already at $w=10^6$ and decreases thereafter. This proves the estimates. The margin uses $.998>.351\cdot2.841$.

## Why a row matters

Fix a single list with maximum $M$, minimum $A$, and reciprocal sum one. Suppose it has all gaps at most two. Summing over the full possible interval gives $1\le\log(M/(A-1))$, so $A\le M/e+1<.37M$. It must meet every adjacent pair in the graph window. For a prime $p>X$, every multiple $jp\le M$ has $j\le K<p$ and $p^2>M$. Clear the sum by the least common multiple through $M$ and reduce modulo $p$. The selected cofactors on the row have reciprocal sum zero modulo $p$. A nonempty row must pass this test even if we forget the order, endpoints and other rows.

The G22 collective estimate applies because $H(\ell)<350$ and $.985/(350+1.5)>1/357$. Here is a shorter independent check at this scale. Let $Q$ be the least common multiple through $K$ and set $b=K/\ell$. Then $b>\sqrt K,\ \log b>\ell-7$. Cofactors with all prime factors at most $b$ have a common denominator of log at most

```math
1.017 b+1.427\sqrt K
```

by G22 equation (2) using the cited bounds for $\vartheta,\psi$. Their subset sums are between zero and $1+\log K$. Every remaining cofactor is $rj$ with prime $r>b,\ j\le\ell$. There are at most

```math
\sum_{j\le\ell}\pi(K/j)
 \le (1+\log\ell)\frac K{\ell-7}\left(1+\frac{1.5}{\ell-7}\right)
```

of these. Allow two independent choices per such cofactor. The log number of distinct rational sums is therefore at most

```math
\log(2+\log K)+1.017b+1.427\sqrt K
 +.694(302)\frac{K}{\ell-7}\left(1+\frac{1.5}{\ell-7}\right)
 <.985L .
```

Indeed the first three terms cost less than $3K/\ell$, the last less than $211 K/\ell$, and $K/\ell\le L/357$.

Each nonzero sum multiplied by $Q$ gives a positive integer of log below $1.04K$, again by the cited bound on $\psi$. It has fewer than $1.1K/L$ prime divisors above $X$. Each such prime touches at most $2K$ adjacent starts. Thus the total number of distinct adjacent starts touching *any* potentially nonempty row is at most $2.2 K^2e^{.985L}/L<M^{.99}$, since $K<L^2$. This uniform estimate does not require that all rows be nonempty simultaneously.

## From a list to an independent set

Every edge between primes yields a pair with at least one selected member, so at least one of its rows is nonempty. Choose one witnessing adjacent start per unordered prime edge. Each integer through $M$ has at most one prime divisor above $X$. Thus different edges cannot choose the same start. There are fewer than $M^{.99}$ prime edges. Delete one endpoint of each, ignoring repeat deletions. The remaining primes form an independent set of size at least $|P|-R+1$. One can also delete the vertices with potentially nonempty rows directly, using the stronger row count before multiplying by $2K$.

For a symmetric matrix $W$ zero on the diagonal and off the edges, testing $tI+W-J\succeq0$ on the indicator of a nonempty independent set of size $s$ gives $ts-s^2\ge0$. Here $J$ is the all-ones matrix. This permits signed weights. A failed witness says nothing about other weights. Neither a graph independent set nor success on each row separately supplies a list.
