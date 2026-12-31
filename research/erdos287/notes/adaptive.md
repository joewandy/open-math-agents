# A shorter route to the reduction with one prime per site

This is a paper variant of [the averaged argument](averaged.md).
It keeps its directed counting and arithmetic and changes only the way
the starting denominator is obtained. It uses [the central reciprocal
grid](grid.md) and does not require a short-interval theorem for
multiplicative functions. There is still no effective numerical onset.

**Result.** Both exponents .58 and .61 in [(1) of the averaged
argument](averaged.md#statement) work with the smaller margin

```math
\tau=(\log N)^{-1/20}.
```

In fact any fixed exponent strictly between 0 and $1/16$ works.
There is no requirement that the initial word already have mass one.
The resulting word of mass one need not preserve the input choices
at the large prime powers. This last point matters for the proof.

## Two sets to supply the final adjustment

Let $I=[m,b]$ be as in that statement with the revised margin,
and $S$ any word in $I$. Write $Z=I\setminus S$,
$L=\log N,\ \ell=\log L,\ \rho=L^{-1/16}$, and
$Y=\lfloor N\exp(-3L^{9/10})\rfloor$. Prune any set of interior
sites as follows.

* Remove each site having a prime power above $Y$, or more than
  $5\ell$ prime factors counted with multiplicity.
* While some prime power $q$ divides a positive number of the sites
  below $1024\rho N/q$, remove all of its multiples.

By the pruning calculation
the total loss is

```math
O(NL^{-1/10}+N\rho\ell)=o(\tau N).
```

Indeed the second step uses any fixed prime power at most once, and
their reciprocal sum is $O(\ell)$.

First prune $Z$, calling the survivors $E_0$ and the lost sites
$F_0=Z\setminus E_0$. Next take $J=[\lceil N/2\rceil,\lfloor.9N\rfloor]$,
discard sites within distance one of $F_0$, and prune the result to get
$E_1$. Thus $E_1$ contains all but $o(\tau N)$ of $J$.
Set $E=E_0\cup E_1$, $Q=\operatorname{lcm} E$.
Both sets are at distance at least two from $F_0$, using the
isolation of the original holes for $E_0$. Every prime power in
$Q$ has at least $1024\rho N/q$ multiples in $E$ since it
occurs in one of the two pruned sets. All original holes not dividing
$Q$ belong to $F_0$. This last fact is why we prune the holes
first, even when most of the final reserve will lie in $J$.

The sum of reciprocals of **all** powers $q\le N$ that do not divide
$Q$ is $o(1)$. For example, take just the smallest missing power
of each prime up to $Y$. If $s$ is their reciprocal sum and $X(n)$
counts how many divide $n$, then

```math
\sum_{n\in J}X(n)\ge .3Ns,\qquad
   \sum_{n\in J}X(n)^2\le 2N(s+s^2).
```

The first uses $Y=o(N)$, the second pairwise coprimality. Their
support misses $E_1$, so Cauchy implies $s=o(1)$.
Larger powers of each prime at most double its contribution. For
powers above $Y$ use the initial $O(L^{-1/10})$ tail bound.

## Reserve two separated families at once

Use $Q$ as the initial denominator for [the directed
steps](directed.md#choosing-the-corrections). All required families of
centers and original hole sets are fixed before sampling. At each
site in $I$ choose independently a label for the central reserve with
probability $\rho$, a label for the directed steps with probability
$1/4$, or no label otherwise. Retain a labeled site only when it is
interior and its neighbors have no label.

Let $B$ be the retained central sites in $E$ and let $V$ be
the retained sites for directed steps. The union is nonconsecutive.
In the notation of the directed argument use $V$ in the role of
its sampled set, there called $P$. Every required family for the
directed argument has the same positive-proportion sampling guarantee
as before, with an inessential change of constants. For the central
reserve we can also ensure

```math
|B|\asymp\rho N,\qquad
   \#\{n\in B:q\mid n\}\ge L^{-1/8}N/q
              \quad(q\mid Q,\ q\text{ a prime power}).             \tag{1}
```

For any test set use one class modulo three containing at least a
third of it. The events are independent there. Each central site has
retention probability at least $\rho/4$ for large $N$ and the
corresponding lower bound for directed sites is $1/16$. Half the
expected count in the chosen class suffices, using $1024\rho^2/24 \ge L^{-1/8}$. The smallest central expectation is
$\gg L^{-1/8} N/Y$, exceeding every fixed power of $L$.
The directed test sets have size at least a fixed positive power of
$N$ whenever the lower bound is needed. The usual exponential lower
tail for independent indicators and a union bound over $O(N)$
tests give the simultaneous choice. The total number of central
labels is $O(\rho N)$ with probability tending to one.

Now $B\subseteq[N/10,N]$ since $m>.99Ne^{-2}>N/10$.
Its lcm is $Q$ by (1). All the [central grid hypotheses](grid.md#statement)
hold since all prime powers are at most $Y$, the full factor counts
are bounded, $|B|>N^{.95}$ and $qR(B_q)\ge L^{-1/8}$. Hence the
middle third of the grid is covered. In particular $R(B)\asymp\rho$.

## No initial power cutoff is needed

Run the resolution procedure on $S$, using $\delta=.008$
and the schedules in [the averaged argument](averaged.md). A missing
power can now be small. The first-generation argument in
[(4) of the directed proof](directed.md#every-long-row-needs-many-obstructing-holes)
only needs the missing reciprocal sum $o(1)$, the sampling
guarantees and $K=N/d\ge N^\delta$ for the least unresolved $d$.
In particular at its centers the loss to **any** other unresolved
power is bounded by $K\sum_{q\nmid Q}1/q=o(K)$, with the sum
restricted to prime powers up to $N$. This union bound works for
arbitrarily many other prime factors. The small blocking powers
$r\le K$ cost at most $4K\sum_{r\nmid Q}1/r=o(K)$ by the same
argument for the two neighboring progressions. Each larger power can
block at most two centers, and has $K_r\ge K^{.4999}$.
Thus $M(K^{.4999})\gg K^{1.4999}$ as there.

If $d\le N^{.32}$, then
$K^{1.4999}\ge N^{.68\cdot1.4999}>N^{1.019}$, impossible since
$M(1)=o(N)$. Therefore $d>N^{.32}$ if any power remains unresolved.
This suffices for the rest of the transfer, which only requires
$d>N^x$ for $x\le .22$. The double-hole bound counts ordered pairs
of distinct unresolved exact powers, and remains valid if a hole has
more than two such powers. Consequently the final $D$ is a multiple
of $\operatorname{lcm}(1,\ldots,\lfloor N^{.61}\rfloor)$, or of
the corresponding lcm with exponent .58 using only the simpler
inverse-sum proof. The finite schedules can also be used separately.

## Restoring the exact target

Start with $P R(S)$ integral for the indicated lcm $P$.
Then $D(R(S)-1)$ is integral. Run the reverse steps down to $Q$
to obtain a word $S'$ with $Q(R(S')-1)$ integral. New holes were
created only at sites of $V$. Each hole in
$F=\{n\in I\setminus S': n\nmid Q\}$ is either an old hole of
$F_0$ or such a new hole. Thus $B$ stays at distance at least two
from $F$. No such condition is needed for the holes that divide $Q$.

Fill every hole dividing $Q$. The resulting word $I\setminus F$
has excess $e$ with $Qe$ integral and

```math
e=\log(b/m)-1+o(\tau).
```

Indeed original holes in $F$ cost $o(\tau N)$ sites and all
recorded sites in the reverse procedure are nondivisors of $Q$.
There are $o(\tau N)$ such sites in $I$. To see the rate, repeat
the preceding Cauchy estimate with $|J\setminus E_1|=o(\tau N)$,
giving $s=o(\tau)$, and use $L^{-1/10}=o(\tau)$ for the tail.

Delete even interior sites at distance at least two from $B\cup F$.
Their total mass is at least $\tfrac12\log(b/m)-o(\tau)>e$, but
at this point only sites **dividing $Q$** are allowed in this
coarse adjustment. Discarding all other sites still gives the same
bound by the preceding count. Also $e>R(B)$. Stop at the first
step when the excess is at most $R(B)/2$. Each step costs at most
$10/N$, so the residual is on the grid and in the middle third
of $R(B)$. Delete that mass from $B$ using (1) and the grid theorem.
All holes remain isolated, the endpoints remain present and the mass
equals one, proving the claim.

Unlike a uniform criterion with fixed prescribed choices, this route
uses the input word twice, first for the initial holes and then to
change selected sites while correcting the large residues. The
argument does not remove the large residual constraints or justify
the margin near either extreme. At the current endpoint even
$Y=0$ and the displayed margin is larger than $1/2$.
