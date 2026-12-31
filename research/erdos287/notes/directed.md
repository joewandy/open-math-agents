# Descent using the original choices at neighboring sites

This is a paper argument. It uses the common denominator with
the additional small prime powers. It has no numerical
onset or Lean verification.

Fix $\varepsilon>0$ and put $L=\log N,\ \tau=L^{-1/2000}$.
For sufficiently large $N$ let $A$ be a set of distinct integers
greater than one with reciprocal mass one, gaps at most two, minimum
$m$ and maximum $N$, where

```math
1+2\tau\le \log(N/m)\le 2-\tau.                \tag{1}
```

Let $Q$ be the denominator $Q_+$ in the common denominator result
at $T=N$, or any of its extensions satisfying that same lifting
criterion. If every prime power $d=p^e\parallel N$ satisfies

```math
d\mid Q \quad\text{or}\quad
                         d\le N^{3/7-\varepsilon},                   \tag{2}
```

there is another such unit sum with gaps at most two, the same minimum
and maximum the penultimate term $b$ of $A$. In particular $b=N-1$
or $N-2$. Only the old list needs to satisfy (1) and (2).

The point is to use the actual pattern of holes. A hole can always be
filled without spoiling the gap condition. A selected site can be
deleted if we can fill any holes next to it. Consequently a row of
multiples that resists changing must have few holes of its own and
must lie next to many holes in other rows. This asymmetry forces
growth in the number of sites involved. The original list determines
the rows used here. No uniform lifting criterion for all prescribed
patterns at the new cutoff is asserted.

## Inverse sums with arbitrary signs and arbitrary positions

We need a lemma for polynomially long rows. Fix $0<\delta<1$ and
$1/2<\alpha<1$. Let $N^\delta\le K\le N$, and $2\le s\le N$
be an integer. If $J\subseteq[1,K]$ consists of units modulo $s$
and $|J|\ge K^\alpha$, then for any signs $\epsilon_j=\pm1$
the subset sums of $\epsilon_j j^{-1}$ cover the residues modulo
$s$, provided $N$ is large in terms of $\delta,\alpha$.

With independent fair choices this is easy for $\alpha>2/3$.
To reach $1/2$ with any fixed positive margin, we use a correlated
choice in each of $O(\log N)$ disjoint batches. A bounded number of
directions of bias per batch suffice. The key observation is that a
matrix of small centered residues has low rank once the few columns
with large entries are discarded.

### Mass of each frequency vector

Fix $1/2<\alpha'<\alpha$ and write $\eta=\alpha'-1/2$.
Work in any batch of at least $K^{\alpha'}$ terms, using indices
$j$ in this batch. Represent $a_j=\epsilon_j j^{-1}\bmod s$
by integers. For $0<h<s$ take the vector
$\theta_h=(\theta_{hj})_j$ of centered representatives in
$[-1/2,1/2)$ of $ha_j/s\bmod 1$. Then uniformly

```math
\|\theta_h\|_1\ge K^\eta/2.
```

Indeed if $|\theta_{hj}|\le1/\sqrt K$, we have $jz=h+as$
for some integer $|z|\le s/\sqrt K$ and $|a|\le\sqrt K+1$,
by taking $z=\epsilon_j s\theta_{hj}$. For each $a$ the right
side is nonzero, of size at most $3N^2$. It has
$N^{o(1)}=K^{o(1)}$ divisors uniformly. For any fixed
$\gamma>0$ and primes $r\ge2^{1/\gamma}$,
$v+1\le 2^v\le r^{\gamma v}$. The product over smaller primes is
bounded by a constant times the corresponding $\gamma$-power,
since each $\sup_{v\ge0}(v+1)/r^{\gamma v}$ is finite.
Thus at most $K^{1/2+o(1)}$ terms meet the test, proving the bound.

### Simpler proof with $2/3<\alpha<1$

This version uses only independent fair choices of the summands.
Work on all of $J$ at once. Choose
$1-\alpha<\mu<\alpha/2$. Replacing $\sqrt K$ by $K^\mu$
in the test on $|\theta_{hj}|$ gives $|a|\le K^{1-\mu}+1$
in the same divisor argument. Thus at most $K^{1-\mu+o(1)}=o(|J|)$
coordinates have size at most $K^{-\mu}$, and
$\|\theta_h\|_2^2\gg K^{\alpha-2\mu}$. The product of the absolute
cosines $\prod_j|\cos(\pi\theta_{hj})|$ is at most
$\exp(-cK^{\alpha-2\mu})$ by
[(5) in the grid proof](grid.md#detecting-the-target-modulo-one).
The sum over $s-1$ nonconstant Fourier magnitudes is below one.
Orthogonality proves the lemma for $\alpha>2/3$, independently of
the next two subsections.

### Boundedly many directions of bias

Let $T=1/(100\pi^2)$, $\lambda=\eta/2$, and choose a fixed integer
$r>1/(\lambda\delta)$. Write $\kappa=1/(4r!)$. We claim there
is a nonempty collection of at most $r$ vectors $\sigma$ of
signs such that every frequency with $\|\theta_h\|_2^2\le T$ has

```math
|\theta_h\cdot\sigma|\ge\kappa\|\theta_h\|_1
```

for at least one such vector. If there are no such frequencies use
one arbitrary vector.

Otherwise pick an uncovered frequency $h_i$ at each step and take
$\sigma_i$ to be its coordinatewise sign vector, assigning sign
one at zero. Suppose we reach $r$ steps. The matrix

```math
C_{ij}=\frac{\theta_{h_i}\cdot\sigma_j}{\|\theta_{h_i}\|_1}
            \quad(1\le i,j\le r)
```

has diagonal one, absolute entries at most one and entries below the
diagonal of absolute value at most $\kappa$. Every nonidentity
permutation uses a below-diagonal entry, so $\det C\ge3/4$.

From all these dot products omit the coordinates where at least one
$|\theta_{h_i j}|>K^{-\lambda}$, keeping the original normalizers.
There are at most $rTK^{2\lambda}$ omitted coordinates. By Cauchy,
each discarded row mass is at most $\sqrt r T K^\lambda=o(K^\eta)$.
The modified matrix still has nonzero determinant for large $N$.
Consequently the $r$ frequency rows on the remaining coordinates
have rank $r$ and some nonzero $r$-column minor.

Every such minor is an integer multiple of $1/s$. Indeed after
multiplying each row by $s$ it is a row of the form
$h_i(a_j)_j+s v_i$ with $v_i$ integral. In the determinant
expansion by multilinearity, any term choosing the common vector
twice vanishes, so $s^{r-1}$ divides the integer determinant.
Yet the absolute minor of the original remaining rows is bounded by
$r!K^{-\lambda r}<1/s$, a contradiction. This proves the claim.

### A choice giving all residues

Choose a vector $\sigma$ uniformly from the collection and a number
$t$ uniformly from $[-1/4,1/4]$, independently. Conditional on both,
choose the terms independently with probabilities
$p_j=1/2+t\sigma_j$. For inclusion indicators $\xi_j$ write
$X_h=\sum_j\theta_{hj}\xi_j,\ e(u)=\exp(2\pi i u)$.
If $\|\theta_h\|_2^2>T$, the conditional Fourier magnitude
$|\mathbb E e(X_h)|$ is at most $\exp(-c T)<1$ by
[(5) in the grid proof](grid.md#detecting-the-target-modulo-one),
using $1/4\le p_j\le3/4$.

Otherwise the conditional variance is at most $T/4$, so the conditional
expectation of $e(X_h)$ differs from $e(\sum_j\theta_{hj}p_j)$
by at most $\pi\sqrt T=1/10$ using the Lipschitz bound and Cauchy.
For a vector covering this frequency, averaging the latter exponential
over $t$ gives magnitude at most
$2/(\pi|\theta_h\cdot\sigma|)=o(1)$. Such a vector has probability
at least $1/r$. Thus every nonconstant coefficient, after averaging,
has magnitude bounded by one fixed constant smaller than one.

Partition $J$ into $\lceil C_1\log N\rceil$ batches differing in
size by at most one. Each has size at least $K^{\alpha'}$ for large
$N$. Make these choices independently across batches. For fixed
$C_1$ sufficiently large, the product of the Fourier magnitudes is
below $N^{-2}$ at every nonzero frequency. The sum of their magnitudes
is below one. Orthogonality proves the lemma, including composite $s$.

## A supply of centers for any fixed row

Fix $0<\beta<1/2$. For $q=p^a$ a prime power let $K_q=N/q$.
Uniformly whenever $K=K_q\ge N^\delta$, there are $\gg K$
distinct sites

```math
n=qj,\qquad K/2<j\le3K/4,\quad p\nmid j,
 \qquad
 \text{every prime power in } n-1,n+1\text{ is at most } N/K^\beta.   \tag{3}
```

The constants here and below may depend on the fixed parameters.

Use the marking argument from
the completion note
on just the two neighbors. Choose $\beta<\beta'<\gamma<1/2$
and a fixed integer $u$ large enough that
$\beta'(1-1/u)>\beta,\ (2+1/u)\gamma<1$.
Mark $u$ ordered distinct primes of
$(K^{\beta'/u},K^{\gamma/u}]$ on each neighbor, all primes distinct,
odd and different from $p$. For a tuple of product $D$, the number
of $j$'s with the required divisibilities and $p\nmid j$ is
$(1-1/p)K/(4D)+O(1)$ by CRT. The sum of $1/D$ tends to a
positive constant by the prime reciprocal estimate, since repetitions
cost $o(1)$. There are $O(K^{2\gamma})$ tuples, so
$\gg K$ markings.

If $m_\pm(j)$ count the eligible prime divisors of each neighbor,
the sum of $m_+(j)+m_-(j)$ over all markings, with multiplicity,
is $O(K)$. Indeed an extra prime either repeats a mark or gives
one more distinct prime. The second count has rounding error
$O(K^{(2+1/u)\gamma})=o(K)$ and main term $O(K)$.
Discarding sites with this sum of counts too large therefore leaves
$\gg K$ markings at bounded multiplicity. Any prime power in a
neighbor leaves at least $u-1$ marks in its complementary factor,
of product $>K^\beta$, proving (3).

## Choosing the corrections

Write $R(S)=\sum_{n\in S}1/n$ and $I=[m,b]$ with $b$ the
penultimate term as above. Then

```math
.99N\le b\le N,\qquad 1+\tau\le\log(b/m)\le2-\tau
```

for large $N$. We use the following three facts about $Q$.

* Every prime power up to $N^{.347}$ divides $Q$.
* The prime powers $q\le N$ missing from $Q$ have
  $\sum 1/q=o(1)$. For the first missing powers this is proved in
  the common denominator argument.
  For the rest use a geometric series at each prime.
* If $S\subseteq I$ contains both endpoints, has no two consecutive
  holes in $I$, and $Q(R(S)-1)$ is integral, then there is such a
  set of mass one in $I$. Indeed prescribe the original choices of
  $S$ on the nondivisors of $Q$ and apply the lifting criterion.

We first reserve one set $P$ of mutually nonconsecutive sites in
$(m,b)$. For every initially missing $q=p^a\le N$ with
$K_q\ge N^\delta$ we require both of the following properties.

1. $P$ contains $\gg K_q$ of the centers (3).
2. Let $H_q=\{n\in(m,b)\setminus A:p^a\parallel n\}$, of size
   $h_q$. If $h_q\ge K_q^\alpha$, then
   $|H_q\cap P|\ge h_q/48$.

These conditions refer only to the fixed original list. Mark each site
of $I$ independently with probability $1/2$ and retain an interior
site if marked and neither neighbor is marked. Each retention probability
is $1/8$ and within one residue class modulo three the decisions are
independent. For each required set take a class containing at least a
third of it. The probability of retaining fewer than one forty-eighth of
the entire set is exponentially small in its size by the bounded variable
estimate in [the grid proof](grid.md#exact-equality). Summing over at
most $2N$ sets suffices. The centers are interior by (1).

Start with $D=Q$. Call a prime power up to $N$ unresolved if it
does not divide $D$. In particular the unresolved powers of any one
prime form a terminal segment. At a site $n$, count only the
unresolved powers **exactly dividing** $n$, one per prime.

For an unresolved $q=p^a$ with $K_q\ge N^\delta$, a site
$n=qj\in P$ is available for that row if

* $p\nmid j$ and $j\mid D$, so $q$ is its only unresolved exact
  power, and
* either $n\notin A$, or every neighbor of $n$ missing from $A$
  divides $D$.

Whenever a row has at least $K_q^\alpha$ available sites, record those
sites and replace $D$ by $\operatorname{lcm}(D,q)$, resolving
**all** powers of $p$ up to $q$. Continue in any order until no
such step remains. This terminates after at most $N$ steps.
The recorded sets are disjoint, since their members divide $D$ after
the corresponding step.

### Why the reverse steps preserve the gaps

If $N$ divides the final $D$, start with $S=A\setminus\{N\}$.
Then $D(R(S)-1)=-D/N$ is integral. Undo the steps in reverse order.
Suppose the current step enlarged $D_0$ to $D_1=\operatorname{lcm}(D_0,q)$
with $q=p^a$, and we have $D_1(R(S)-1)$ integral.
Put $s=p^{a-v_p(D_0)}=D_1/D_0$. At a recorded $n=qj$
we may toggle the original bit, adding $1/n$ for a hole or subtracting
$1/n$ for a selected site. For every new omission also fill any missing
neighbors.

This is well-defined at every stage. A recorded site has not been
toggled previously, and cannot be a neighbor filled by an earlier
toggle, since all recorded sites are in $P$. A neighbor originally
selected remains selected. Each neighbor that needs filling divided
$D_0$ at the recording step, so its contribution after multiplication
by $D_1$ vanishes modulo $s$. Fill each such site only once.
No new omission can be adjacent to an older one or to another new one.
The endpoints remain selected.

After multiplication by $D_1$, the optional changes at the recorded
sites are the signed inverses of $j\bmod s$ times the common unit
$D_1/q$. The inverse-sum lemma makes the new integer
$D_1(R(S)-1)$ vanish modulo $s$. This gives the invariant for
$D_0$. At the end use the lifting criterion with $Q$. This proves
descent whenever $N$ divides the final $D$.

## Counting rows that remain unresolved

Let $\mathcal L$ be the final unresolved prime powers, and put

```math
M(B)=\sum_{\substack{q\in\mathcal L\\K_q\ge B}}K_q .
```

We have $M(1)=o(N)$ by the reciprocal sum bound above. Assume for
contradiction that the least $d\in\mathcal L$ satisfies
$d\le N^{3/7-\varepsilon}$. Write $K=N/d$, so

```math
N^{4/7+\varepsilon}\le K<N^{.653},\qquad K^\beta<d.
```

The parameters at the end of the argument ensure $K\ge N^\delta$.

### Every long row needs many obstructing holes

For each $q=p^a\in\mathcal L$ with $K_q\ge N^\delta$, start
with the $\gg K_q$ sampled centers (3). Discard those with another
unresolved exact power. This loses at most
$K_q\sum_{r\in\mathcal L}1/r=o(K_q)$ since that other power divides
$j$. Fewer than $K_q^\alpha=o(K_q)$ sites are available by
termination. Thus there are $\gg K_q$ remaining centers that are
selected in $A$ and have an adjacent original hole $z$ with an
unresolved exact power $r$. Every such $r$ has
$K_r\ge K_q^\beta$ by (3).

First apply this to $q=d$. For $r\le K$, the condition
$r\mid dj\pm1$ costs at most $2(K/r+1)\le4K/r$ choices by CRT
or none if $r$ is not coprime to $d$. In total this costs
$o(K)$. For $r>K$, at most two centers are possible per $r$.
We obtain $\gg K$ **different** unresolved powers of length at
least $K^\beta$. Hence

```math
M(K^\beta)\gg K^{1+\beta}.                \tag{4}
```

### Propagation of the count

Now let $B\le d$, with $B^\beta\ge N^\delta$. Sum the necessary
obstructions over $q\in\mathcal L,\ K_q\ge B$. Each center used
has only one unresolved exact power, so the centers from different
rows are distinct. Each obstructing hole is next to at most two
centers. Therefore

```math
M(B)\ll \sum_{\substack{r\in\mathcal L\\
                                   K_r\ge B^\beta}}h_r.            \tag{5}
```

Let $t_r$ count the holes of $H_r$ with at least one more
unresolved exact power. A sampled hole in $H_r$ with no other
unresolved power was available at termination. Thus by the sampling
condition and termination, for every row in (5),

```math
h_r\le48(K_r^\alpha+t_r).
```

The total contribution of $t_r$ is negligible even if two powers
occur at a large fraction of the holes of one particular row.
For a hole with unresolved exact powers $r,r'$, their prime bases
are different and $rr'\le N$. Both powers are at least $d$,
so both lengths $K_r,K_{r'}$ are at least $d$. Counting ordered
pairs gives

```math
\sum_{r\in\mathcal L}t_r
           \le N\left(\sum_{\substack{r\in\mathcal L\\K_r\ge d}}
                        \frac1r\right)^2
           = M(d)^2/N=o(M(B)),
```

using $B\le d$ and $M(1)=o(N)$.
Substitution in (5) and absorption give

```math
M(B^\beta)\gg B^{\beta(1-\alpha)}M(B).       \tag{6}
```

### Exponents

Iterating (6) after (4), for fixed $u\ge1$ we have

```math
M(K^{\beta^{u+1}})\gg
     K^{1+\beta+(1-\alpha)\sum_{i=2}^{u+1}\beta^i}
 \quad\text{if}\quad K^{\beta^{u+1}}\ge N^\delta .
```

As $\beta\uparrow1/2,\ \alpha\downarrow1/2,\ u\to\infty$ the exponent
approaches $1+1/2+(1/2)(1/2)=7/4$. Choose fixed parameters with

```math
(4/7+\varepsilon)
       \left(1+\beta+(1-\alpha)\sum_{i=2}^{u+1}\beta^i\right)>1
```

and then $0<\delta<(4/7+\varepsilon)\beta^{u+1}$ sufficiently small.
This contradicts $M(1)=o(N)$. Consequently every power up to
$N^{3/7-\varepsilon}$ divides the final $D$, and (2) gives the
desired descent.

Using only the simpler inverse-sum proof with $\alpha>2/3$ gives
the limiting exponent $1+1/2+(1/3)(1/2)=5/3$ instead. The same
proof with $2/5-\varepsilon$ in (2) and $3/5+\varepsilon$ in the
lower bound on $K$ gives a separate descent theorem under this
more restrictive condition.

The argument uses a fixed positive margin in this exponent. The
two-neighbor construction (3) places two products of size
$>K^\beta$ in a counting interval of length $O(K)$.
Its elementary rounding estimate requires $\beta<1/2$.
Nothing here rules out a first failure at an unresolved large prime
power or in the extreme spans omitted from (1).

## Transfer for other sets of centers

The counting argument supports the following additional input, with
different exponents at each step. Use any fixed finite collection of
triples $0<y<x\le .22,\ w\in\mathbb R$, taking $\delta$ smaller
than every $y$ in the collection. For each triple assume that for
each initially missing $q=p^a$ with $K_q\ge N^x$, apart from
specified exception rows, there is a set $J_q$ of $\gg K_q$
distinct sites

```math
n=qj,\qquad K_q/2<j\le3K_q/4,\qquad p\nmid j,\qquad
     \text{all prime powers in } n-1,n+1\text{ are }\le N^{1-y}.     \tag{7}
```

The sets and exception rows are given before sampling $P$.
Include all the $J_q$'s in the simultaneous sampling conditions
alongside (3) and the original hole sets. The identical proof works
with $O(N)$ tests. Resolve powers by the same procedure, using one
$P$ and thus one terminal $\mathcal L$ for all triples.

**Transfer.** Suppose $M(N^x)\ge N^w$ and the total weight
$\sum K_q$ of the exception rows with $K_q\ge N^x$ is $o(N^w)$.
Then

```math
M(N^y)\gg N^{(1-\alpha)y} M(N^x).                \tag{8}
```

Indeed the nonexceptional rows contribute $(1-o(1))M(N^x)$.
In each such unresolved row at most $o(K_q)$ sampled centers from
(7) have a second unresolved power, by the same cofactor bound as
before. Fewer than $K_q^\alpha$ are available. Thus $\gg K_q$
of the centers require an obstructing hole. Every unresolved exact
power $r$ at such a hole has $K_r\ge N^y$. Each obstructing hole
is used at most twice, as in (5). Therefore

```math
M(N^x)\ll \sum_{\substack{r\in\mathcal L\\K_r\ge N^y}}h_r
       \ll N^{-(1-\alpha)y} M(N^y)+M(d)^2/N.
```

Here $d$ is the least terminal unresolved power when $\mathcal L$
is nonempty. Since $d>N^{.347}>N^x$, the last term is $o(M(N^x))$.
This proves (8). The same implication works for any fixed $x$ with
$N^x\le d$. A weighted exception bound only for *terminal* rows
suffices if available for the sampled outcome.

### Smaller sets of centers

For completeness this transfer also works with
$\gg K_q/L^2$ centers in (7), at the cost of $L^{-2}$ on the
right of (8). To justify the losses, take
$\delta<.34\beta$ and use (6) at $B=N^{.34}$. Its proof only
requires $B\le d$, independent of any upper bound assumed on $d$.
It gives $M(N^{.34})\ll N^{1-c_0}$ with
$c_0=.34\beta(1-\alpha)>0$.
A second unresolved power dividing $j\le K_q$ has length at
least $q>N^{.347}$, so the loss per row to such sites is now
$O(K_q N^{-c_0})$. Also $M(d)^2/N\ll N^{-c_0}M(N^x)$.
Both costs are negligible after the logarithmic loss, while sampling
still succeeds because $K_q\ge N^x$. The same reasoning allows any
fixed power of $L$.

When the input to (7) specifies a marked prime on each side, a
sufficient additional check is that each marked prime lies between
$N^y$ and $\min(N^{1-y},K_q^{1-\xi})$ for some fixed $\xi>0$.
Discard the sites where a marked prime occurs twice on its side.
For either sign the cost, summed over all possible marked primes, is
$O(K_q/N^y+K_q^{1-\xi})$ by counting one residue modulo the square
or none. The remaining prime itself is at most $N^{1-y}$, and
every other power on that side divides its complementary factor
of size at most $N^{1-y}$.
