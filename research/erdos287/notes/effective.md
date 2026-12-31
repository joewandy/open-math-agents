# G9 · A repair argument with explicit size and span

**Paper proof for review.** This addresses the numerical onset problem in
[the earlier reduction](sparse.md). It uses a different collection of
denominators from the earlier asymptotic result and allows exceptions.
None of the estimates here has been formalized. The argument does not
show that a counterexample is impossible.

For an integer interval a *word* selects both endpoints and at least
one end of every consecutive pair. Write $R(A)=\sum_{n\in A}1/n$.
Throughout put

```math
\begin{gathered}
 N\in\mathbb N,\quad L=\log N\ge4800,\quad l=\log L,\quad
 S=\sqrt N,\quad H=64L,\quad R_0=L^6,\quad B=L^{19},\quad \eta=L^{-5},\\
 I=[m,b]\cap\mathbb Z,\quad .99N\le b\le N,\qquad
             1.08\le h=\log(b/m)\le1.62 .                            \tag{1}
 \end{gathered}
```

In particular $m>.19N$. All logarithms are natural. A power is a
prime power of positive exponent.

**Claim.** Given *any* word $U$ in $I$, before using its mass one
can choose a multiplier $D$, a divisor of the lcm through $N$,
with the following properties.

1. For each prime $p\le S$ take its first power $q\le S$ missing
   from $D$, if any. Their reciprocal sum is at most $10000/L^3$.
   In particular every power below $L^3/10000$ divides $D$.
2. For primes $P>S$ the construction below specifies which ones
   to include. It guarantees a correction when a suitable collection
   of cofactors is available. There is no guarantee for every prime.
3. If $D R(U)\in\mathbb Z$, there is a word on $I$ with
   reciprocal sum exactly one. No common pattern of selected sites
   is asserted between the two words.

Consequently drop $N$ from a proposed first failure with maximum
$N$ and take $b$ to be the penultimate term. If (1) holds on the
trim and $N\mid D$, then $D(1-1/N)$ is integral and a smaller
failure results. In particular this gives an explicit descent for
maxima whose full prime powers are all below $L^3/10000$ in this
span. If a power of $N$ is among the exceptions, the small sum
in item 1 cannot be used to dismiss it. The cutoff $4800$ lies
below the logarithm of the joined Lean endpoint.

The argument uses the [Fourier method for reciprocal sums](grid.md).
The point of the new construction is to line up many frequencies
using sites $dr$ with the **same short interval of prime multipliers**
$r$ for each $d$. A second prime factor in $d$ allows a short
progression count uniformly in the power being repaired. The small
and large powers play different roles. A long row at a large prime
will be corrected by elementary counting of inverses.

## Estimates used throughout

The external numerical facts are the classical estimates of
[Rosser and Schoenfeld, pp. 69–71](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6)
and [Montgomery and Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3).
We use $\vartheta(x)\le1.017x$, and
$\vartheta(x)\ge(1-1/(2\log x))x$ for $x\ge 10^4$,
$x/\log x\le\pi(x)$ for $x\ge17$,
$\pi(x)\le1.256x/\log x$ for $x>1$.
For $x\ge10^4$ use

```math
\left|\sum_{p\le x}1/p-\log\log x-c\right|
        \le 1/(2\log^2 x),\qquad
 \prod_{p\le x}(1-1/p)^{-1}\le 1.8\log x .
```

The progression bound is $2y/(\varphi(k)\log(y/k))$ primes in
any single coprime class mod $k$ on $(x,x+y]$ for $x>0,\ y>k$.

Let $\mathcal R$ be the primes $H<r\le1.5H$, $J=|\mathcal R|$.
The theta bounds by subtraction give

```math
.38H/\log H\le J\le .62H/\log H.              \tag{2}
```

For the upper bound the actual subtraction at $H\ge307200$
costs less than $(1.5\cdot1.017-1+1/(2\log H))H$.

Call a cofactor $j$ **thin** if $j\le B$ or all its prime factors
are at most $R_0$. For any integer $k$ with at most four
different prime divisors use the estimates

```math
\begin{aligned}
 \frac{k}{\varphi(k)}
   \sum_{\substack{j\ \mathrm{thin},\ (j,k)=1\\j\le L^{24}}}1/j
       &\le 20.1l+5,\\
 \frac{k}{\varphi(k)}
   \sum_{\substack{j\ \mathrm{thin},\ (j,k)=1\\j>L^{24}}}1/j
       &\le .21l,\\
 \sum_{j>N^{.30},\ j\ \mathrm{thin}}1/j &\le .01\eta .              \tag{3}
\end{aligned}
```

Here and below subscripts involving reals denote ordinary integer
inequalities. To verify the first term through $B$, inclusion and
exclusion on the primes in $k$ gives, after normalization,
$\log B+\gamma+\sum_{p\mid k}\log p/(p-1)$ with error less than
$200/B$. The harmonic sum through a real $x$ differs from
$\log x+\gamma$ by at most $2/x$, including $0<x<1$.
There are at most 16 divisor terms and $k/\varphi(k)<5$.
Thus this part is at most $19l+5$.

For $y=R_0$ and $v=2/\log y<.04$, the normalized reciprocal
tail of $y$-smooth numbers above $T$ is bounded by

```math
\frac{k}{\varphi(k)}
       \prod_{\substack{p\le y\\p\nmid k}}(1-p^{-1+v})^{-1}
                    T^{-v} \ \le\ 100\log y\, T^{-v}.                \tag{4}
```

Indeed deleting factors for $p\mid k,\ p\le y$ more than pays
for their normalization. The others cost at most $(1-1/y)^{-4}$.
The logarithmic derivative of the full product at $0\le u\le v$
is at most

```math
\sum_{p\le y}\frac{\log p}{p^{1-u}} + 4
       \le 1.017\left(1+\frac{y^u-1}{u}\right)+4 .
```

For the tail of the geometric series use
$2.1\sum_{n\ge2}(\log n)/n^{1.9}<4$ by integral comparison.
The last bound follows by partial summation from the theta upper
bound, with the continuous value at zero. Integrating gives a log
increase below 4 since $\sum_{j\ge1}2^j/(j\,j!)<3.685$.
Together with the product bound at zero this proves (4). Use
$T=B,L^{24},N^{.30}$, respectively. For the last bound
$600l\exp(-.1 L/l)\le.01 L^{-5}$ at $4800$ and the ratio
decreases thereafter. This proves (3).

## A progression with two neighboring sites

For $P>S$ prime let

```math
\mathcal T=\{Pj\le N:P>S\text{ prime},\ j\text{ thin}\}.
```

Consider a progression of possible centers

```math
n=Drt,\qquad .38N/(HD)<t\le .65N/(HD),\quad
          r\in\mathcal R,\qquad S/H\le D\le2S,                     \tag{5}
```

where here $D$ denotes a local progression parameter, not the
eventual multiplier. Write $T=.27N/(HD)$ for the length of the
$t$-interval. The parameter $D$ has at most three distinct prime
factors including a designated prime $p$. We can restrict to
$p\nmid t$. Set $\tau=1-1/p$ if $p\le1000$, and $\tau=1$
otherwise. In the latter case discard $p\mid t$ separately at
cost at most $.001T+1$.

For either sign the number of these $t$ with $n\pm1=Pj$ in
$\mathcal T$ and $j\le N^{.30}$ is at most

```math
.18\tau T.                            \tag{6}
```

For $p\le1000$ split into the $p-1$ nonzero classes of $t\bmod p$
and use modulus $k=Drp$; otherwise use $k=Dr$.
In either case $P$ is prime to $k$ since it divides $n\pm1$
and every prime of $k$ divides $n$. The same holds for $j$.
After division by a fixed $j$ the prime interval has length
$DrT/j$. The progression bound applies because

```math
\log(DrT/(jk))\ \ge\
       \begin{cases}.45 L& j\le L^{24},\\ .19 L&j\le N^{.30}.\end{cases}
```

Indeed $T\ge .135 S/H$ and the extra factor in the modulus is
at most 1000. Adding over classes gives the factor $\tau$.
By (3) the count divided by $\tau T$ is at most

```math
\frac{2(20.1l+5)}{.45L}+\frac{2\cdot.21 l}{.19 L}<.18.
```

All inequalities use $L\ge4800$. In particular we use only an
upper bound for a single progression at a time.

## An adjustable set on a large prime row

Let $P>S$ be prime and $K=N/P\ge B$. Let $V$ be any set of
at least $\eta K$ nonthin cofactors $1\le j\le K$. Then

```math
\left\{\sum_{j\in E}j^{-1}\bmod P:E\subseteq V\right\}
                                    =\mathbb Z/P\mathbb Z .          \tag{7}
```

Here $K<P$. For $0<h'<P$ put
$\delta=\eta\log R_0/(8L\log K)$.
If $\|h'j^{-1}/P\|\le\delta$, write $jz=h'+aP$
with $|z|\le\delta P$. Write $j=fr$ with $r>R_0$ prime.
For fixed $f$, $a$ lies in one class modulo $f$ in an interval
of length $2\delta K$. Each nonzero $h'+aP$ here has magnitude
at most $N$. Counting possible prime factors gives at most

```math
\frac L{\log R_0}
        \big(2\delta K(1+\log K)+K/R_0\big)<\eta K/2
```

such $j$. Independent fair choices therefore give nonzero-frequency
magnitudes at most $\exp(-\eta K\delta^2)<1/P$, by the cosine
inequality in [the grid proof](grid.md). For the strict inequality
$K/\log^2 K$ increases, and at $K=L^{19}$ the exponent is
$L^2(6/19)^2/64>L$. Fourier inversion proves (7).

## Choosing the small powers and protecting the holes

Fix the input word $U$. Start with $Q=\operatorname{lcm}(1,\ldots, \lfloor S\rfloor)$, and subsequently remove powers from its factorization.
Write $\mathcal B$ for the first missing power at each affected
prime, using only powers at most $S$. Thus a number with all its
powers $\le S$ divides $Q$ just when it avoids the multiples of
$\mathcal B$.

Form $F$ from the holes $I\setminus U$ by the following rules.

* Leave in $F$ every hole divisible by a member of $\mathcal B$,
  every hole with a proper power $>S$, and every hole in $\mathcal T$.
* For each $P>S$ prime, order the remaining holes $Pj$ by increasing
  $j$. Put the first $\lceil\eta N/P\rceil$ into $F$, or all
  if there are fewer. If the required count is reached, declare $P$
  ready and call these first holes its reserve.
* No other holes belong to $F$.

These definitions refer to the original word throughout. The set $F$
can only increase when $Q$ shrinks. Indeed holes leaving an ordered
list enter the first class and any still eligible member of the old
initial segment stays in the segment. The last ordered lists have
$K=N/P>B$ whenever nonempty. In particular $\lceil\eta K\rceil \le2\eta K$.

Except for multiples of $\mathcal B$ and elements of $\mathcal T$
with $j\le N^{.30}$, all of $F$ is in a set $E$ with

```math
|E|\le 3\eta N.                       \tag{8}
```

One can take the union of the last initial segments, the remaining
thin sites, and the proper-power sites. The first contribution is
at most $2\eta N\sum_{S<P\le N}1/P<1.4\eta N$. The second
is at most $.01\eta N$ by (3). For each exponent $i\ge2$
the reciprocal sum of $p^i>S$ is at most
$1/S+S^{-1+1/i}/(i-1)$ by comparison with an integral over all
integer bases. Sum up to $L/\log2$ and multiply by $N$. The
result is less than $.01\eta N$.

A **block** has an even index $d$ with
$.38N/H<d\le.65N/H$. Its usable primes are those $r\in\mathcal R$
for which $dr\mid Q$ and neither neighbor of $dr$ is in $F$.
These centers are strictly interior to $I$. Keep a block if at
least $.55 J$ primes are usable. If some power $q\mid Q$ has
fewer than $N^{1/4}$ kept blocks with $q\mid d$, drop that power
and all its higher powers from $Q$, then repeat. One can break ties
by choosing the least failing power. The algorithm is finite.

### The losses cannot cascade

We claim, at every stage, that

```math
\sigma=\sum_{q\in\mathcal B}\frac1q<10^{-6},\qquad
 \sigma_1=\sum_{\substack{q\in\mathcal B\\q>S/H}}\frac1q
                                            <10^{-4}/H.            \tag{9}
```

In fact we will get $\sigma\le10000/L^3$. We give the counting
details since the holes are not independent, and a total bound on
exceptional sites by itself says little about an individual row.

Take a tested power $q=p^a$ and set $g=1$ for $p=2$, $g=2$
otherwise. Apart from $q$'s own base assume we have a collection
of forbidden powers, one per prime, with reciprocal sums at most
**twice** the bounds in (9). We can use a later, larger set of holes
than at the test, provided these powers account for the missing small
powers at the test outside $p$, and we handle (8) at that later
stage. We insist on *exact* valuation $a$ at $p$. For the
neighboring sites no power of $p$ matters since $p\mid d$.

Set $z=S/(Hgq)$. For $z\le1$ use $u=1$ only. For $z>1$
use all primes $512z<u\le4096z$ different from $p$ and not
forbidden. Such $u$ are below $S$. We have

```math
\sum_u1/u \ \ge\ .5/\log(4096z) \quad(z>1).           \tag{10}
```

Before deleting forbidden primes the two prime count bounds and
division by $4096z$ give more than $.7/\log(4096z)$, even
after deleting $p$. When $L$ grows, (9) alone need not be
small relative to $1/\log(4096z)$. Accordingly we use the extra
inductive cap $\sigma\le 20000/L^3$, doubled in the same way.
Since $\log(4096z)\le L$, this suffices for (10). In the
first-crossing argument below include this cap as well as (9).

For each $u$ take the parameters

```math
D=gqu,\quad d=Dt,\quad
             .38N/(HD)<t\le .65N/(HD).
```

Thus $S/H\le D\le 2S$, $t\le.65 S$, and (5) applies.
For each $u$ we count pairs $t,r$ making a usable center,
temporarily ignoring the exceptional neighbors in $E$.
The count is at least $.62\tau TJ$, with the following losses.

1. There are at least $\tau T-.001 T-2$ eligible $t$ with
   $p\nmid t$. Discard $r=p,u$ and forbidden $r$. The cost
   in the fraction of primes is at most
   $(2+1.5H\sigma)/J<.001$ by (2) and the doubled cap.
2. Require $u\nmid t$ for $u>1$, and $r\nmid t$.
   The losses are at most $T/512+1$ and $T/H+1$ per $r$.
   The factor $g=2$ can raise a power of two in $t$ above
   $S$ only when $t$ is divisible by the largest power of two
   at most $S$, costing at most two more. All other powers of
   $dr$ are at most $S$.
3. For each forbidden $v$ outside $p$, losing $dr$ to $v$
   costs at most $2T/v+1$. If the base is $u$ or $r$
   there is no loss. These primes are allowed to the first power
   and step 2 has excluded further copies in $t$. Of the remaining
   bases only 2 can divide $Dr$, and then only to the first power.
   Losing a neighbor costs at most $T/v+1$ per sign. The total
   divided by $\tau T$ is at most

```math
8\sigma+6(S\sigma/H+S\sigma_1)/T<.010
```

   under the doubled bounds, since $T\ge.135S/H$.
   Here one counts the first missing powers only, even if some
   higher powers were removed earlier.
4. Thin neighbors with $j\le N^{.30}$ cost at most
   $.36\tau T$ per $r$ by (6).

For clarity, the sum of the relative losses just listed is at most
$.002+.001+.004+.010+.36+.001<.38$, absorbing rounding errors.
In this count the numerator $d r$ with $q\mid d$ is divisible
by none of the other forbidden powers. This fact will prevent a
loss proportional to the number of rows.

Suppose $q$ failed the test. For fixed $u$, at most
$N^{1/4}$ of the $t$'s could give kept blocks at that test.
The remaining blocks had fewer than $.55J$ usable primes. Since
we have $p\nmid t$ there are at most $\tau T+2$ relevant
blocks. Hence at least

```math
.06\tau TJ                              \tag{11}
```

of our pairs must have a neighbor in $E$. This also applies with
the later exclusions above. A pair in the count would have been
usable at the earlier test unless it is blocked by the later $E$.
The difference between $.62-.55$ and $.06$ absorbs
$(N^{1/4}+2)/T$.

For fixed $q$, a given $n=dr$ is counted at most
$L/\log H$ times for the choice of $r$ and, if $z>1$, at
most $L/\log(512z)$ times for $u$. For fixed $r,u$ the
index $t$ is determined. From (2), (10), (11),
$\log(512z)/\log(4096z)\ge3/4$ for $z>1$, and
$\tau\ge1/2,\ g\le2$, there are at least

```math
.00055\,\frac{N}{qL^2}
        \quad\text{different such centers, and at least}\quad
             .0015\,\frac{N}{qL}\quad\text{if }q>S/H.              \tag{12}
```

These lower bounds use only $.06\cdot.27\cdot.38/4$ and a
further factor $.5\cdot.75$ in the first one.

Take the first step violating any of the three caps. Before that
step (12) for the newly dropped $q$ alone gives
$1/q\le(6/.00055)L^{-3}$ by (8), using the *previous* state
for the other powers. The factor 6 counts both neighbors of each
exceptional hole. For $q>S/H$ we also have $1/q\le H/S$.
Thus immediately after this step the doubled caps hold. In
particular $(6/.00055)L^{-3}<10^{-6}$.

Now apply (12) simultaneously to the **first missing** powers in
this new state, using the other first missing powers and the set
$E$ of this state in all the counts. Each was actually tested
and failed earlier or just now. Exact valuation, the exclusion of
the other missing powers and the monotonicity of $F$ make the
counts valid with this one final choice. The centers counted for
different $q$'s are disjoint. Summation gives

```math
\sigma\le (6/.00055)L^{-3},\qquad
       \sigma_1\le (6/.0015)L^{-4}.
```

These contradict the first violation, and hold at termination too.
For the stated refinement of the first bound we can use
$|E|\le 2\eta N$ already proved in (8) (the sum of the three
bounds there is less than $1.42\eta N$). This gives
$\sigma\le(4/.00055)L^{-3}<10000/L^3$.

## The reserve of even centers gives an entire grid

Fix the final $Q$ and $F$. Let $A$ be the set (without repetitions)
of usable $dr$ in kept blocks. Then

```math
|A|\ge .0001N/L^2,\qquad
             .0001/L^2\le w=R(A)<.015.                            \tag{13}
```

For the lower bound repeat the count for $q=2$, which survives.
For fixed $u$, the $.62\tau TJ$ pairs counted before accounting
for $E$ can lose at most $.55(\tau T+2)J$ to blocks that are
not kept. Thus the conversion from (11) to (12) gives at least
$.00055N/(2L^2)$ different centers in $A$ or neighboring $E$.
Subtract $2|E|$. The upper bound follows by summing all even
$d$'s and all $r$, giving at most
$(\tfrac12\log(.65/.38)+4H/N)\cdot .62/\log H<.015$.

**Grid claim.** Every $x\in[w/3,2w/3]$ with $Qx\in\mathbb Z$
is $R(A')$ for a subset of $A$.
Choose elements of $A$ independently with probability $\rho=x/w$.
Since $n\mid Q$ for each $n\in A$, Fourier inversion shows
that the probability of hitting $x$ modulo one is

```math
\frac1Q\sum_{-Q/2<z\le Q/2}\operatorname{Re}
          \prod_{n\in A}f(z/n),
 \quad f(t)=\mathbb E\exp(2\pi i(\xi-\rho)t),\quad \xi\sim{\rm Bernoulli}(\rho).
```

It suffices to prove positivity since $w<1$.
Use $|f(t)|\le\exp(-\|t\|^2)$ by the sine bound.
For integer $|z|\le N^{.6}$ the products have nonnegative real part.
Indeed $|z/n|\le3N^{-.4}$, the real parts of the factors are
at least $1/2$ and the imaginary parts at most
$50|z/n|^3$ in absolute value by the cubic Taylor remainder.
The sum of absolute arguments is at most $2700N^{-.2}<1$.
The term at zero is one. Up to $.18N$ in absolute value
the other terms together cost at most
$N\exp(-.0001N^{.2}/L^2)<.01$, using (13).

It remains to count $|z|>.18 N$. Set $V=N/(4H)$.
Call $n\in A$ bad if it has no multiple in
$(z-V/2,z+V/2)$. Use the **highest** power of each prime in
$Q$ as a test. Call this power good if some kept block with
index divisible by it has no bad site among that block's usable
$dr$. For such a block its good sites have one common multiple
in the indicated interval since $d>V$. Two such blocks have
at least $.10J$ usable primes in common. Their product exceeds
$\exp(.10J\log H)>N$, so their two multiples are identical.
Consequently there is an integer within $V/2$ of $z$ divisible
by the product $D_0$ of the good highest powers. If there are
none take $D_0=1$. At least one highest power fails, since
$z$ is centered modulo $Q$ and far from zero.

If $s\ge1$ highest powers fail, each costs at least $N^{1/4}$
distinct kept blocks containing a bad site. Each such site can
be charged at most $L^2$ times, counting possible primes $r$
dividing it and prime bases dividing $d$. Each bad site gives
$\|z/n\|\ge1/(8H)$. Hence the product has magnitude at most

```math
\exp(-sN^{1/4}/(64L^2H^2))\le N^{-10s}.
```

For fixed failing powers the number of possible frequencies is at
most $(V+1)Q/D_0\le2N^{1+s}$, by counting displacements from
the common multiple and using $Q/D_0\le N^s$. There are at most
$N^s$ choices of failing powers. Summing the bounds costs less
than $.01$ before division by $Q$. This proves the grid claim.

## Using the reserve without creating a gap

Let $\mathcal X$ consist of sites in $I$ with a proper power
above $S$, a factor in $\mathcal B$, or membership in
$\mathcal T$. We will use

```math
R(\mathcal X)\le .041h .                           \tag{14}
```

Indeed the first class costs at most $6\cdot .01\eta$. For a
missing $q\le S$ use $h/q+1/m$ and sum using (9). For
$Pj\in\mathcal T$ sum first over $P$ in
$[m/j,b/j]\cap(S,\infty)$. When $j\le L^{24}$ the lower
endpoint has log at least $.95L$. Otherwise use $.5L$.
By the prime reciprocal bounds the sum of $1/P$ is at most
$1.06h/L$ in the first case and $2.01h/L$ in the second,
including a possible lower endpoint prime. Multiply by $1/j$
and apply (3) at $k=1$. The resulting constant is bounded by

```math
[1.06(20.1l+5)+2.01\cdot.21l]/L<.040
```

at $L=4800$ and decreases thereafter.

Start with the word $I\setminus F$. This fills every original
hole outside $F$. All its changes from $U$ divide $Q$ or
are sites $Pj$ with $P$ ready, $j\mid Q$. Retain the ability
to add back any of the reserved holes at each ready prime.
These additions will occur after coarse deletions. No member
of $A$ is a hole. Protect both endpoints from deletions.

For the coarse deletions take even interior sites outside $A$
and $\mathcal X$ at distance at least two from $F$. Every
such site divides $Q$ or equals $Pj$ with $P>S$ prime and
$j\mid Q$ nonthin. For each such prime not yet ready, use
these last sites to prepare another reserve, of deletions this
time. If there are at least $\lceil\eta N/P\rceil$ such sites,
take exactly that many, in increasing order, and declare the
prime ready too. If fewer, discard all its candidates. Neither
the newly reserved nor the discarded sites are used for coarse
deletions. Let $\mathcal P$ be the final set of ready primes
and put

```math
D=Q\prod_{P\in\mathcal P}P.
```

This completes the definition promised above, without a test of
$R(U)$. The two types of reserve and the final discards together
cost at most $4\eta N$ sites, by the prime reciprocal bound as
in (8). Use $1/m<6/N$ for all their weights.

The starting mass is at least $h-.041h-24\eta>1+w$.
Deleting all coarse candidates leaves mass at most

```math
h/2 + 2.001\cdot .041h + w + 100\eta <1.     \tag{15}
```

To see this, take all odd sites for an upper bound, at cost
$\le h/2+2/m$. Even sites lost from the pool because of
$\mathcal X$ or its holes cost at most $2.001R(\mathcal X)$.
An even member accounts for itself, and an odd one for at most
two adjacent even sites, each of similar weight. Even sites
next to other members of $F$, the reserved and discarded sites,
and endpoints are covered by the remaining error. The reserve
$A$ costs $w$.

Now assume $DR(U)$ is integral. Stop coarse deletions on first
crossing down to $1+w/2$, incurring error at most $6/N$.
All changes so far are at divisors of $D$. At each $P\in\mathcal P$
use its own reserve to make the numerator after multiplication by
$D$ divisible by $P$. Indeed adding or deleting $Pj$
changes it by $\pm(D/P)j^{-1}$ modulo $P$, with a common
unit and the same sign on the whole reserve. The other such
primes are unaffected since $j\mid Q$. The hypothesis of (7)
holds for each reserve. This produces a word of mass $1+x$,
$Qx$ integral and

```math
|x-w/2|\le 6/N+24\eta < w/6
```

by (13). Delete from $A$ the subset of mass $x$ given by
the grid claim. All deletions were of even interior sites with
neither neighbor in the original $F$. Adding reserved holes
only helps. The resulting word has exact mass one, completing
the argument.

## What remains

This proof is designed to work even near the end of the known prefix.
It leaves out both extremes of the logarithmic span. The retained
denominator depends on the actual holes. The small total of exceptions
does not ensure $N\mid D$, nor does a small cofactor test ensure
that all other prime rows can be chosen at once. A separate argument
would have to handle these possibilities before using induction.
