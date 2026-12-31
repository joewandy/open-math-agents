# Rebuilding the sum near the true range of a pattern

This paper argument addresses the two ends of the allowed logarithmic
span in Erdős 287. Its test is about how much mass can be added or
removed at **the same endpoints**. It does not require an estimate
for the spacings of forbidden primes. The remaining uncertainty in
the two mass thresholds is $O(1/\log N)$ for the [sparse
criterion](sparse.md). With more rows one can make it smaller.
The [error estimate](#the-size-of-the-remaining-error) obtains a
smaller error matching the necessary order at one end. There is no
numerical onset or formal verification of the estimates.

## The proposed test

Let $N$ be sufficiently large, $L=\log N,\ \ell=\log L$,
$I=[m,b]\cap\mathbb Z$, $.99N\le b\le N$, and

```math
.99\le H=\log(b/m)\le2.01.
```

Every site in $I$ is in $[N/10,N]$ and $m<.369N$ when
$H\ge1$. The latter inequality will only be needed for choosing
cofactors. Where a site must exceed $m$ we actually have
$m\le e^{-.99}N<.372N$, which also suffices. Write $R(S)= \sum_{n\in S}1/n$, and $\mathcal D(S)$ for the starting positions
of pairs of consecutive holes in $I$.

Use the system of retained rows in [the sparse proof](sparse.md)
with a sufficiently large fixed saving exponent, say $A=12$.
Call the union $H_*$ to distinguish it from the logarithmic span.
Choose a subset in each retained row satisfying the integrality
condition (2) there, and including both endpoints if they belong to
these rows. A choice specifies both the selected and the omitted
sites of $H_*\cap I$. Let $S_{\max}$ be the choice plus all sites
outside $H_*$ in $I$, with defects $\mathcal D=\mathcal D(S_{\max})$.

Among lists with this pattern on $H_*$, both endpoints, and no
defects besides $\mathcal D$, write

```math
r_-=\min R(S),\qquad r_+=\max R(S)=R(S_{\max}).
```

This is just a path calculation, with no divisibility tests on
the remaining sites. For $r_-$ first protect the two endpoints,
all specified sites and the neighbors of the specified holes.
In each remaining consecutive run $c,\ldots,d$, omit
$c,c+2,\ldots$ through $d$. Within each pair $c+2i,c+2i+1$
at most one site can be omitted, and the first saves more mass.
The last singleton, if any, can be omitted too. This proves optimality.
Write $S_{\min}$ for the result. Filling its additional holes
one at a time goes from $r_-$ to $r_+$ in steps at most $10/N$.

**Necessary.** Every list of exact mass one and no defects supplies
such a pattern with $\mathcal D=\varnothing$ and $r_-\le1\le r_+$.
This follows by separation of residual denominators. For a list with
defects it supplies a pattern with no more defects, but may have other
defects outside those rows. The necessity about $r_-$ here is for
zero defects.

**Sufficient with slack.** There is a constant $C_*$ independent
of the endpoints and pattern such that

```math
r_-\le1-C_*/L,\qquad r_+\ge1+C_*/L             \tag{1}
```

suffice to construct a list of exact mass one with the same endpoints
and defect set contained in $\mathcal D$. Its pattern need not stay
fixed. In particular when $\mathcal D=\varnothing$, (1) gives
a candidate for the original problem. A list with no defects is the
same as an increasing list of distinct sites with all gaps at most two.

This is useful for descent. For example, suppose $M\notin H_*$
is a maximum of an exact candidate, with $.99N+2\le M\le N$,
and take $b$ its previous site. The same pattern works on
$[m,b]$, with both endpoints and zero defects, because $b=M-1$
or $M-2$ and removal of $M$ loses no retained occupation.
If (1) holds there the maximum can be reduced. If it is the first
failure, one of the two bounds must fail there. Since the shortened
list itself has mass $1-1/M$, this places one of the true extremal
masses for its pattern within $C_*/L+1/M$ of one. No positive
lower bound on that distance is assumed.

The proof has three parts. First we move an arbitrary pattern to
the grid for $P=\operatorname{lcm}(1,\ldots,\lfloor N^{.58}\rfloor)$
with small changes. Next we restore exact mass at a small distance
from a given grid word using a random local choice. Finally we apply
both parts to a word near the desired endpoint of the mass range.

## Small correction sets on the long prime rows

A useful elementary observation replaces the large pools for the
long rows in [the sparse proof](sparse.md#omitting-sites-on-the-remaining-rows).
Suppose $q>N^{.58}$ is prime, $K=N/q\ge L^C$, $C>210$,
and $\mathcal J\subseteq[1,K]$ has size at least $c K$
for fixed $c>0$. Each $j\in\mathcal J$ has a prime factor
$r>K^{.01}$. Then **one pool of at most $\lceil L^6\rceil$
members** of $\mathcal J$ supplies every residue modulo $q$
by subset sums of inverses.

Fix $1\le h<q$. Let $\|x\|$ denote distance to the nearest
integer. For a small phase $\|h j^{-1}/q\|\le L^{-2}$, where
$j^{-1}$ is an inverse modulo $q$, write

```math
jz=h+a q,\qquad |z|\le q/L^2,\quad
                              |a|\le K/L^2+1 .
```

Choose $r$ as above, and put $j=rt$. Now $t\le K^{.99}$.
For **fixed** $t$ the integer $a$ belongs to just one residue
class modulo $t$ since $(q,t)=1$. Each nonzero $h+a q$
has absolute value at most $3N$, so has $O(L/\log K)$
possible prime factors above $K^{.01}$. Therefore the number
of small phases for this $h$ is at most

```math
O\left(\frac L{\log K}
        \sum_{t\le K^{.99}}\left(\frac{K}{tL^2}+1\right)\right)
       = O\left(\frac K L+\frac{K^{.99}L}{\log K}\right)=o(K).
```

This argument does not need a divisor estimate uniform down to
powers of $\log N$.

Draw $\lceil L^6\rceil$ indices independently and uniformly
from $\mathcal J$. The probability of any repetition is
$O(L^{12}/K)=o(1)$. For each $h$ the chance that fewer than
half the draws have phase above $L^{-2}$ is at most
$\exp(-c' L^6)$ by the elementary bounded variable bound.
Take a union over $h$. On a successful pool choose the terms
independently with probability $1/2$. By the [cosine
bound](grid.md#detecting-the-target-modulo-one) each nonzero Fourier
coefficient has magnitude at most $\exp(-c'' L^2)$.
The sum of such magnitudes is less than one, so every residue occurs.

## Moving to the first grid

Take any list with the stated pattern and both endpoints, of any
mass. In each remaining prime row choose an interior pool, avoiding
neighbors of all retained sites and separated from all the other
pools as in [the sparse construction](sparse.md#choosing-the-other-rows).
We show they can be chosen with total size $O(N/L)$.

* For long rows use the separated selection in that proof and
  then the small pool just proved. The total cost is
  $O(L^6 N/L^C)=o(N/L)$.
* For the other rows $K_+\le k_q=\lfloor N/q\rfloor,\ K_q<L^C$,
  use a scaled copy of the entropy window,
  with $x=\lceil5T_0\rceil,\ K_+=20x$. In a bin
  $J\le k_q<1.01J$ take the same integer $d$ for the entire bin
  with $.42\cdot1.01J/x<d\le.475J/x$. There is always such an
  integer by the interval length. Take $j=2dt$ with
  $.45 x<t\le x$. Thus $.378 k_q<j\le.95 k_q$. We do not
  need the upper bound on valuations of $d$ from the earlier
  application. Here $2d$ is a unit modulo $q$ since
  $q>N/L^C$, and $j<q$. The total size of these pools is at most
  $x\pi(N/K_+)=O(N/L)$.

We give details ensuring those small pools are available. A fallback
to the larger original pools on a set of rows of total weight
$O(N/L^2)$ is harmless. As in the dilated construction
we must account both for prime exceptions and for forbidden neighbors.
Here we allow the dilation to be chosen separately for each row in
the bin to handle the full range through $L^C$.

First, the entropy proof
works unchanged in the range $q>N/L^C$ for any fixed $C$.
Indeed its determinant comparison uses $q\le N,\ q>D$, and
its collision estimates require $q>x$ and $\log q\gg L$.
It gives residue coverage for $t$ in the stated interval even
after $\lfloor\ell^{12}\rfloor$ deletions, apart from
$O(N\exp(-\ell^2))$ primes. Their weight is at most $L^C$
times this, hence negligible.

Next consider the prime neighbors with $k_r<K_+$. For a fixed
bin and a fixed $d$, count indices in the dilated pool satisfying

```math
q(2dt)+\sigma=hr,\quad h\le K_+ .
```

Use [the increasing-dimensional estimate](sparse.md#a-bound-for-rows-that-touch-too-many-short-rows).
In its proof, after fixing the class of $q$, the variable $t$
occupies at most one class modulo $h$. If $(2d,h)>1$ there
is no solution. In the count of index choices the factor
$K\log(2B)+B$ there is therefore replaced by $x\log(2K_+)+K_+$.
The form count, nonzero determinant and logarithmic size bounds are
unchanged, since $2dt\le L^C$ and distinct indices are used.
An inconsequential enlargement of the bin covers rounding of $k_q$.
With threshold $\ell^{12}/4$, the expression raised to the moment
order is $O(\ell^{-8})$ for orders $O_C(\ell/\log\ell)$. Take
a sufficiently large constant in that order to pay for all
$O_C(\ell)$ bins and $O(L^C)$ dilations. This costs in total
$O(N/L^3)$ weight in fallback rows. Outside them every dilation
loses at most $\ell^{12}/4$ terms for these neighbors.

The remaining retained sites, including all proper-power sites of
the sparse system, have total size $O(N/L^{12})$. Suppose even
the **best** of the $\gg J/x$ admissible dilations in a row
loses more than $\ell^{12}/2$ terms to these neighbors.
Count incidences of the form $q(2dt)$ next to one of these
sites. Each incidence without the factorization of the index is
counted at most $L^{o(1)}$ times since $2dt\le L^C$ and the
divisor bound is uniform for fixed $C$. Thus charging the full
weight $K_q=O(J)$ costs at most $O(xL^{o(1)})$ per distinct
incidence. Every retained site has at most two neighbors, and each
such neighbor is in at most one of these prime rows. As
$x=L^{1+o(1)}$, the total fallback weight is $O(N/L^3)$.
We can now choose a dilation with at most $\lfloor\ell^{12}\rfloor$
deletions overall in every other row. Any fallback uses the original
pool for the unretained row, already separated from the retained
sites. All the shorter pools, both new and old, are even. The long
pools avoid their neighbors.

To use the pools on an arbitrary starting list, **first fill all pool
sites and their neighbors**, leaving the retained choices unchanged.
Each prime row now has every site of its own pool present. Remove
a subset in each so the final inverse sum in that row vanishes.
Because all prefillings were done at the start, a neighbor belonging
to a different unretained row has already been accounted for in
the target for that row. Separation ensures that no chosen deletion
loses either neighbor. The resulting set $S$ satisfies

```math
P R(S)\in\mathbb Z,\qquad
       |S\mathbin{\triangle}S_{\rm start}|=O(N/L),\qquad
       \mathcal D(S)\subseteq\mathcal D(S_{\rm start}).             \tag{2}
```

Thus $|R(S)-R(S_{\rm start})|\le C_2/L$ for a fixed $C_2$.
This step works simultaneously on all the rows. Selecting pools first
is essential when the initial list includes many holes.

## Local changes on a much finer scale

We give a separate statement which also works without the sparse
construction. In this part $P$ is the .58 denominator above. Fix
$c>0$. For some fixed $\sigma>0$, the following holds for all
sufficiently large $N$. Suppose $S$ has both endpoints,
$|\mathcal D(S)|=o(N)$, and $P R(S)$ integral. Let

```math
N^{-\sigma}\le |1-R(S)|=o(1).              \tag{3}
```

Use the relevant condition below.

* If $R(S)<1$, at least $cN$ sites in $I$ are holes.
* If $R(S)>1$, at least $cN$ interior sites are selected with
  both neighbors selected.

Then there is a list of exact mass one with these endpoints and
defect set contained in $\mathcal D(S)$. Both little-oh assumptions
may be replaced by sufficiently small fixed bounds. In this statement
and below constants can be chosen in terms of $c$ only, in addition
to the fixed estimates used.

### Recording very few changes

We specify the adjustments to the closer-margin proof.
Fix $0<v<10^{-9}$ sufficiently small, then take
$\sigma=v/8$. Put $V=vL,\ U=\lfloor N\exp(-3V)\rfloor$.
The reciprocal sum of prime powers initially missing from
$\operatorname{lcm}(1,\ldots,U)$, up to $N$, is

```math
\log(1/(1-3v))+o(1)\le 4v
```

by the prime reciprocal estimate and the bound on proper powers.
Use pruning by old holes,
keeping the distance test with $\lambda=1/1000$. It only needs
a sufficiently small fixed initial missing sum and enough sites in
the interval. The latter holds uniformly even at $H=.99$, since
$.99(1-e^{-.99})/2>.30$. In the notation there, the final
denominator $Q$, the protected holes $F_0$, and the sum $t$
of reciprocals of missing prime powers obey

```math
t=O(v+|\mathcal D(S)|/N),\qquad
       |F_0|+\#\{1\le n\le N:n\nmid Q\}
                         =O(vN+|\mathcal D(S)|).                   \tag{4}
```

Each highest power $q=p^{v_p(Q)}>1$ has at least
$\lambda K_q$ clean centers, i.e. interior multiples dividing
$Q$ at distance at least two from $F_0$, with $K_q=N/q$.

Use the directed resolution with small fixed loss.
In particular the proof first obtains $M(d)=o(N)$ for the least
unresolved $d$ by propagation at $N^{.2}$ before using the
averaged schedule. The initial fixed losses there are allowed
by taking $v$ sufficiently small. All central testing intervals
are still strictly interior. Take $\delta=.001,\ \alpha=.667$,
using just [the .58 schedule](averaged.md#from-exceptional-weight-to-a-bound-for-every-unresolved-row).
This produces a chain to some $D_*$ divisible by $P$, using
disjoint recorded sets of size at least $K_q^\alpha$ on rows
with $K_q\ge N^\delta$.

Thin the recorded sites independently with probability $N^{-2\sigma}$.
Each set keeps at least $K_q^{.6669}$ sites with failure probability
exponentially small in a positive power of $N$, since
$.001(.667-.6669)>2\sigma$. We can simultaneously require at
most $3N^{1-2\sigma}$ kept sites in all, by expectation and Markov.
For each highest power of $Q$, at most $5K_q$ sampled positions
could be within distance two of one of its clean centers. The chance
of keeping more than $\lambda K_q/20$ such positions is
$\exp(-\Omega_\lambda(K_q))$ or smaller by the bounded variable
estimate. Since $K_q\ge N^{3v}$, these tests all hold at once for
some thinning.

Now reverse the chain from $D_*$ to $Q$, toggling only kept
sites and filling any necessary missing neighbors. Use [the simpler
inverse-sum bound](directed.md#mass-of-each-frequency-vector) with
exponent $.6669>2/3$. The original list satisfies
$D_*(R(S)-1)\in\mathbb Z$. As in the directed proof this yields
a list $S'$ with both endpoints, no new defects and

```math
Q(R(S')-1)\in\mathbb Z,\qquad
                        |S'\mathbin{\triangle} S|=O(N^{1-2\sigma}).
                                                                    \tag{5}
```

At this point **leave the other holes alone**. In particular their
total mass need not be small. By (3) and (5) the sign of $1-R(S')$
is unchanged and its absolute value is at least $N^{-\sigma}/2$.

### A separated collection of local choices

Discard the first and last two sites of $I$ as possible centers.
At each center $n\mid Q$ allow one of the following local changes,
always with the option to do nothing.

* At a hole, fill it.
* At a selected site, require every missing neighbor to divide $Q$.
  Fill all missing neighbors. Either keep the center or delete it.

If a selected site fails the requirement, do not use it.
These tests concern $S'$. For each highest power $q$ at least
$\lambda K_q/2$ of its multiples still qualify. Indeed outside the
distance-two losses in the thinning, a clean center and its two
neighbors are unchanged from $S$. Every old hole next to a clean
center divides $Q$. Each kept position costs at most five centers,
and removing the ends has bounded cost. The same count (4) and the
small changes in (5) show that we retain at least $c N/2$ holes
when an increase is needed, or $cN/2$ sites with both neighbors
present when a decrease is needed. We call those sites favorable.

Choose a mutually separated collection $A$ of these eligible centers
by independent fair marks, keeping a marked site only if none at
distance one or two is marked. Within each class modulo five the
retention events are independent, with probability $1/32$ if all
marks are made also on the discarded boundary sites. For each test
set use the largest class and take half its expected count. As all
$K_q\ge N^{3v}$, a union bound gives one collection with

```math
\#\{n\in A:q\mid n\}\ge\kappa N/q,\qquad
      \#\{\text{favorable centers in }A\}\ge\kappa N                \tag{6}
```

for some $\kappa>0$ independent of $v,N$. The first requirement
is for every highest prime power of $Q$. Hence
$\operatorname{lcm}(A)=Q$. The intervals of radius one around
these centers are disjoint. Deleting a center always leaves both
neighbors present. No allowed combination of local changes adds a
defect or changes an endpoint.

### Choosing probabilities with the correct mean

Let $Y_n$ be the change in the reciprocal sum at center $n$.
Choose independently for all $n\in A$. Initially put weight one
on action at favorable sites and a small fixed weight
$\eta=\kappa/200$ on action at other sites. An action at a hole
gives $1/n$. At a selected site split the weight equally between
the two changes $u_n,\ u_n-1/n$, where $u_n$ is the sum of the
reciprocals of its missing neighbors. This includes $u_n=0$.
Give the remaining probability to no action.

In the required direction the contribution to the mean from favorable
sites is at least $\kappa/2$, and all unfavorable contributions in
absolute value are at most $30\eta$, since $|Y_n|\le30/N$.
The resulting mean sum has the desired sign and magnitude between
$\kappa/4$ and 30. Multiply every action weight by the same
$0<\rho<1/2$, chosen to make $\sum_n\mathbb E Y_n=1-R(S')$.
This is possible by (3) and (5), and $\rho\gg N^{-\sigma}$.
If (3) uses a small fixed upper bound, take it sufficiently small
in terms of $\kappa$.

Every change has denominator dividing $Q$. For integer frequency
$h$, let

```math
f_n(h)=\mathbb E e\big(h(Y_n-\mathbb E Y_n)\big),\qquad
                         e(t)=\exp(2\pi i t).
```

One has

```math
|f_n(h)|\le\exp(-c_\kappa\rho\|h/n\|^2).           \tag{7}
```

Indeed the loss in squared magnitude from one is a sum of
$4p_i p_j\sin^2(\pi h(y_i-y_j))$ over pairs of distinct options
with probabilities $p_i,p_j$ and costs $y_i,y_j$. Pair each
action with the no-action option of probability at least $1/2$.
For the two actions the sum of the squares of the two distances to
integers is at least half the squared distance for their difference
$h/n$, by the triangle inequality. For the one-action case the
claim follows directly. This proof also covers coincident costs
by keeping the options labeled.

### Detecting equality

Put $Y=\sum_n(Y_n-\mathbb E Y_n)$. Then $QY$ is integral by
(5). The following details check the change of parameters in
the dense grid.
Use orthogonality as in [the central proof](grid.md#detecting-the-target-modulo-one)
with product $\prod_n f_n(h)$.

* For $|h|\le N^{3/5}$, Taylor expansion and centering give total
  argument $O(N(|h|/N)^3)=o(1)$, so the real part is nonnegative,
  with contribution one at zero. Through $|h|\le N/20$ the
  remaining magnitudes sum to $O(N\exp(-c N^{1/5-\sigma}))$
  by (6) and (7).
* For larger centered frequencies take $K=N\exp(-V)$ and use
  threshold $B_0=N^{2v+2\sigma}$ for the number of multiples
  of a highest power having absolute centered residue at least
  $K/2$. Each power below the threshold is good. If $s$ powers
  are bad, there are at least $sB_0/\log_2 N$ such centers.
  Each pays a distance at least $K/(2N)$, giving a bound
  $\exp(-c s N^\sigma/L)\le N^{-10s}$ by (7).
* For each good $q$, $X=N/q\ge\exp(3V)$ and
  $B_0/X\le N^{-v+2\sigma}=o(1)$. Consequently the proof of
  a common multiple applies.
  Specifically take $Y_1=\exp(V/D)$ and $H_1=Y_1^\epsilon$
  for a sufficiently large constant $D$ and then a small
  $\epsilon>0$ depending on $\kappa$. The loss from integers
  whose $Y_1$-smooth part exceeds $\exp(V/2)$ is $O(X/D)$,
  the loss from no prime in $[H_1,Y_1]$ is $O(\epsilon X)$,
  and the sum of reciprocals of the remaining rough parts in
  $[.1 X\exp(-V/2),X]$ is $O(D)$ by that proof. The band
  $L^2<r\le H_1^{1/100}$ of primes now has reciprocal sum
  tending to infinity, so it forces agreement of the nearby
  multiples exactly as there.
* The [frequency count](grid.md#counting-frequencies) now excludes
  $s=0$ in this range, and charges at most $2N^{1+2s}$
  frequencies for $s\ge1$. Thus $\Pr(Y\in\mathbb Z)\ge1/(2Q)$.
  Finally the bounded variable estimate gives
  $\Pr(|Y|\ge1)\le 2\exp(-c'N)$ since there are at most $N$
  independent changes of range at most $60/N$.
  As $\log Q=O(U)=o(N)$, there is positive probability of $Y=0$.

The changes therefore realize exact mass one. This proves the local
statement. No assumption of independence is made between two
neighboring occupation bits of a single action.

## Applying both adjustments

Choose $C_*>4(C_2+1)$. If $H\ge1.02$, first use the increasing
sequence from $S_{\min}$ to $S_{\max}$ to take a mass within
$10/N$ of $1-C_*/(2L)$. After (2), the resulting list has mass
below one by $\asymp 1/L$. The total mass of holes is at least
$.019$ for large $N$ by integral comparison. As each site costs
at most $10/N$, there are at least $.001N$ holes.
If $H<1.02$, use the target $1+C_*/(2L)$ instead. After (2)
the excess is $\asymp 1/L$. The mass of all holes is at most
$.021$, so there are at most $.021N$ holes. At most three sites
per hole and two boundary sites are lost from the test for a
center with both neighbors selected, leaving more than $.001N$
such centers.

In both cases defects at this point form a subset of $\mathcal D$,
whose size is at most $|H_*|=O(N\ell/L)$. The local statement
with $c=.001$ applies and proves (1). This argument works even
when many of the mandatory holes are odd and many are even.
It charges the actual loss in the path optimum.

## The size of the remaining error

Use the smaller entropy sets with
$\xi=1/T_0=H_0(\ell)/(L\ell)$. In (1) we may replace $C_*/L$
by $C_*\xi$, after changing the constant. Indeed the pool of
at most $x$ eligible indices in a dilated row is replaced by the
$O(L)$ indices given by that argument. Losses are still charged
on the larger window, with the same allowance and fallback.
The cost of all these smaller pools and their neighbors is

```math
O(L\pi(N/K_+))=O(N/T_0).
```

All the other costs in (2) are $o(N/T_0)$, and the local correction
works because $N^{-\sigma}=o(\xi)$.

Moreover, every resulting list keeps the prescribed choices on
all prime rows with $k_q<K_+$. Indeed every such prime exceeds
$U=N^{1-3v}+O(1)$ eventually. Every center or neighbor changed
after (2) divides $D_*$, whose prime powers are at most $U$,
since directed steps only add powers at most $N^{1-.001}$.
The same conclusion holds for all retained sites carrying a power
above $U$. Other retained sites need not be preserved.

By the necessary loss, every exact list
with no defects has a pattern satisfying

```math
r_-\le1,\qquad r_+\ge1+c_*\xi
```

for an absolute $c_*>0$. We do not know that $c_*$ reaches
the sufficient $C_*$, or that the lower extremum automatically
has the required slack. The two estimates on the upper extremum
agree in order for this choice of rows.

### How this restricts a first failure

Use $N=M$ or a common $N$ with $.99N+2\le M\le N$.
Every putative exact candidate has $1-O(1/N)\le\log(M/m) \le2+O(1/N)$. For the lower bound compare with all terms.
For the upper bound take one term per disjoint consecutive pair
and use the lower of its two reciprocals. Integral comparison then
gives the assertion, first giving $m\gg M$ by the same pairing
or [the finite span bound](../lean/Span.lean). Thus the longer and
shortened intervals fit the range of this note for large $N$.

If $M$ is outside the retained rows and is a **first** failure,
apply (1) with the improved error on the shortened interval.
Writing the extrema for the inherited pattern there gives

```math
1-1/M\in[r_-,r_+],\qquad
      r_->1-C_*\xi\quad\text{or}\quad r_+<1+C_*\xi.                \tag{8}
```

In the second case $r_+\ge1+c_*\xi-1/M$ after reducing $c_*$.
Indeed the necessary loss counts holes outside the retained rows
on the original interval, none of which can be an omitted terminal
$M$. At most one such hole is lost in the trim. Thus a first
failure here would have to be near a true extremum, with the
upper extremum restricted to an interval of order $\xi$.

Only a sparse set of positions is specified. More precisely

```math
r_+=H+O(\ell/L),\qquad r_-=H/2+O(\ell/L)
```

uniformly. For the latter estimate the free runs in the first section
alternate, with error $O(1/N)$ per run, and there are
$O(1+|H_*|)$ protected sites and runs. In particular the two
alternatives of (8) cannot both occur for large $N$.
