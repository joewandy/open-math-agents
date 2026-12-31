# A sparse system of prime conditions for the original gap problem

This is a proposed **paper** reduction. It includes a descent for
possible maxima outside a narrow range of cofactors, with a separate
exceptional set. It does not exclude every maximum. The proof is
asymptotic with no effective onset. In particular it is not a verified
extension of the finite prefix.

The first input is the simpler .58 version of [the one-prime
criterion](averaged.md) with [the adaptive construction](adaptive.md).
We do not need the later improvements to its exponent. The local inputs
are [the central grid](grid.md) and [two inverse-sum estimates](local.md).
To obtain a **constant ratio** between the final thresholds we also
use the entropy estimates.
A version without those estimates is given below. Except where a link
identifies a finite check, the analytic steps require independent review.

## Statement

Fix $A>0$. Write $N$ for a sufficiently large integer,
$L=\log N,\ \ell=\log L,\ \tau=L^{-1/20}$ and

```math
\begin{split}
 c_0(u)&=\log\#\left\{\sum_{i\in S}1/i:S\subseteq[1,u]\cap\mathbb N_{>0}\right\},
       &H_0(v)&=\int_1^v c_0(u)u^{-2}\,du,\\
 T_0&=L\ell/H_0(\ell),
       &K_-&=\lfloor T_0/2\rfloor,\qquad K_+=20\lceil5T_0\rceil .
 \end{split}
```

For a prime $q$ write $K_q=N/q,\ k_q=\lfloor K_q\rfloor$.
There is one system of rows of integers up to $N$, chosen **before**
either endpoint or the proposed list. It consists of

1. the multiples of each prime $q$ with $k_q<K_+$,
2. additional rows of total size $O_A(N/L^A)$.

Rows are disjoint, with one underlying prime per row. The additional
rows comprise some further prime rows and all sites carrying a proper
prime power above $N^{.58}$, grouped by prime base. Write $H$
for their union **including** the first category. The total size
is $O(N\ell/L)$ when $A\ge2$. We may always increase $A$.

For every interval

```math
.99N\le b\le N,\qquad
       1+\tau\le\log(b/m)\le2-\tau,\qquad I=[m,b]\cap\mathbb Z,       \tag{1}
```

let $P=\operatorname{lcm}(1,\ldots,\lfloor N^{.58}\rfloor)$.
In each retained row $R$ choose a subset $C_R\subseteq I\cap R$
satisfying

```math
\sum_{n\in C_R} P/n\in\mathbb Z .            \tag{2}
```

At a prime row this just says $\sum_{qj\in C_R} j^{-1}=0\bmod q$.
At a proper-power row it is a congruence at the corresponding prime
power. It can be checked by clearing just the denominators in that row.
If either endpoint lies in $H$, it must be chosen.

**Exact criterion.** A set of distinct integers in $I$ containing both
endpoints, of reciprocal sum one and with every gap at most two, exists
if and only if choices in (2) cover at least one endpoint of every
consecutive pair of integers in $H\cap I$. Different contacts at the
same row must use the same choice.

**Stronger cost statement.** For a list $S$ with these endpoints write
$g(S)=\sum_i(s_{i+1}-s_i-2)_+$, the number of consecutive pairs of
omitted integers. The minimum of $g$ among lists of mass one equals
the minimum number of uncovered contacts under (2) and the endpoint
conditions. An infeasible minimization has value $+\infty$.
For a prescribed pair of endpoints this records all losses, even when
the answer is positive.

## What this implies for induction

There is a predetermined set $E\subseteq[1,N]$ of size $O_A(N/L^A)$
such that, for $.99N+2\le M\le N$, **any** candidate of mass one
with no gap over two and minimum $m$ satisfying

```math
1+2\tau\le\log(M/m)\le2-\tau                   \tag{3}
```

can be shortened to its penultimate endpoint, unless

```math
M\in E\quad\text{or}\quad
          M=qj,\quad q\text{ prime},\quad K_-< k_q < K_+.            \tag{4}
```

Here $j$ need not equal $k_q$. The larger alternative in (4)
covers $O(N/L)$ sites in total, by the prime reciprocal estimate
over a band of bounded ratio. At $N=M$ the cofactor $j$ equals
$k_q$. A bound on the size of $E$ over a whole band must not be
used to assert that its own endpoint avoids it.

Indeed, the small-cofactor exclusion
gives at most $N^{.51}$ affected starts in its pair formulation.
For the sites themselves its proof applies verbatim. There are
$N^{1/2+o(1)}$ possible positive numerators for all subsets up to
$K_-$, each having $O(K_-/L)$ prime divisors of the relevant size,
each with at most $K_-$ multiples. Thus at most $N^{.51}$ sites
with $k_q\le K_-$ can ever occur. Put these and all additional rows
into $E$. A candidate outside (4) ends at $M\notin H$. Remove that
term, leave all the rows unchanged and use the exact criterion on
the shorter interval. Its upper endpoint is $M-1$ or $M-2$ and
(1) follows from (3). This proves descent while keeping the minimum.
Neither the old occupation of ordinary positions nor the same choice
of a new list at every step is required.

For a first failure the remaining row of $M$ must also be involved
in a contact **below** $M$ which is lost on removing that row, by
the component argument with the same four trims.
One row by itself, with no such contact, cannot account for a
first failure.

## The strategy for keeping few rows

Initially every site not dividing $P$ has just one residual prime
since $2\cdot.58>1$. Our aim is to clear the rows we will not
retain. Start those rows with all their positions selected. We can
omit a set of positions in each row if the omitted cofactor inverses
give the required residue. The omissions must avoid the retained
rows and avoid one another. All supply tests below use only $N$.

Proper powers above $N^{.58}$ cost

```math
\sum_{p^a>N^{.58},\ a\ge2}N/p^a=O(N^{.71})
```

by dyadic summation of their elementary counting bound. Retain all
these sites. They are disjoint from the prime rows $q>N^{.58}$.
Any collection of $V$ sites can affect at most $2V$ neighboring
sites. We use this when discarding rows next to a very small set.

We first record two counting estimates. In both, $A$ and any
other exponents on the logarithms can be taken as large fixed
constants, independently of $N$.

## A bound for rows that touch too many short rows

Fix $C,D>0$ and use $K\le K_q<1.1K,\ K\le L^D$.
Count the distinct $j\le K_q$ for which

```math
qj+\sigma=h r,\qquad \sigma=\pm1,\quad 1\le h\le B,\quad
       r>N/L^{C+1}\text{ prime},\qquad B\le L^C.                    \tag{5}
```

The following estimate is sufficient. For $s\ge2t$ and a positive
integer $t\le C_1\ell/\log\ell$, the weight $\sum K_q$ of the
prime rows with at least $s$ such indices is at most

```math
\ll N\frac{C_2 t\log\ell}{L}
       \left(\frac{C_2 t\log\ell\,(K\log(2B)+B)}{s L}\right)^t
       +N^{1/2}.                                                  \tag{6}
```

Constants may depend on $C,D,C_1$. The threshold $B$ can be
rounded down. Only large $N$ is considered.

### Counting the patterns and the prime conditions

Each row being counted gives at least $(s/2)^t$ ordered choices
of distinct indices and compatible signs and cofactors. Fix signs,
$h_1,\ldots,h_t$ and a class $a\bmod F,\ F=\operatorname{lcm}(h_1,\ldots,h_t)$
for $q$. Only unit classes contribute. For each $i$, the congruence
$aj_i=-\sigma_i\bmod h_i$ gives at most $1.1K/h_i+1$ choices for
$j_i$. Writing $q=Fv+a$ gives the $t+1$ expressions

```math
Fv+a,\qquad ((Fv+a)j_i+\sigma_i)/h_i
```

which are integral linear forms. Outside the primes dividing

```math
F\prod_i j_i\prod_{i<j}|j_i\sigma_j-j_j\sigma_i|,
```

each has one root and the roots are distinct. The product is nonzero
by distinctness of the positive indices. Its logarithm is
$O_{C,D}((t+1)^2\ell)$.

For these forms we justify an upper sieve bound

```math
O\left(\frac{N}{KF}
        \left(\frac{C_3(t+1)\log\ell}{L}\right)^{t+1}
                    +N^{.3}\right).                              \tag{7}
```

Let $a_*=t+1,\ \Delta=N^{.05},\ z=\Delta^{1/(C_4 a_*)}$
for a sufficiently large absolute $C_4$. Use the primes up to $z$
outside the displayed product and above $2a_*$. All the required
prime values exceed $z$. For clarity the increasing number of
forms can be handled by the same squared weights as in
the fixed-form upper sieve.
The density at a sieving prime is $a_*/p$. For the squarefree
products $d\le\Delta$ of these primes put

```math
g(d)=\prod_{p\mid d}\frac{a_*}{p-a_*},\qquad G=\sum_d g(d).
```

The upper bound is length divided by $G$, plus a rounding error
bounded by $\sum_{d,e\le\Delta}(a_*)^{\omega([d,e])}$.
Indeed the optimal coefficients obey

```math
G|\lambda_d|=
 \prod_{p\mid d}(1-a_*/p)^{-1}
       \sum_{\substack{b\le\Delta/d\\(b,d)=1}}g(b)\le G
```

by expanding the product as $\sum_{h\mid d}g(h)$ and using
$hb\le\Delta,\ (hb,d)=h$. Since every sieving prime exceeds
$a_*$, the error is $O(\Delta^4)$.

In the full Euler product for $G$ before truncation the mean of
$\log d$ under normalized weights is
$\sum_p a_*\log p/p\le a_*(\log z+O(1))$. Thus at least half
of the weight survives $d\le\Delta$ for large $C_4$.
Consequently the main factor $1/G$ is at most twice the product
of $1-a_*/p$ over the sieving primes. Bound each factor by
$(1-1/p)^{a_*}$. The product of $(1-1/p)^{-1}$ over discarded
primes is $O_{C,D,C_1}(\log\ell)$. Indeed the log of the product
of the exceptional primes is $O_{C,D,C_1}(\ell^3)$ even after
including primes through $2a_*$. For those up to $\ell^5$
use the prime reciprocal estimate. Beyond this threshold their
reciprocal sum is $o(1)$ by the count from the product. This
proves (7), since $\log z\asymp L/a_*$ and the interval for $v$
has length $O(N/(KF))$.

Summing over at most $F$ residue classes cancels the $1/F$ in
the main term. The sum of $1.1K/h+1$ for $h\le B$ is
$O(K\log(2B)+B)$. The signs and other fixed factors per form can
be absorbed in $C_2$. Since $\log F=O_C(t\ell)$, summing all
rounding errors costs $N^{.3+o(1)}$. Divide by the lower bound
on the number of choices and multiply by $1.1K$ to obtain (6).

### Three uses of (6)

* For $L\le K\le L^D$, allow all neighboring prime sites with
  $h\le L^C$, **provided $L^C\le K$**. Then rows with at least
  $K/\ell^2$ such indices have weight $O_A(N/L^A)$, summed over
  all blocks, by choosing a sufficiently large fixed $t$.
* We also use this conclusion for $K<L^C$, with $B=L^C$.
  In the fixed-$t$ estimate replace the summation over residue
  classes by summing over all the $j_i$'s first. For fixed
  $j_i,\sigma_i,h_i$ there is at most one class modulo $F$.
  Indeed each congruence either has no solution or fixes the class
  modulo its $h_i$, since $(j_i,h_i)=1$ is necessary. Now

```math
\sum_{h_1,\ldots,h_t\le L^C}\frac{1}{[h_1,\ldots,h_t]}
      \le\sum_{F\le L^{Ct}}\frac{d(F)^t}{F}=L^{o(1)}
```

  using the divisor bound for fixed $t,C$. The $O(K)^t$
  possibilities for the indices cost just $O(\ell^{2t})$ after
  division by the number of patterns. This again gives
  $N L^{-t-1+o(1)}+N^{1/2}$ per block. It works as well with
  the threshold $c K/\ell^2$ for any fixed $c>0$.
* When $K\le 2L\ell^2,\ B\le2L\ell^2$ take $s=\ell^{12}/4$
  and $t=\lceil(A+3)\ell/\log\ell\rceil$ in (6).
  The expression in parentheses is $O_A(\ell^{-8})$.
  There are $O(\ell)$ blocks. The bound $O_A(N/L^A)$
  follows again, now with a much smaller threshold on the number
  of contacts. This is the only use of growing dimension.

## A supply of sites whose right neighbors lie outside all prime rows

Take the fixed central interval $J=[N/2,3N/4]$. For
$N^{.58}<q$ with $K_q\ge L^C,\ C\ge200$, except for rows
of total weight $O(N/L^C+N^{.98}L)$, there are at least
$.008K_q$ sites $n=qj\in J$ with

```math
p\nmid n+1\qquad(p>N^{.58}\text{ prime}).   \tag{8}
```

We do not require (8) for both neighbors.

Use a block $K\le K_q<1.1K$ and $J_K=(.56K,.74K]\cap\mathbb Z$.
For each prime $u$ between $N^{.43}$ and $N^{.49}$, count
$j\in J_K$ with $tj=-1\bmod u$, as a function of an integer $t$.
Its values are zero or one since $u>K$, and the mean over one
period is $|J_K|/u$. Subtract this mean and sum over $u$ to
obtain $F(t)$. The nonconstant frequencies for different $u$
are disjoint and have denominators at most $N^{.49}$. The sum
of squared coefficients is at most $\sum_u |J_K|/u\ll K$ by
Parseval. By [the elementary large sieve estimate](averaged.md#from-complete-moments-to-a-short-interval-of-rows),

```math
\sum_{t\le N/K,\ t\ge1}|F(t)|^2
                    \ll (N/K+N^{.98})K.
```

Consequently at total weight cost $O(N/K+N^{.98})$ per block,
we may require $|F(q)|\le.002K$.
The main term is $(.18\log(49/43)+o(1))K>.023K$.
An index has at most two marked primes, and any one excludes a
prime above $N^{.58}$ at this neighbor by the size of their
product. We have at least $.010K>.008K_q$ distinct sites satisfying
(8). Sum over geometric blocks starting at $L^C$.

## Which long rows must be retained?

We give the proof for every fixed $A$, with slack in that exponent.
Choose $C>A+210$. Call the prime rows with $K_q\ge L^C$ long,
still restricting to $q>N^{.58}$. In each such row we test the
sites $n=qj\in J$ for which $j$ has a prime factor above
$K_q^{.01}$. At most $.003 K_q$ sites in this row in $J$
fail this test. In fact summing
$\sum_{p^v\mid j,\ p\le K_q^{.01}}\log p$ over the interval of
indices gives at most

```math
\tfrac14 K_q(.01\log K_q+O(1))+O(K_q^{.01}\log K_q).
```

Use the prime log estimate and geometric tails. A failing index
contributes $\log j\ge\log K_q-O(1)$.

Start with **all** shorter prime rows $K_r<L^C$ and all proper
power sites as positions to avoid. Repeatedly add a long row to the
retained set if fewer than $.001 K_q$ tested sites have both
neighbors outside the current set to avoid. Add all its positions
to that set. Use a fixed rule for ties. Never remove a long row
once added. Denote their final total weight by $W$.

Count runs of the added **long sites alone**, intersected with $J$.
By (8) the final number of runs is at least

```math
.008W-O(N/L^C+N^{.98}L).
```

Each site in (8) is the right end of its run, since its right
neighbor belongs to no prime row under consideration.

For the upper bound, when a row is added a site already adjacent to
a previously added long site in $J$ cannot create a new run.
The sites in one row are mutually nonconsecutive. The end effects
from the boundary of $J$ cost at most two over the whole process.
The untested and still available sites cost at most $.004W$.
The contacts with proper powers cost $O(N^{.71})$. It remains
to charge the contacts with the shorter prime rows.

For $L^C\le K_q\le L^D$, take any sufficiently large fixed $D>C$.
[The fixed-dimensional estimate above](#three-uses-of-6) with a suitably
increased saving exponent bounds these contacts by
$o(W)+O_A(N/L^{A+10})$. To see this, outside the exceptional rows
there are at most $K/\ell^2=o(K_q)$ indices per row touching such
a shorter prime row. Exceptional rows are charged in full.

For $K_q\ge L^D$, fix a sign and a cofactor $h\le L^C$.
The condition $qj+\sigma=hr$ makes $j$ run in one class modulo
$h$, with $r$ linear of slope $q$ in the progression variable.
The [one-dimensional upper sieve](grid.md#two-elementary-estimates)
bounds the number of indices giving a prime $r>N/L^C$ by
$O(K_q/(h\log(K_q/h)))$, with an absolute constant. Indeed there
is one excluded class modulo each prime through $(K_q/h)^{1/100}$
since $q>N^{.58}$, and the prime $r$ exceeds the sieving level.
Summing both signs and all $h$ costs at most
$O((C+1)/(D-C))K_q$. Choose $D$ large enough that this is
below $.001K_q$. Combining both run bounds gives

```math
W=O_A(N/L^{A+10}).                       \tag{9}
```

The order of choices matters. Fix $A$, then $C,D$, then the
moment orders in the preceding estimates, and finally take $N$
sufficiently large.

## Choosing the other rows

* Retain all prime rows with $k_q<K_+$. For now also protect **all**
  sites in the shorter rows $K_q<L^C$ from omissions in the long
  rows. This latter restriction does not require retaining those
  rows in the final criterion.
* For $L\ell^2\le K_q<L^C$ use even indices in
  $[.55k_q,.72k_q]$, strictly inside (1). Disallow a test index
  if either neighbor belongs to any shorter prime row
  $K_r<L^C$, a retained long row or a proper-power site.
  Retain the current row if more than $k_q/\log k_q$ test indices
  are disallowed. The total weight retained here is
  $O_A(N/L^{A+7})$. Indeed the fixed-dimensional estimate
  with a sufficiently large saving exponent handles the short
  prime neighbors. For the other two types use (9), the proper
  power estimate and the bound of two incidences per site. The
  conversion from incidences to weight costs $O_C(\ell)$ since
  $\log k_q\le C\ell$.
  On all remaining rows the [sharper local coverage result](local.md#sharper-coverage-with-fewer-deletions)
  with $\epsilon=1/2$ applies. We have
  $k_q/(\log k_q)^{3/2}>L$ eventually, and the deletion budget
  exceeds $k_q/\log k_q$.
* For $K_+\le k_q,\ K_q<L\ell^2$, first retain the exceptions of
  the entropy coverage statement.
  Their weight is $O(N L\ell^2\exp(-\ell^2))$. In a remaining row
  use its even indices in $(.378 k_q,.95 k_q]$. These sites
  lie in every interval (1), strictly away from its ends since
  $k_q\to\infty,\ m\le N/e$. Disallow those adjacent to any prime
  row with $K_r<L\ell^2$, any retained longer row or any proper
  power site. Retain the current row if more than
  $\lfloor\ell^{12}\rfloor$ of its eligible indices are disallowed.
  For neighbors with $K_r<L\ell^2$ use the growing-dimensional
  case of (6), since $h\le L\ell^2$. A threshold of
  $\ell^{12}/4$ suffices. For the other neighbors the preceding
  weight bounds suffice even after charging $O(L\ell^2)$ per site.
  This costs $O_A(N/L^A)$ in all. The other rows retain full
  residue coverage with the remaining even indices.

This describes a choice before any endpoint or pattern is specified.
In the last part, the entropy exceptions can be defined by actual
failure of the stated subset-sum coverage under the prescribed
deletions. All candidate choices are finite. No practical algorithm
at the sizes in question follows.

**Version without entropy.** Start instead by retaining all primes
with $K_q<L\ell^2$. Drop the third bullet. All remaining steps
use just the central grid and the local projection argument.
The cost outside this larger initial set is still $O_A(N/L^A)$.
The narrow constant-ratio restriction in (4) uses the entropy
argument and is not claimed for this version.

## Omitting sites on the remaining rows

On each long row that we did not retain there are still at least
$.001K_q$ candidate sites in $J$, all with a cofactor having
a prime factor above $K_q^{.01}$. No candidate is next to a
retained row or **any** shorter row with $K_r<L^C$. We can take
a fixed positive proportion in each such row at once so that no
two sites taken are consecutive integers. Indeed mark integers
independently with probability $1/2$. Keep a candidate only if
it is marked and its two neighbors are unmarked. In one class
modulo three containing at least a third of a given row's candidates
the decisions are independent and each probability is $1/8$.
The chance of fewer than half the expected number in the class
is $\exp(-\Omega(K_q))$. As $K_q\ge L^C$, a union bound over
at most $N$ rows suffices.

For clarity, the grid proof of residue coverage applies even to this
unstructured subcollection of cofactors. Set $k=k_q$. The cofactors
lie in $[.49k,k]$ and are units modulo $q$ since $q>k$.
Follow the [pruning and projection proof](local.md#proof-of-the-robust-claim)
with ambient size $k$. Discard cofactors having a prime power
above $k\exp(-3(\log k)^{9/10})$ or more than $5\log\log k$
prime factors with multiplicity, losing $o(k)$. Take
$\lfloor k/(\log k)^{1/20}\rfloor$ survivors and prune any prime
power $d$ of low reciprocal mass, i.e. with $dR(A_d)<(\log k)^{-1/8}$
in the current pool $A$. This costs total reciprocal mass

```math
O((\log k)^{-1/8}\log\log k)=o((\log k)^{-1/20}).
```

All [central grid hypotheses](grid.md#statement) now hold. Each
survivor is divisible by a prime greater than $k^{.01}$ with at
most $k^{.99}$ multiples. Thus for $Q'=\operatorname{lcm}(A)$

```math
\log Q'\gg k^{.01}(\log k)^{19/20}\gg L,\qquad
                     \frac{\log Q'}{L}\longrightarrow\infty .
```

The last assertion uses $C>210$. Since $Q'$ is coprime to $q$,
the central third of the numerator interval, containing more than
$q$ consecutive integers, supplies every inverse-sum residue mod $q$.

Take any choices in (2) meeting the endpoint requirement. Start with
exactly those sites on $H$, selecting everything else in $I$.
For each prime row outside $H$, omit a subset of its available
sites having cofactor inverse sum equal to that of the entire
row in $I$, modulo $q$. The supply just proved works for
the long rows, and the two shorter ranges were treated in the
preceding section. All short-row omissions are even since we used
even cofactors. They avoid the retained rows, and cannot be next
to a long-row omission. All omissions are strictly interior. The
only consecutive omissions in the resulting set $S$ are the
uncovered contacts on $H$.

For each omitted-from-consideration prime row the remaining inverse
sum is now zero modulo $q$. For its site $qj$, $j\mid P$ and
$q\nmid P$. Thus its contribution to $P R(S)$ is integral.
The same is true separately for every retained row by (2) and
every ordinary site by divisibility. This proves

```math
P R(S)\in\mathbb Z.                   \tag{10}
```

In the opposite direction, (10) forces (2) on every retained row
by coprimality of residual denominators between rows, regardless of
the ordinary occupations. This is the elementary separation used
in the component test.

## Restoring exact mass without a new pair of omissions

For cost zero the [adaptive proof](adaptive.md) and its .58 schedule
already take (10) to a list of mass one with the required endpoints.
Here is the modification for positive costs. Call two omitted
neighbors a defect. The construction above gives
$g(S)\le |H|=o(\tau N)$. In fact the following argument works
for any sequence of inputs with $g(S)=o(\tau N)$.

* In that proof put into $F_0$ at the outset every hole participating
  in a defect. There are at most $2g(S)$ such sites. Prune the
  remaining holes to get $E_0$, adding the losses to $F_0$.
  The surviving holes were isolated in the original list, so their
  distance to $F_0$ is at least two. The second pruning to get
  $E_1$ and all the reciprocal estimates are unchanged, with
  $o(\tau N)$ extra losses. In particular every original hole
  failing to divide $Q=\operatorname{lcm}(E_0\cup E_1)$ lies
  in $F_0$.
* A hole can always be filled. Thus in the [directed availability
  test](directed.md#choosing-the-corrections), a missing center
  still needs no assumption on its neighbors. A selected center
  can be omitted once any missing neighbors dividing the current
  denominator have been filled, provided none of its other neighbors
  is missing. The estimates for failure of this test only count
  divisibilities of sites and their neighbors, or the number of
  missing centers per row. None uses isolation of original holes.
  In particular the double counts in the transfer are counts of
  **prime powers on one site**. They do not require that the next
  site is selected. The .58 schedule still yields $P\mid D$.
* Start reversing with (10). Recorded centers are nonconsecutive.
  Each center is unchanged until its turn and originally selected
  neighbors of such centers stay selected. Each missing neighbor
  filled to support a new omission divides the smaller denominator
  of the step. Hence these fillings do not change the required
  modular correction. As in the directed proof no new defect is
  created. Defects left over can only be old ones.
* At the final denominator $Q$, fill every remaining hole
  dividing $Q$. The other holes belong to $F_0$ or are new
  omissions at sampled directed sites. Both sets are at distance
  at least two from the sampled central reserve $B$.
  There are $o(\tau N)$ such holes in all, with no need for
  separation inside $F_0$. The [coarse and central
  deletions](adaptive.md#restoring-the-exact-target) work with the
  same estimates. The coarse sites are even, and avoid the remaining
  holes and $B$ by distance at least two. The reserve itself
  is separated. Neither step creates any defect.

The resulting list has the prescribed endpoints and exact mass one.
Every defect in it was a defect in $S$. Applying this to a minimizing
choice in (2) proves one inequality for the cost statement. Conversely
an exact list satisfies (10), and every contact uncovered by its
restriction to $H$ already counts towards its cost. This also proves
the reverse inequality and handles infeasibility. The final occupations
need not agree with the retained choices. Only the defect set is
monotone.

## Finite interfaces checked in Lean

Defects.lean allows an arbitrary set of sites
$H$ closed under the residual prime relation. It identifies the
defects of the initially filled list with the missed contacts, and
derives the necessary grid condition on $H$ from an exact sum.
The two analytic supplies in `Lifts` are the preparation of (10)
without a new defect, and exact adjustment for an on-grid word
with at most $|H|$ defects, again without adding any defect.
Under these supplies, `allowed_iff` proves equivalence for **any
specified set of allowed defects**. The theorem `cost_iff` gives
the same answer at every upper bound on the number of defects.
Finally `terminal_outside` takes the largest term outside $H$
to the penultimate endpoint with exact mass and the required gaps,
given the supplies on the possible shorter intervals. The largest
term need not divide $P$. See the kernel replay.
The supplies themselves are paper arguments.

Closer span bounds, [the mass range of the actual
pattern](optimal.md) and smaller cofactor sets
refine the accuracy needed near the ends of the span.
