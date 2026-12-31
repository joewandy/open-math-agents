# One large prime constraint per site suffices in the interior

This is a proposed paper argument for a reduction of Erdős 287. It
depends on the common denominator, its small power
extension and the [directed argument](directed.md).
It has no numerical onset. Only separately identified finite steps are
Lean checked. The statement about large scales is subject to review.

## Statement

Let $N$ be a sufficiently large integer, $L=\log N$,
$\tau=L^{-1/2000}$, and

```math
I=[m,b]\cap\mathbb Z,\qquad .99N\le b\le N,\quad
               1+\tau\le\log(b/m)\le2-\tau,\qquad
 P=\operatorname{lcm}(1,\ldots,\lfloor N^{.58}\rfloor).
```

A word in $I$ includes both endpoints, with every gap at most two.
Write $R(A)=\sum_{n\in A}1/n$. Then

```math
\exists\text{ word }A\text{ in }I,\ R(A)=1
 \quad\Longleftrightarrow\quad
 \exists\text{ word }S\text{ in }I,\ P R(S)\in\mathbb Z.              \tag{1}
```

The two words may differ even at sites that do not divide $P$.

The sufficient condition in (1) involves just one row per prime. A
site $n$ not dividing $P$ has a **unique** full prime power
$p^a\parallel n$ above $N^{.58}$, since two such powers have
product larger than $N$. Assign it to that prime. For each row
choose any subset for which the sum of $P/n$ is integral. Choose the
subsets jointly so as to cover both endpoints if needed and at least
one member of every consecutive pair of assigned sites. All unassigned
sites can be taken initially. These requirements are equivalent to the
right side of (1) by coprimality of the residual denominators across
rows. In particular only **adjacencies** couple the different rows.
No assumption about a prescribed prime pair or about Peng is used.

A first failure in the narrower range
$1+2\tau\le\log(N/m)\le2-\tau$ must itself have a full prime power
above $N^{.58}$. Otherwise delete $N$, take the old penultimate
term for $b$ and apply (1) to the resulting word. Its mass times
$P$ is the integer $P-P/N$. Both interval requirements hold
because $b=N-1$ or $N-2$. The same conclusion holds if $N$
divides the lcm of $P$ and the original denominator,
by the proof below.

This leaves a specific obstruction to induction. A large residual power
can tie the maximum to earlier sites that are needed for the adjacency
constraints. The reduction gives no universal way to dispense with
this last row. It also leaves the two extreme ranges of spans open.

## How to repair the mass

Use the sampling, resolution and reverse steps in
[the directed argument](directed.md#choosing-the-corrections) with
the following inputs. Use $S$ as the original list on $I$, with
no requirement on its mass at this stage. Take the original common
denominator $Q_+$ at $T=N$ as the initial $D$. Keep the same
middle intervals $N/2<n\le3N/4$, all interior to $I$. Sample
simultaneously for the finitely many extra sets specified below.
Use $\alpha=.667,\ \delta=.01,\ \beta=.4999$ in that argument.

All the tests for resolving powers depend only on the bits of $S$.
We prove that the final $D$ is divisible by $P$. It also contains
the starting $Q_+$. Consequently $D(R(S)-1)$ is integral under the
right side of (1). Begin the reverse steps with **all of** $S$
instead of removing its maximum. They restore integrality after
multiplying the excess by $Q_+$, preserving endpoints and the gap
bound. The uniform lifting criterion gives a word of mass one with
these endpoints. The other direction in (1) is immediate.

We next give the estimate for the extra sets, followed by the proof
that no small power remains unresolved.

## Averaging the two divisibility conditions

A row has index $q=p^a$, with length parameter $K_q=N/q$.
Fix constants $0<y<x\le .22,\ y\le .105$, an integer $r\ge1$
and a real $w$ with

```math
1-rx<w,\qquad 4ry-(r-1)x<w,\qquad 1/2+y<w.                     \tag{2}
```

For all rows with $K_q\ge N^x$, except for rows of total weight
$\sum K_q=o(N^w)$, there are $\gg K_q$ different sites

```math
n=qj,\quad K_q/2<j\le3K_q/4,\quad p\nmid j,\quad
       \text{all prime powers in }n-1,n+1\text{ are }\le N^{1-y}.  \tag{3}
```

All exponents are fixed as $N\to\infty$.

Choose $e>0$ sufficiently small in terms of the strict margins in
(2) and $x-y$. In particular $y+4e<x$, $2y+e<.22$ and
$4r(y+4e)-(r-1)x<w,\ (1+2y+e)/2<w$.
For $K_q\ge N^{2y+e}$ use [the direct two-neighbor
construction](directed.md#a-supply-of-centers-for-any-fixed-row)
with exponent $y/(2y+e)<1/2$. For the remaining rows discard proper
powers. In a block $K\le K_q<1.1K$ with
$N^x\le K\le N^{2y+e}$, there are $O(\sqrt{N/K})$ such powers,
of total weight $O(\sqrt{NK})$. The count follows by summing
$(N/K)^{1/i}$ for $2\le i\le\log_2(N/K)$. There are $O(\log N)$
blocks, starting at $N^x$, so (2) absorbs this loss. Now $q$
is prime, much larger than $K_q$.

In one block use $J=(.56K,.74K]\cap\mathbb Z$. This is inside the
required range of indices for every row in that block. Take two
disjoint sets of primes

```math
{\cal U}=(N^{y+e},N^{y+2e}]\cap\mathbb P,\qquad
 {\cal V}=(N^{y+3e},N^{y+4e}]\cap\mathbb P.
```

Both sums of prime reciprocals are bounded above and away from zero
by [the elementary prime estimates](grid.md#two-elementary-estimates).
Uniformly, $u,v=o(K)$ with a power saving, and $uv>K$.
For arbitrary integer $t$, let $A_{uv}(t)$ count $j\in J$ with

```math
tj=1\bmod u,\qquad tj=-1\bmod v .
```

The function is periodic of period $uv$, with values zero or one.
On uniform independent residues of $t$ modulo $u,v$, its mean
is $\mu_{uv}=\#\{j\in J:(j,uv)=1\}/(uv)$. Write $E_u$ for
conditional expectation given the residue at $u$, and likewise
$E_v$. Uniformly,

```math
0\le E_u A_{uv}, E_v A_{uv}\ll K/(uv).
```

Indeed at a nonzero residue modulo $u$ the indices are in one class,
and among them those divisible by $v$ are removed before dividing
the count by $v$. Thus
$E_u A_{uv}=|J|/(uv)+O(K/(uv^2)+1/v)$ there, with the corresponding
interchanged formula for $E_v$. At zero the relevant expectation is zero.

Put

```math
f_{uv}=A_{uv}-E_u A_{uv}-E_v A_{uv}+\mu_{uv},\qquad
                 F=\sum_{u,v} f_{uv}.
```

Each conditional expectation of $f_{uv}$ is zero. Also
$|f_{uv}|\ll1$ and its conditional mean absolute value is
$O(K/(uv))$ given either residue. At the primes $q$ retained
above all residues in question are nonzero. Hence

```math
\sum_{u,v} A_{uv}(q)
   =F(q)+|J|\left(\sum_u 1/u\right)\left(\sum_v 1/v\right)+o(K).
                                                                    \tag{4}
```

Here $\mu_{uv}=|J|/(uv)+O((K/u+K/v+1)/(uv))$, and all errors
are $o(K/(uv))$ uniformly.

### Complete moments

Take expectation over uniform $t$ modulo the product of all marking
primes, equivalently over independent residues by CRT. We claim

```math
\mathbb E |F|^{2r}\ll_r K^r.                \tag{5}
```

Expand the even power. Associate a bipartite multigraph with one edge
per factor, with vertices the distinct primes used, separated by their
two ranges. A vertex of degree one makes the expectation zero by
integrating over its residue. Thus at most $2r$ vertices occur.
There are only boundedly many incidence patterns in terms of $r$.

In each connected component with $s\ge2$ vertices retain a spanning
tree, bounding the other factors in absolute value by a constant.
Integrate one leaf at a time. Conditional on the neighboring vertex
the absolute mean is $O(K/(uv))$. Summing over prime labels for the
tree therefore costs at most

```math
O_r\left(K^{s-1}\prod_{i=1}^{s}
                  \sum_{z\in\mathcal P_i} z^{-d_i}\right),
```

where $d_i$ is the **tree** degree and $\mathcal P_i$ is the
respective range. Distinctness can be dropped in this upper bound.
Each sum is $O((\sqrt K)^{1-d_i})$ since every marking prime
exceeds $\sqrt K$ and its range has bounded reciprocal sum.
As $\sum d_i=2s-2$, the cost is $O_r(K^{s/2})$.
Multiplying over components proves (5).

### From complete moments to a short interval of rows

The function $F^r$ is a finite exponential sum
$\sum_\theta c_\theta \exp(2\pi i\theta t)$ with distinct frequencies
modulo one of denominator at most $H=N^{2r(y+4e)}$.
This follows by expanding products of $r$ periodic functions and
combining equal frequencies. By Parseval and (5),
$\sum|c_\theta|^2\ll_r K^r$. The frequencies are $H^{-2}$-separated
on the circle. Thus

```math
\sum_{1\le t\le N/K}|F(t)|^{2r}\ll_r(N/K+H^2)K^r .          \tag{6}
```

For completeness, the transpose conjugate of the exponential matrix
sends coefficients $b_j$ on $1\le j\le N/K$ to values of
$g(\theta)=\sum b_j\exp(-2\pi i j\theta)$.
On disjoint arcs of length $H^{-2}$ centered at the frequencies,
each squared absolute value is at most its mean on that arc plus
the integral of $|(|g|^2)'|$ on it. Cauchy and Parseval give a
sum at most $(H^2+4\pi N/K)\sum|b_j|^2$. Duality gives (6).

Except for $O_r((N/K+H^2)K^{-r})$ rows, (4) now gives
$\gg K$ markings. Indeed choose the threshold for $|F|$ at a
fixed small multiple of $K$. The exception weight in the block is

```math
\ll_r N K^{-r}+ N^{4r(y+4e)}K^{1-r}=o(N^w)
```

with a fixed power saving by (2), so summing over blocks is allowed.
A given $j$ can have only boundedly many markings since all the
marked primes exceed $N^y$ and $qj\pm1\le N$. Discard sites
where the square of a marked prime divides its neighbor. Per sign
the loss is $O(K/N^y+N^{y+4e})=o(K)$ by counting one residue
modulo each square. Each remaining marked prime is small enough
itself, and every other prime power in its neighbor divides a
cofactor below $N^{1-y}$. This proves (3).

## From exceptional weight to a bound for every unresolved row

Use the notation $\mathcal L$ for the powers still unresolved after
sampling and $M(B)=\sum_{q\in\mathcal L,K_q\ge B}K_q$.
In the following proof only finitely many sets (3) are needed per
row. All may be included simultaneously in the sampling requirements
**before** resolving any powers. For a step $y<x/2$ the direct CRT
argument with exponent $y/x$ suffices without (2).

Suppose $M(N^x)\ge N^w$. With (2) or the direct CRT alternative, the
[transfer estimate (8)](directed.md#transfer-for-other-sets-of-centers)
gives $M(N^y)\gg N^{(1-\alpha)y} M(N^x)$. In particular for any
$t<w+(1-\alpha)y$ we have $M(N^y)\ge N^t$ for large $N$.
All inequalities used to absorb implicit constants are strict.

If the least unresolved power $d$ obeys $d\le N^{.58}$, the
[first generation estimate (4)](directed.md#every-long-row-needs-many-obstructing-holes)
with $K=N/d\ge N^{.42}$ gives

```math
M(N^{.209940})\ge N^{.629930}.
```

Indeed $M(K^\beta)\gg K^{1+\beta}$ and both exponent comparisons
are strict for $\beta=.4999$. Each line below gives the **next**
pair of exponents and the moment parameter $r$ used to get there.
All exponents in the table are in millionths.

| $10^6 y$ | $10^6 t$ | $r$ |
|---:|---:|---:|
| 104950 | 664860 | 2 |
| 61200 | 685220 | 4 |
| 41270 | 698950 | 6 |
| 30840 | 709200 | 8 |
| 24630 | 717390 | 10 |
| 20560 | 724220 | 12 |
| 17670 | 730090 | 14 |
| 15510 | 735240 | 16 |
| 13840 | 739830 | 18 |
| 12980 | 744140 | 19 |
| 12350 | 748240 | 20 |
| 11810 | 752160 | 21 |
| 11730 | 756050 | 21 |

Take 65 further steps, each decreasing the first column by 1,
increasing the second by 3880 and using $r=21$. The result has
$t=1.008250>1$, impossible since $M(1)=o(N)$.
This proves that $P\mid D$, completing (1).

## A stronger exponent with a second inverse-sum proof

The bounded-rank argument for [signed inverse sums](directed.md#boundedly-many-directions-of-bias)
allows $\alpha=.501$. With that additional argument, **all occurrences
of $N^{.58}$ in the statement can be replaced by $N^{.61}$**.
Use $\delta=.008$. If $d\le N^{.61}$, the first generation estimate
now starts at $x=.194950,\ w=.584940$ since $K\ge N^{.39}$.
The first transition uses the direct CRT alternative. The remaining
ones use (2).

| $10^6 y$ | $10^6 t$ | $r$ |
|---:|---:|---:|
| 97440 | 633550 | CRT |
| 57830 | 662390 | 4 |
| 39610 | 682140 | 6 |
| 27720 | 695960 | 9 |
| 22080 | 706960 | 11 |
| 17720 | 715790 | 14 |
| 14660 | 723090 | 17 |
| 12950 | 729540 | 19 |
| 11730 | 735380 | 21 |
| 10760 | 740730 | 23 |
| 9950 | 745680 | 25 |
| 9530 | 750420 | 26 |
| 9210 | 755000 | 27 |
| 9170 | 759560 | 27 |

Take 56 more steps, each decreasing the first column by 1,
increasing the second by 4540 and using $r=27$. This gives
$t=1.013800$, again impossible.

Lean checks the seed comparisons and every
inequality for both schedules with exact integers. It proves the
contradiction from an abstract upper bound and growth implication.
