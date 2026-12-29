# The hypotheses occur at arbitrarily large sizes

[Two distant rows](README.md) · [Proof](Proof.md) · [Scale](Scale.md) · [Exact example](Control.md)

**Paper proof, 29 December 2026.** For every prime $K\ge18013$ there
are candidate endpoints $A,M$ in the central span, ruled out by the
[checked maximum theorem](../lean/Sites.lean). The direct bound on the sum of
a row's weights is insufficient on both rows, and the two primes have
no small near equality of the kind used in the earlier
[separation test](../new-ranges/Contacts.md). The auxiliary congruence
uses neither a small actual distance nor a shared neighbour.

This proves the existence of pairs of integers to which the theorem
applies. It does not assert that any such pair passes two complete
individual row tests with the prescribed sites. The new theorem itself
prevents that. The argument supplies no guarantee that any given
maximum has to use one of these pairs.

## A prime count proved here

For any integer $x\ge16384$ the primes in $(x/2,x]$ have product
exceeding $2^{x/5}$. Consequently there are more than
$x/(5\log_2 x)$ of them.

First, the product of primes through an integer $s$ is at most
$4^s$. Induct from $s=1$. For $s=2m$ the primes above $m$
divide the central binomial coefficient, at most $4^m$. For
$s=2m+1$ use the primes above $m+1$. They divide
$\binom{2m+1}m\le 2^{2m}$ since there are two equal central
terms. Multiply by the inductive bound through $m$ or $m+1$.

Put $y=2\lfloor x/2\rfloor$. The central binomial coefficient at $y$
is at least $2^y/(y+1)$. Each prime contributes a power at most $y$,
since at each power $d$ of that prime the factorial quotient contributes
$\lfloor y/d\rfloor-2\lfloor (y/2)/d\rfloor\in\{0,1\}$ to its exponent.
Thus primes at most $\sqrt y$ contribute at most $y^{\sqrt y}$.
Larger primes have exponent at most one. Those in $(y/3,y/2]$
have exponent zero. The product through $y/3$ is at most $4^{y/3}$.
The primes in $(y/2,y]$ therefore contribute a product with binary
logarithm at least
$$
  y/3-\sqrt y\log_2 y-\log_2(y+1)>x/5.
$$
Indeed $(\log_2 y)/\sqrt y\le14/128$ and
$\log_2(y+1)/y<1/1000$, by monotonicity for $y\ge16384$.
Also $x\le y+1$. Each integer in $(y/2,y]$ exceeds $x/2$.
This proves the stated count.

## A family of distant endpoint pairs

Let $D=\operatorname{lcm}(1,\ldots,K)$ and $n=\lfloor D/K^2\rfloor$.
Each prime power in the central binomial coefficient at $K-1$ is at
most $K-1$ by the argument above. Thus that coefficient divides $D$.
In particular
$$
  D\ge2^{K-1}/K,\qquad n\ge 2^{K-2}/K^3>K^{500}.
$$
The last strict inequality holds at 18013 and increases thereafter
by comparing $K-2$ and $503\log_2 K$. Also $D\le K^K$, so
$\log_2(2n)<K^2$.

Take any 20 primes strictly between $K/2$ and $K$, available by
the preceding count. Write $G$ for their product, $H=K^3$. Then
$$
   4H^6 < (K/2)^{20}<G<K^{20}<n.
$$
The primes in $(n,2n]$ number more than $n/(3K^2)$. Partition
this interval into $4K$ equal half-open intervals and also by residue
modulo $G$. A single class contains more than $n/(12K^{23})$
primes. Let $q$ be its smallest prime.

Put $B=\lfloor(2nK)^{1/6}\rfloor$. For each $1\le i,j\le B$
at most $2B+1$ integers $p$ satisfy $|ip-jq|\le B$.
Hence there are at most $3B^3$ such exceptional integers in total.
Since $n>K^{500}$,
$$
  n/(12K^{23})>1+3(2nK)^{1/2}.
$$
We can take a prime $p>q$ in the same class avoiding all these
exceptions. In particular
$$
 p\equiv q\pmod G,\qquad 1<p/q<1+1/(4K),\qquad
 |ip-jq|>B\quad(1\le i,j\le B).
$$

Take $M=Kq$ and $A=\lfloor K/3\rfloor p$. Then
$0.332<A/M<0.334$. The span has natural logarithm between
1.05 and 1.91. These endpoints are far apart and the full interval
can hold mass one, by comparison with the integral of $1/x$.
The two row lengths through $M$ are $K-1$ and $K$, respectively.
With $C=\sum_{j=1}^K D/j$, both $C/p,C/q<K^3$ since $p,q>D/K^2$.
The prime $K$ occurs exactly once in $D$. All hypotheses of
[G25.maximum](../lean/Sites.lean) hold. An exact list with maximum $M$
must omit every multiple of $p$. It cannot start at $A$.

To check the elementary comparison, the smallest common denominators
for the actual cofactor intervals are $D/K$ for $p$ and $D$
for $q$. Indeed both intervals start below half their own upper
limit. For every smaller index the first multiple reaching the lower
limit is still in the interval. The two sums of available weights
are at least $D/(2K)$ and $D/2$. Both exceed $2n$, so comparison
of the full available weight with the row prime cannot exclude either
one. Other individual tests might.

## An explicit location in the open part of the G24 assembly

For the prime $K=18013$, the [integer audit](../evidence/g25/audit.txt) recomputes
$D$ by two methods, checks the 20 primes, all size comparisons and
the bit lengths
$$
  2^{25989}\le Kn < M\le 2Kn<2^{25991}.
$$
This lies strictly beyond the detached interval of the
[G24 join](../lean/Remainder.lean), below its upper threshold.
Writing $h$ for the number of binary digits of $M$, both row
lengths are at most $\lfloor7h/10\rfloor$. The maximum size of a
dilation coefficient in G24, $\lfloor7h/10\rfloor 2^{\lfloor h/20\rfloor}$,
is less than $B$ here. The choice of $p$ excluded all such near
equalities at once.

The arithmetic checks for this application are finite. The existence of
the primes $p,q$ with the displayed properties uses the counting proof
above. No prime tuples conjecture, distribution in arithmetic progressions
or assumption on untested sites is used. No complete interval of maxima
is eliminated by this application.
