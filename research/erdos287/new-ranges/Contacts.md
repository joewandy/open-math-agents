# When two rows touch the same large factor

[Overview](../README.md) · [Row arithmetic](README.md) · [Four-prime audit](../evidence/g24/contact/chain_audit.txt)

## Exact statement

Let $2^{17000}\le M\le2^{34000}$ and choose **one** exponent $e$
equal to 1 or 2. Set
$$
 h=1+\lfloor\log_2 M\rfloor,\qquad
 k=\left\lfloor\frac{7h}{10e}\right\rfloor,\qquad
 W=2^{\lfloor h/(20e)\rfloor},\qquad B=kW.
$$
A row at $p^e$ consists of its positive multiples through $M$.
It is short if it has at most $k$ sites, equivalently
$M<(k+1)p^e$. It is occupied if a list contains any of the sites.

Suppose a set of distinct positive integers through $M$ sums reciprocally
to one and occupies two short rows based at **different** primes $p,q$.
The following restrictions hold.

1. For positive $i,j\le B$, $\left|p^e i-q^e j\right|>B$.
   In particular, any sites $x,y$ on the two rows have
   $|rx-sy|>B$ for **all** $1\le r,s\le W$.
2. No integer $d$ with $M<(W+1)d$ can have a multiple adjacent
   to one site of each row. Either orientation works at either contact.
   All four sites must lie in $[1,M]$. They need not be selected.
   The two multiples of $d$ can be different. The factor can be
   composite and its row can be empty.

For the second conclusion take $x=dm\pm1,\ y=dn\pm1$.
Then $|nx-my|\le m+n\le2W\le B$, contradicting the first.
[Applications.lean](../lean/Applications.lean) proves both implications.
[Result.lean](../lean/Result.lean) specialises to occupied endpoints. The
[expanded check](../lean/ContactInspect.lean) makes the floors explicit.

In particular, a counterexample cannot have its two short endpoint rows
blocked via a **common** large factor anywhere on the two rows. This
applies even before minimising width. Ordinary prime rows have
$k\ge\log M$, with the natural logarithm here. For either exponent
$ek\ge0.694h$ throughout this height range.
The estimate $\log 2<0.694$ follows from the exponential series through degree four.
The reach $W$ lies between $M^{1/(20e)}/2$ and
$(2M)^{1/(20e)}$. At the maximal allowed lengths, even the least
common multiple of the cofactors exceeds $2^{h/e}$ at every height.
A direct comparison of the full weight with the prime therefore cannot
exclude all such rows. Shorter rows can already be empty by size.

## Why the two prime tests interfere

[Active.lean](../lean/Active.lean) uses a necessary condition called active.
For every upper bound $K$ on the cofactor and every positive common
multiple $D$ of $1,\ldots,K$, some **nonempty** selection has weight
divisible by the base prime. The selection may depend on $K,D$.
An occupied row is active by [row_dvd](../lean/Exclusion.lean),
including when higher powers are present. Sufficiency is never assumed.

For clarity write $K$ for an upper bound for $k$ on a height interval
and $B_0$ for a corresponding upper bound for $B$. As in the
[complement argument](README.md), let
$$
 D=\operatorname{lcm}(1,\ldots,K),\quad E=\operatorname{lcm}(1,\ldots,\lfloor K/2\rfloor),
 \quad P=D/E,\quad C=\sum_{j=1}^K D/j.
$$
When $F\le p,q$ and $P<F$, two active rows give positive
integers $a,b\le H=\lfloor C/F\rfloor$ with
$$
           P\mid a(pa-C),\qquad P\mid b(qb-C).
$$
These are the only row conditions used. In particular, different masks
of equal weight remain possible. Neither $a$ nor $b$ is cancelled.

Suppose there were a relation with $1\le i,j\le B_0$ and
$|p^e i-q^e j|\le B_0$. Equality of the two products is impossible
because $p$ would divide $j<p$. Exchange names to take
$0<t=p^e i-q^e j\le B_0$. Taking differences of powers gives
$$
 \begin{aligned}
 X&=(ab)^{e+1}t,& 0<X&\le H^{2e+2}B_0,\\
 Y&=ab(b^e i-a^e j),& |Y|&\le H^{e+2}B_0,\\
 P&\mid X-C^e Y. &&
 \end{aligned}
$$
The unknown primes have disappeared from the final congruence except in
the small difference $t$. This is what permits uniform certification.

Choose small integers satisfying
$uC^e\equiv -v\pmod P,\ wC^e\equiv r\pmod P$, with $u,w>0$ and
$v,r\ge0$. Check
$$
      (\alpha H^{2e+2}+\beta H^{e+2})B_0<P
      \quad\text{for }(\alpha,\beta)=(u,v),(w,r).
$$
If $Y\ge0$, then $uX+vY$ is a positive multiple of $P$
strictly below $P$. If $Y<0$, use $wX-rY$ instead.
The case $Y=0$ is included. [Separation.lean](../lean/Separation.lean)
proves the identities and strict bounds over the integers.

[Cells.lean](../lean/Cells.lean) verifies a full interval
$2^l\le M<2^h$ at once. It uses the upper values $K,B_0$ at $h$
and $F=2^{\lfloor l/e\rfloor-16}$. Each certificate checks
$(K+1)F^e\le 2^l,\ B_0<F,\ P<F$ and the two strict bounds.
The short-row hypothesis implies $p,q\ge F$. The Euclidean algorithm
supplies the integer witnesses embedded in [the certificate](../lean/CellOne.lean). Lean regenerates neither
the search nor any probabilistic inference. It checks exact equalities
and inequalities on those witnesses and joins all 24 ordinary and
36 square intervals. The final interval goes up to $2^{34001}$
exclusively, so the stated inclusive upper endpoint is covered.

## A test requiring no choice of endpoint factors

Join two distinct short prime rows when they contain consecutive numbers
$z,z+1$ with $z\ge2,\ z+1\le M,\ 1000 M\le2718 z$.
Any candidate reaching $M$ must start at or below $z$, since even
the entire tail above $z$ has mass below one. In the absence of a
fixed pair of excluded sites, each such edge must have an active end.
An inactive row excludes every one of its sites by the independent
cofactor test of [LocalPower](../lean/LocalPower.lean).

* Two active ends of one edge violate separation.
* A middle label joined to two different labels must be active.
  Otherwise both neighbours are active and touch the same factor.
  The middle row has length at most $k\le W$.
* Three successive edges $p,q,r,s$ with $p\ne r,\ q\ne s,\ q\ne r$
  force adjacent active labels $q,r$. This is impossible. A triangle
  is sufficient too, as $p=s$ is allowed.

Thus some fixed pair in the strip already defeats the independent prime
test. [Edges.lean](../lean/Edges.lean) proves this statement in the form
[LocalRange.Fixed](../lean/LocalRange.lean). The [original-list implication](../lean/Closing.lean) reuses [G23 Continuous.safe](../lean/Assemble.lean),
with Sloan's restriction and crossing lemmas. A single edge or a star
does not by this argument force a contradiction.

## Four actual primes in the middle

Let $c=2675\cdot 2^{17000}\operatorname{lcm}(1,\ldots,320)$.
Define $d=1+c$ and the other three primes by
$$
 6171p=6170d+1,\qquad
 10620r=10621d-1,\qquad
 11187s=11186r+1 .
$$
They are integers with $p<d<s<r$, each of 17,477 bits. The gap
conclusion holds on the entire closed interval
$$
                    [12196d,\ 12220d].
$$
Both endpoints have 5,265 decimal digits. It is strictly beyond
$U=5^{24}2^{16945}$, separated from the continuous interval by a
large open region. This one application does not extend $U$.

For these maxima the common height is 17,490 and the short-row cap is
12,243. The three displayed contacts all lie in the required strip.
The lengths of the four rows range from 12,194 to 12,221. Even restricting
to cofactors 6,100 through 12,190, all of which would be inside any span
of sufficient reciprocal mass, the least common multiple has 17,541 bits.
Dividing it by 6,100 still leaves a number larger than any of the four
primes. This defeats the simple full-weight size comparison.

The [chain criterion](../lean/Edges.lean)
forces a contradiction without checking any particular mask or applying
a per-prime exclusion certificate. We separately tested the
[earlier complementary exclusion](README.md) for each prime at
the common cap. **All four individual tests also succeed.** Thus the
example verifies the occurrence of the geometry at relevant sizes. It
does not distinguish the two proofs on this particular interval. The
class theorem applies uniformly to unspecified prime labels.


[The audit](../evidence/g24/contact/chain_audit.txt) includes negative controls. Allowing two separate blocking factors leaves both endpoints possible in the simplified test. See the [separate-row analysis](../separate-rows/README.md) for a stronger comparison.
