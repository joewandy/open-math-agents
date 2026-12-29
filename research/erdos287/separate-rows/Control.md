# Can the two compulsory choices really coexist?

[Two distant rows](README.md) · [Proof](Proof.md) · [Scale](Scale.md) · [Exact example](Control.md)

**Yes, locally, even with exact mass.** The [354 distinct
denominators](../evidence/g25/list.txt) have reciprocal sum exactly one and include both
neighbours of each of the two blocking primes. They pass all arithmetic
conditions implied by that equality. They have gaps larger than two.
Their minimum is 2. A separate four-prime test on a much shorter span
forces both endpoints. The 354-term list extends below that span.

## The earlier four-prime example

In the [earlier example](../lean/Anchors.lean) take $K=22$. The primes
$13,17,19$ give $G=4199$. The two row primes are congruent
modulo $G$ and the full cap gives $H=13$, so $H^3<G$.
The two positive quotients are both 3. Both selections contain all
three prime cofactors. The unequal choice at 14 is allowed. The
[old fifth prime](../lean/Restore.lean) is still needed to
exhibit the stated contradiction. The initial bound $2H^3<G$
missed this example. Using the bound on $|a-b|$ and the integer
floor in the hypothesis gives the checked version.

## A different obstruction that passes the new relation test

The deterministic [construction](../evidence/g25/find.py) checks the first qualifying
pair of rows in a fixed sequence of at most 240,000 proposals. Trial
23,368 supplied the following [values, masks and prime
certificates](../evidence/g25/control.json).

| Quantity | Value |
|---|---|
| $K$ | 73 |
| $p$ | 5429904253440779869610917961147 |
| $q$ | 5366341359385390939544794227949 |
| $A=23p$ | 124887797829137937001051113106381 |
| $M=73q$ | 391742919235133538586769978640277 |
| $D=\operatorname{lcm}(1,\ldots,73)$ | 410555180440430163438262940577600 |
| $G$, product of all 10 upper-half primes | 203079283326684719 |
| $H=\lfloor C/q\rfloor$ | 372 |

The selected cofactor sums are $73p$ on the 42-term row at $p$
and $71q$ on the 40-term row at $q$, after clearing by $D$.
Thus $a=73,\ b=71$. Here $G>4H^6$, so the automatic signed test
applies. For example $u=73^2\cdot71=378359$,
$v=73\cdot71^2=367993$ satisfy $G\mid pu-qv$ and the
required size, sign and divisibility bounds. The verified exact sum
ensures that **every** short relation passes.

## Two isolated pairs

Test $p,q$ and the primes
$$
           r=44p+1,\qquad s=42q+1 .
$$
On $[A,M]$ their 102 multiples have exactly two contacts, the pairs
$44p,r$ and $42q,s$. Each of $r,s$ exceeds $M/2$, so it
must be omitted. The two contacts force $44p,42q$. Filling all
untested sites around the two displayed legal selections gives full
coverage and mass over 1.10. This is a **four-prime model**. Passing
these four tests is insufficient for exact mass.

Every subinterval of $[A,M]$ with full reciprocal sum at least one
contains both pairs. The [integer comparisons](../evidence/g25/audit.txt) place
their lower and upper sites between $M/2.718$ and $2.718(A-1)$.
The same harmonic comparison as [G24](../lean/Anchors.lean)
therefore applies. The two nonempty quotients are fixed by the
[agreement theorem](Proof.md), even when the entire selection is made
afresh. The audit also tests all integers from 1 to 372 against the
ten necessary upper-half prime residues.

* On the $p$-row only $23,46,69$ contribute modulo 23. Of the
  eight patterns only selecting all three has the required value.
  In particular $23p=A$ must be present.
* On the $q$-row the cofactor 73 is forced. It gives $73q=M$.

Consequently a proper subinterval cannot work even under the four tests.
The [independent audit](../evidence/g25/audit.py) checks all 145 possible neighbouring
locations above $M/2$ along the two complete rows. Exactly two are
prime, namely $r,s$. Other sites have an explicit failed modular
primality equality. This count concerns the two rows only. It says
nothing about the rest of the interval.

## How to obtain exact mass while covering those pairs

The row contributions add to $144/D$. Additionally include $44p+2$
and $42q+2$, so that both neighbours of each omitted prime are present.
The following elementary construction produces the rest of the
[list](../evidence/g25/list.txt). It permits smaller denominators outside $[A,M]$.

Every integer $D/2\le w<D$ admits an expansion of $w/D$ into
distinct reciprocal divisors of $D$ with denominators from 2 through
4672. Write $D=64\prod t$, with the 20 pairwise coprime odd maximal
prime powers $t\le73$. For each $t$ choose the unique $0\le c_t<t$
satisfying $c_t D/(64t)\equiv w\bmod t$. The binary expansion of
$c_t$ represents $c_t/(64t)$ using denominators $t\,2^j$,
$0\le j\le6$. Their combined mass over all $t$ is below $20/64$.
The remaining numerator is divisible by $D/64$ and is nonnegative
and below $D$. Binary expansion gives the remaining terms with
denominators among $2,4,\ldots,64$. Distinct odd parts prevent overlap.

For each additional neighbour $n=hbr'$ take $(b,r')=(30,64919)$
or $(20,60647)$, respectively. The known factors have
$\gcd(h,r')=1$ and $b\mid D$. Choose $X,Y$ starting at $D/2$
so that
$$
       D/b+Xr'\equiv0\pmod h,\qquad D/b+Yh\equiv0\pmod{r'} .
$$
Both are below $D$. The combined mass
$$
 \frac1n+\frac{X}{hD}+\frac{Y}{r'D}
   =\frac{D/b+Xr'+Yh}{hr'D}
$$
is an integer multiple of $1/D$. Apply the binary expansions to
$X,Y$ and multiply their denominators by $h,r'$, respectively.
After the two additions the deficit is again in the binary construction's
range. [The generator](../evidence/g25/complete.py) and [independent audit](../evidence/g25/audit.py)
check distinctness, bounds and exact equality. The second uses both a
single common denominator and rational arithmetic directly on the list.

## A further prime is decisive

A different prime, $e=8317829107047355956294431053321$, has
**47 multiples** through $M$ and satisfies
$$
                    31q+1=20e .
$$
The choices at cofactors 31 and 62 of the $q$-row are forced to be
absent and present, respectively, on every nonempty legal selection.
Modulo 31 the weights are proportional to 2 and 1. The reference
selection has value proportional to 1, and only the second choice gives
this residue. An empty row omits 31 as well. Meanwhile
$47\operatorname{lcm}(1,\ldots,47)<e$, so the $e$-row must be
empty by the elementary size argument.

[Concrete.lean](../lean/Concrete.lean) proves absence of both sites for every
exact set through $74q-1$, and a gap of at least three for every
eligible list with maximum between $31q$ and $74q-1$ inclusive.
Neither the four-prime model nor the constructed list is used to assume
coverage. The 40-term reference selection is verified directly and only
fixes a possible positive quotient. The fifth prime argument even
dispenses with the $p$-row. This range lies inside the solved prefix.

The control therefore answers a local question about separated
obstructions and exact mass. The argument gives no reason that a
suitable extra row must occur at every remaining maximum.
