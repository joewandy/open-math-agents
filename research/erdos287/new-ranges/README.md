# A short certificate for an entire row

[Finite proof](../finite-proof/README.md) · [Check the arithmetic](../evidence/g24/audit.txt) · [Next argument](Contacts.md)

## From the exact identity to a modular condition

Let $p$ be prime, $g\ge1$, and suppose $M<(K+1)p^g$.
The sites divisible by $p^g$ have the form $jp^g$, $1\le j\le K$.
Write $J$ for their selected cofactors and choose any positive
multiple $D$ of $1,\ldots,K$. The exact identity for a set of
distinct positive integers implies
$$
                 p\mid S,\qquad S=\sum_{j\in J}D/j.
$$
Indeed, multiply the identity by $p^gD$. Each remaining term with
valuation below $g$ vanishes modulo $p$ after cancelling its powers
of $p$. All other terms become integers, including those at still
higher powers. The exact version uses [row_dvd](../lean/Exclusion.lean)
and [omitted](../lean/Complement.lean). The independent-choice version uses
[top_of_subsets](../lean/LocalPower.lean), which supplies a
local multiplier, and then [the transfer to a common multiplier](../lean/LocalRows.lean).
This step matters when one prime appears to a high power.

The size argument $0<S\le C=\sum_{j=1}^K D/j<p$ would suffice.
Here we need a test when even $D$ can exceed $p$.

## Use both sides of the subset

Let $E$ clear $1,\ldots,\lfloor K/2\rfloor$ and write $D=PE$.
The implementations use the least common multiples, but leastness is
unnecessary for the theorem. For distinct $i,j$ the integer
$\gcd(i,j)$ divides the smaller index and their positive difference,
so it is at most $K/2$. Thus
$$
 ij=\gcd(i,j)\operatorname{lcm}(i,j)\mid ED,
 \qquad P\mid (D/i)(D/j).
$$
Multiplying the sum on the selected sites by the sum on their
complement uses only such distinct pairs. This gives
$$
                  \boxed{P\mid S(C-S)}.                         \tag{1}
$$
The complement is relative to the entire interval $1,\ldots,K$,
including unavailable positions. No assumption about selecting those
positions is needed. No factorisation or squarefreeness assumption
about $P$ enters (1).

Suppose $\gcd(P,p)=1$. If the selection is nonempty, write $S=pa$
and $1\le a\le H=\lfloor C/p\rfloor$. Equation (1) gives
$P\mid a(C-pa)$. Find nonnegative $u$ and positive $v$ with
$$
           P\mid uC+vp,\qquad H(Hu+v)<P.                         \tag{2}
$$
Then
$$
 a(uC+vp)-ua(C-pa)=p\,a(au+v).
$$
After cancelling $p$, the positive integer $a(au+v)$ would be
divisible by $P$ and smaller than $P$. This rules out **all**
nonempty masks at once, including different masks of the same weight.
[Complement.lean](../lean/Complement.lean) proves (1), the cancellation, the
bound and the implication for actual sums. [Band.lean](../lean/Band.lean)
uses the universal mask statement directly for independent rows.

For discovery, run the Euclidean algorithm on $P,Cp^{-1}\bmod P$.
A positive remainder $v$ whose coefficient of the second input is
$-u$ gives the congruence in (2). Check the inequality exactly.
A search miss supplies no converse. The program and proof have separate
roles. The kernel verifies the two integers supplied for every invocation.

### Numerical example

At $K=37$, the clearers are $D=5342931457063200,\ E=12252240$.
Thus $P=436077930,\ C=22448787204820163$. For
$p=82540373815877$ there are 271 possible positive values of $a$
from size alone. Taking $u=46,\ v=732596$ gives
$$
 uC+vp=141033030283P,\qquad 271(271u+v)=201911802<P.
$$
So no nonempty choice passes. The same test is used in all 23 steps.

## How the intervals meet

Use the [day 27 endpoint and prime pair](../lean/Day27End.lean)
from [Sloan's certificate](https://github.com/sloan111/open-math-agents/blob/cc705481dd87ac689b74a6c1aa26f9a39122944b/research/erdos287/day27/certificate.txt).
Let
$$
 X=\lfloor1053741\cdot2^{16970}/10^6\rfloor,\qquad
 Y_i=5^{i+1}2^{16968-i}\quad(0\le i\le23).
$$
For the terminal primes $p_0,q_0$ with $5395q_0+1=5396p_0$,
the new cofactor cap 14050 covers both rows through $Y_0$.
Their actual final lengths there are 13998 and 13996. The two forbidden
sites are already below or equal to $X$. The congruences use the
full total, without rounding down the row length to a convenient value.

For $0\le i<23$ choose a prime $p$ and $z=14p^{367}$ with
$q=z+1$ prime,
$$
              25Y_i\le27z,\quad z+1\le Y_i.
$$
Each entry in [the certificate](../evidence/g24/certificate.txt) has columns
$i,p,u,v$, followed by the numbers of sieve survivors seen and
large modular powers tested. Only the first four columns supply proof
data. The other two are search diagnostics. They include the final hit.
For every $Y_i\le M\le Y_{i+1}$,
$$
 M\le Y_{i+1}=5Y_i/2\le 2.7z<38p^{367},\qquad M<3q.
$$
Equation (2) on the left forces $z$ missing. On the right the
cofactors 1 and 2 already give the size bound $4<q$. The same pair
works for every maximum in that interval. The two choices can be made
independently. The harmonic sum on $(z,M]$ is at most
$\log(M/z)<1$. Hence any admissible interval with mass at least one
starts at or before $z$. Both holes are inside it.

The primality calculation uses a Pratt tree for $p$. Set $a=2^{14}$
and $h=a^{p^{366}}\bmod q$. Check $h>0,\ \gcd(h-1,q)=1$ and
$h^p\equiv1\pmod q$. For **every** prime divisor $r$ of $q$
the order of $a$ is exactly $p^{367}$, which divides $r-1$.
As $q\le(p^{367})^2$, a proper prime divisor of size at most
$\sqrt q$ is impossible. See [PrimePower.lean](../lean/PrimePower.lean).

## What breaks with the old test

At the integer immediately before each next pair, the previous
power already has at least 32 possible cofactors. Even using only
cofactors 14 through 32 needs a common multiple of at least
$144403552893600$, and their least-cleared sum is
$126838512704459$. Both exceed every base in the 23 entries.
These cofactors lie in the span that an admissible interval must include
there. Indeed $14p^{367}>M/2.7$, and the sum strictly above
$14p^{367}$ is below one. At the first transition from the terminal
pair, the full row length already exceeds 13000 and the least clearer
exceeds both terminal primes. These are checks on the **chosen** records.
A different strategy might find different, more closely spaced pairs.
The proof here does not require such a strategy.

## How far the proof reaches

The same inequality, peak order, cofactor cap and interval ratio serve
the whole new band after the first link. In [Resolution.lean](../lean/Resolution.lean)
the imported result below $X$ connects through $Y_{23}$ without
any gap. That is a finite application of a general row argument.
There is no theorem here supplying such primes at each subsequent
scale. In particular, extending the 23 entries indefinitely would
require a new argument.
