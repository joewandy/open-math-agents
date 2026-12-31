# How often can the independent prime test fail?

**Result for review.** There is an explicit restriction on failures of the G21 middle statement H4, including failures at starts near the largest allowed start. It leaves room for individual failures. The proof uses [Wankang Chen's Proposition 4.7](https://aixiv.online/html/2612.03514v2) from a December 2026 preprint as an unconditional theorem. All its hypotheses are discharged [on paper](supply.md). We use no unproved estimate from the earlier G22 approaches. A full Lean proof would still need substantial work, including the sieve theorem.

## 1. Statements

Say that $(A,B)$ fails if $2\le A\le B$ are integers,
$\sum_{A\le n\le B} 1/n\ge1$, and the independent prime obstruction in H4 is false at these endpoints. A *failing maximum* $B$ has at least one such $A$. We extend this definition beyond the two numerical cutoffs in H4, so the results restrict to the open middle simply by intersection.

For the precise interpretation, put $C_B=\operatorname{lcm}(2,\ldots,B)$ and $Q_B=C_B/\prod_{p\le B}p$, the product taken over primes. By the exact Lean equivalence, failure means there is a set of integers $T\subseteq[A,B]$ meeting each adjacent pair, with $Q_B\sum_{n\in T}1/n$ an integer. It need not contain the endpoints or have sum one. Every genuine counterexample to Erdős 287 gives a failing maximum.

Use natural logarithms and set
$$
\ell=\log\log U\ge10^{14},\qquad D=(\log U)^{1/20000000},
\qquad I=[U/D,U].
$$
Here $U$ can be real. The width of $I$ on a log scale is $\ell/20000000\ge5\,000\,000$. The starting value of $\log\log\log U$ is about $32.24$, inside the G21 middle. Even the proposed G22 paper cutoff near $15\,272$ on that scale is far higher.

**Theorem.** In every such window the following hold.

1. For every integer $B\in I$ and $2\le A\le B/62.1$, the independent obstruction holds, even without the harmonic condition. In particular this applies with $U=B$ at each $\log\log B\ge10^{14}$.
2. There are no four failing maxima $B_1>B_2>B_3>B_4$ in $I$ with $B_i\ge12B_{i+1}$ for each $i$.
3. All the failing maxima in $I$ lie in at most eight disjoint closed real intervals $[l_i,u_i]\subseteq I$ with
   $$
   \prod_i u_i/l_i<62/2.71,\qquad
   \sum_i\log(u_i/l_i)<3.14.                                      \tag{1}
   $$
   Endpoints that are singletons are allowed. This is a cover of the actual maxima counted once, regardless of how many starts fail.

Consequently more than $0.0437U$ integers in $I$ satisfy the independent obstruction for **every** eligible start, and
$$
\sum_{B\in I\text{ failing}}\frac1B < 3.14+8D/U.                 \tag{2}
$$
This is a bound in each stated window. It does not claim a comparable proportion for an arbitrary subinterval.

These conclusions are at proof level on paper, with several Lean components. The published preprint proves density statements for impossible maxima of the original problem. Here the object constrained is the stronger independent prime condition. We use prescribed real distances, a random construction to realize them with integer divisibilities and a packing inequality spanning whole components of the forbidden distances. The constants are for this construction. No priority claim is intended.

## 2. Why a distance can be forbidden

The [supply proof](supply.md) gives, for any finite set of at least 63 real points with all positive distances in $[1,64D]$, some positive distance $d$ and natural $z$ with
$$
0.9999U\le dz,\qquad d(z+1)\le1.0003U .
$$
For every $B\in I$ we also have $E(B,z)$, meaning primes $p\mid z$ and $q\mid z+1$ and an integer $R>0$ with $B<Rp,Rq$ and $R^2R!<B$.

If $A\le z<B$ this forces a conflict. For example $R R!<p$ and $B<p^2$. A legal subset of the multiples of $p$ must give a zero sum of inverses of the selected cofactors modulo $p$, using $C_B$ as the clearing denominator. Every cofactor is less than $R$. Multiplication by $R!$ would turn a nonempty such sum into an integer in $[1,R R!]$, strictly smaller than $p$. Hence the entire row is empty. The same argument at $q$ forces omission of $z+1$. The choices for the rows remain independent throughout this argument.

Set $t_B=1.001U/B$, so $1.001\le t_B\le1.001D$. If $t_B\le d$ then $z+1<B$ by the upper bound. If also $d\le62t_B$ and $62.1A\le B$, then $z\ge0.9999 B/(62\cdot1.001)\ge A$. Using the 63 equally spaced points $0,t_B,\ldots,62t_B$ proves part 1.

Now suppose only the harmonic condition. For any $d\in J_B=[t_B,2.71t_B]$, the lower bound gives
$$
z\ge\frac{0.9999B}{2.71\cdot1.001}>\frac{389970}{1060001}B .
$$
The G21 rows lemma uses this last strict inequality and the harmonic condition to place $z$ in the span. The two rows then force a conflict.

Write $F$ for the union of $J_B$ over the failing maxima in $I$. It follows that

> **Any finite point set on the line with every positive distance in $F$ has at most 62 points.**

Indeed $F\subseteq[1,64D]$. The supply applied to 63 points would give a distance in some $J_B$ and two empty prime rows at that very $B$. This contradicts failure, whichever eligible start witnessed it.

## 3. Four separated failures

Four failures as in part 2 give scales $t_1,\ldots,t_4$ with $12t_i\le t_{i+1}$. Start at $\{0\}$. At each scale $t$ take three copies of the current set, translated by $0,1.23t,2.46t$. The previous span is at most $0.23t$ since $2.71\le12\cdot0.23$. Distances between copies are at least $t$ and at most $2.69t$. Old distances stay in $F$ and all copies are disjoint. After four steps $3^4=81>62$, a contradiction. The argument is checked in Ternary.lean.

## 4. Control whole intervals of failures

Take the components $[a_i,b_i]$ of $F$ in increasing order. There are finitely many since there are finitely many integers in $I$. Write $c=2.71$ and $r_i=b_i/a_i\ge c$. The empty case is immediate. We construct a finite point set in $[0,b_i]$ with all positive distances in $F$ for each successive component.

In the first component take the multiples of $a_1$ from zero through $\lfloor r_1\rfloor a_1$. The size $N_1$ exceeds $r_1$. Suppose the old set has size $N$ and lies in $[0,a]$ for the next component $[a,b]$, of ratio $r=b/a$.

* If $r\le3$, at least half the points lie in one half of $[0,a]$. Translate that part into $[2a,2.5a]$ and retain the original set too. The new distances are in $[a,b]$. The new size is at least $1.5N$.
* If $r>3$, take $n=\lfloor(r-1)/2\rfloor\ge1$ and copy the whole set at offsets $0,2a,\ldots,2na$. The span is at most $(2n+1)a\le b$. The new distances are in $[a,b]$ and the size is $(n+1)N$. Since $r<2n+3\le2.5(n+1)$ this exceeds $rN/2.5$.

In both cases the new size is at least $1.5N$ and at least $rN/2.5$. For $m$ components this proves
$$
62\ \ge N_m>c(1.5)^{m-1},\qquad
62\ \ge N_m\ge N_1\prod_{i>1}(r_i/2.5)
> c\prod_{i=1}^m(r_i/c).
$$
Thus $m\le8$. These inequalities use no independence between neighboring distances. The packing lemmas are in Extension.lean and Chain.lean.

Each interval $J_B$ belongs to one component. In that component
$a_i\le t_B\le b_i/c$, hence the failing maximum is covered by
$$
[l_i,u_i]=[1.001cU/b_i,\ 1.001U/a_i] .
$$
Each endpoint corresponds to an extreme member of the finite family defining this component, so lies in $I$. These intervals are disjoint, in reverse order, and their ratios are $r_i/c$. This proves (1).

For the natural count, the sum of their lengths is at most $U(1-\prod_i l_i/u_i)$. To see this, slide each interval upward preserving its ratio until the top one ends at $U$ and each next one touches the one before. Lengths only increase. At most eight further integers need to be charged for rounding. There are at least $U-U/D-1$ integers in $I$, and
$$
(c/62)U-U/D-9>0.0437U
$$
since $D,U>2^{40}$. For (2), bound each interval sum of reciprocals by its logarithmic length plus the first reciprocal, at most $D/U$.

For example a prefix version for the extended test follows for $\ell\ge2\cdot10^{14}$. Keep $\log B$ between $\sqrt L$ and $L=\log U$, and partition this range from the top in steps of $\ell/(4\cdot10^7)$, shortening the last step if necessary. At each step with upper end $\log U'$, we have $\log\log U'\ge\ell/2$. Thus the whole step lies in the corresponding window and (2) bounds its failing reciprocal sum by $3.15$. Below $\exp(\sqrt L)$ use the trivial bound $1+\sqrt L$. In all,
$$
\frac1{\log U}\sum_{B\le U\text{ failing}}\frac1B
\le\frac{1+\sqrt L+3.15(1+4\cdot10^7L/\ell)}{L}.
$$
The window result is the finite assertion of interest for H4. The displayed prefix estimate counts all positive integer maxima through $U$ in the extended test.

## 5. What can still fail

One isolated failing maximum creates only one forbidden distance interval $[t,2.71t]$. At most three points have all positive distances in it. A fourth would have span at least $3t$. More generally any **single** interval of forbidden distances of ratio strictly below 62 is consistent with the 62-point bound, as 63 ordered points have span at least 62 times their minimum spacing. This is an exact obstruction to deducing the full theorem from the packing bound alone. It gives no actual example of failure.

For a genuine sum-one example, the small-start assertion would in any case cover a range already impossible by size. Meeting every pair in $[A,B]$ forces at least
$\sum_{j=0}^{m-1}1/(A+2j+1)$ in reciprocal mass, with $m=\lfloor(B-A+1)/2\rfloor$. This is at least $\tfrac12\log((A+2m+1)/(A+1))$, which exceeds one when $62.1A\le B$ and $A\ge2$. The new restriction relevant to sum one is the control for **all** starts at once in parts 2 and 3.

No argument here covers the lower part of the open middle or rules out a pointwise failure at starts above $B/62.1$. See the comparison with the original conjecture.
