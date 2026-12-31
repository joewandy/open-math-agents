# G23. Moving the interval forces many new prime factors

**Paper theorem for review, 27 December 2026.** Suppose a counterexample to Erdős 287 exists with maximum $B$ and $\log\log\log(2B)\ge6322$. In each of two regions just outside its interval there are **more than $B^{.999}$ disjoint pairs of consecutive integers** with this property. Every set of integers from 2 through $2B$ that meets a pair must pay a distinct prime larger than $\sqrt{2B}$ in the reduced denominator of its reciprocal sum. The same primes force more than $B^{.999}$ disjoint instances of an isolated selection linked to a run of exactly two selections [inside the old interval](#6-mandatory-patterns-in-one-exact-solution). This rules out several ways to turn a single solution into approximate solutions at nearby maxima. A single solution might still exist.

The conclusion uses the weighted G22 theorem's analytic estimates on paper. G22 restricted the endpoints of two failures of the independent prime test. Here one may miss adjacent pairs, allow rational sums with large denominators, or use only a short part of the proposed new interval. We give a lower bound on the sum of the first two costs. The proof estimates a fourth moment of the original weight and counts witnesses with disjoint prime supports. Surplus.lean and Cost.lean check finite parts of the proof.

## 1. Statement

All logarithms are natural. Fix an integer $B$, put $U=2B$, $L=\log U$, $\ell=\log L$, and choose any eligible row of the G22 parameter table. In particular one may take

```math
\log\ell\ge6322,\qquad g=9,\quad m=2,\quad k=9\cdot 2^{3020}.
```

Write

```math
r=(g-m)/m,\quad D=L^{1/(10^5 k^2)},\quad
 \epsilon=D^{-1/4},\quad M=B/L^{250k}.
```

The underlying requirement $\ell\ge10^{12}k^3\log k$ implies $\epsilon<10^{-5}$ and $M>B^{.999}$. For the latter, $250000 k\ell<e^\ell-\log 2$, already by the quadratic term of the exponential series.

For $T\subseteq[2,U]\cap\mathbb Z$, let $H(T)$ denote the positive reduced denominator of $\sum_{t\in T}1/t$, including $H(\varnothing)=1$. On a real interval $I$, write

```math
E_I(T) =
 \#\{z\in\mathbb Z: z,z+1\in I,\ z,z+1\notin T\}
 +\#\{p\text{ prime}: p>\sqrt U,\ p\mid H(T)\}.
```

The second term counts **all** such primes of the sum. $T$ may have sites outside $I$.

Let $2\le A\le .368B$ be an integer. Our hypothesis is that **some** $S\subseteq[2,U]\cap\mathbb Z$ satisfies

```math
E_{[A,B]}(S)\le M.                    \tag{1}
```

An exact counterexample with endpoints $A,B$ has cost zero and meets the start bound by $1\le\log(B/(A-1))$. A failure of the independent test also suffices. In its grid formulation the multiplier divides the least common multiple through $B$ with one copy of every prime removed, so it has no prime factor exceeding $\sqrt U$.

**Theorem.** Under (1), every $T\subseteq[2,U]\cap\mathbb Z$ satisfies

```math
E_I(T)> M
 \quad\text{on each of}\quad
 I=\left[\frac{.9999B}{1.001r},\,A\right)
 \quad\text{and}\quad
 I=\left(B,\,\frac{1.0003rB}{1.001\cdot 2.71}\right].            \tag{2}
```

For the nine groups these intervals lie in $[B/3.504,A)$ and $(B,1.292B]$. In particular any $T$ missing at most $M/2$ pairs on either interval has

```math
H(T)> U^{M/4}.
```

The argument also works for the groups with thresholds 413, 837, 21879, 54112 and 1010661, using their own values of $k,r,D,M$.

**Shorter intervals.** For the nine groups define $J(y)=[(1-\epsilon)y,(1+\epsilon)y]$.

* For **every real** $1.29B\le y\le1.49B$, all $T$ have $E_{J(y)}(T)>M$.
* For every real $.307B\le y\le .332B$, at least one of $J(y)\cap(-\infty,A)$ and $J(6y/7)\cap(-\infty,A)$ has this same property for all $T$. If $A\le .306B$, only the second alternative is possible.

Each asserted bound comes from a family of more than $M$ pairs $z,z+1$ in the indicated interval and primes $p\mid z,\ q\mid z+1$, all primes in the family distinct. They obey

```math
\sqrt U < p,q < B/D^k,\qquad
      U < Fp,Fq,\qquad F F! < p,q                              \tag{3}
```

with a common positive integer $F$ for that family. They may all be chosen so that none of these primes divides any member of $S$.

This last conclusion concerns the **same original set**. For each such prime $p$, more than $D^k/2$ multiples of $p$ lie strictly between $A$ and $B$, since $(B-A)/p-1>.632D^k-1$. All are absent from $S$, and in a true solution both neighbors of each must be present. Also, every number dividing any product of members of $S$ and integers with prime factors at most $\sqrt U$ avoids both primes of every pair. Any set constructed exclusively from such numbers misses all of these pairs, independently of its mass. Adding at most $M$ more numbers cannot meet them all. This includes arbitrary unions of multiplicative rescalings with such numerators, even with exact division.

## 2. Why a pair has this cost

Consider $p$ in (3) and any $T$ as above. If $T$ contains a multiple of $p$, then $p\mid H(T)$. Indeed $p$ occurs to the first power at any of its multiples up to $U$, and every cofactor is less than $F$. If $p\nmid H(T)$, multiply the sum by $p$ and reduce modulo $p$. Terms away from this row vanish, so the inverses of the selected cofactors sum to zero modulo $p$. Clearing by $F!$ gives a positive integer at most $F F!<p$, a contradiction. This works for any positive clearing denominator.

Thus either $T$ misses the pair or one of its primes divides $H(T)$. Different pairs with disjoint prime supports give different charges, and cannot even share one site since the product of any two such primes exceeds $U$. The Lean theorems `pays` and `cost` make these deductions about denominators and counting for an input family of disjoint prime supports. The argument about the product exceeding $U$ is on paper.

## 3. Shortening the G22 progression

Here and in section 4 we give the quantitative details needed in addition to the G22 placement, six moments, progression estimate and group argument. We use their notation except that $\sigma$ denotes the geometric scale there called $S$.

Place $g$ increasing real points $x_j$ with all positive distances in $[.1,64]$. In the placement use

```math
S_0=D^2,\quad \sigma=10^9 k D^{5/2},\quad H=D^{7/2},
 \quad X=\sigma U/F,\quad V=\log X,\qquad
 X<n\le(1+\eta)X,\quad \eta=D^{-1/2}.
```

Keep the single progression modulo $W$ there. This gives $N=\eta X/W$ in place of $.0001X/W$. After translating the real points to put $x_0=0$, the $k$ positions $h_i$ chosen around the points remain within $[0,H]$, since $64\sigma + kS_0 < H$. Every position still has an interval of length $S_0/100$. Here $C$ is the product of the small-prime moduli in G22. The progression modulo $C$ has more than $D^{1.99}$ choices there since $\log C\le8k\log k$. Within a group the minimum distance is at least $.99S_0$. Between distinct groups the perturbation of the target distance $\sigma d$ is at most $k S_0$, hence its relative size is at most $10^{-8}\eta$. The lower bounds on a position difference, and its part contributed by primes above $k^5$, remain $D^2/2$ and $D^{1.99}$ respectively. In the conditional residue estimate the probability of one specified class at a prime $P>k^5$ is still at most $2/P+D^{-1.98}$, because the uniform lower bound on the number of choices and the sieve on primes through $k^5$ are unchanged. The union estimate for two different edges therefore costs at most

```math
\frac{k^4}{8}(8/k^5+2H D^{-3.96})<1.
```

In particular each prime above $k^5$ in a difference occurs on only one edge.

In the notation there, $T_i(n)=(Fn+u+h_i)/c_i$. Each $c_i$ contains the large-prime parts of all $k-1$ incident differences. They are pairwise coprime so $c_i>D^{1.99(k-1)}$. Also $F$ is divisible by all of them, exceeds both $e\sigma$ and $12H$, and retains the upper bound $F<D^{5k^2}=L^{.00005}$. Thus $V=L+\log\sigma-\log F>L/2$, $X>\sqrt U$ and $\log V\ge k^3$. Since $\log W\le \log F+2.5k^{5/2}\log k$, we have $8FW<V^{.001}$, and the slopes $F/c_i$ and intercepts at most $2F$ give $X<T_i(n)<XV^{1/20}$. Hence

```math
N\ge X V^{-.002},\qquad N\ge U/L,\qquad 1+V\le L.
```

Here $D^{1/2}<V^{.001}$ by $V>L/2$, and $\eta\sigma=10^9 kD^2$.

The six moment estimates hold with this value of $N$. In detail the independent residue computations only use the same bounds on $V,k,W$ and the possible excluded prime. In transferring them to the progression, each counting error for ordinary products is bounded by $X^{.993}(1+V)^{4k}$ and the sum over $k^2$ products is still below $NV^{-100}$. This follows from $V\ge e^{k^3}$ and the first lower bound on $N$. The prime endpoints now lie inside the original range of the supremum in the distribution estimate. Its weighted error per product stays below $XV^{-4900k^2}$, again below $NV^{-100}$ even after multiplication by $k^2$. In the main term replace $.0001A_iX$ by $\eta A_iX$, giving exactly $N/(wV\phi(q))$ after division by $V\phi(A_iWq)$. The bound on the cost of removing prime log weights is unchanged. These are all uses of the length of the progression in that argument.

For any prime hit $p=T_i(n),q=T_j(n)$ from distinct groups separated by a real distance $d$, put $\Delta=h_j-h_i$ with $i<j$. Then

```math
z=\frac{c_i}{\Delta}p,\qquad z+1=\frac{c_j}{\Delta}q,\qquad
                z,z+1\in J(U/d).                                \tag{4}
```

Indeed $|\Delta/(\sigma d)-1|<10^{-6}\eta$. The numerator $Fn+u+h_i$ lies between $\sigma U$ and $\sigma U(1+\eta+2/X)$, with $2/X<\eta$. Thus the relative errors are below $3\eta<\epsilon$. The normalized inequalities are checked by `normalize` in Location.lean. Both primes exceed $X$, and $p,q\le 2\sigma U/D^{1.99(k-1)}<B/D^k$. Since $F^2F!<U$ by the same factorial estimate as in G22, this proves (3).

## 4. Many disjoint pairs

Use $P,Q,C,C_j,T,I$ for the G22 quantities in this section, with $C$ the total count of prime labels. Let $E$ denote arguments of the progression where two occupied groups have index difference from $m$ through $g-m$. Write $[f]=\sum_n f(n)/(N I^k)$. The original calculation rules out $E=\varnothing$. More precisely it gives

```math
k^2[P^2 1_E]>.0007\,T^2.                  \tag{5}
```

To see this, retain $k^2 1_E$ as an error in $C^2\le m\sum_j C_j^2+k^2 1_E$. Off $E$ the occupied indices fit in an arc of $m$ indices. On $E$, $C\le k$ suffices. Expand $[(PC-TP-Q)^2]\ge0$ and apply the six estimates. The lower bound for the error divided by $T^2$ is at least

```math
1-.00008-\frac{mc}{g}
 -\frac{1.00001m-b+.00008}{T}>.0007
```

by the rational G22 margins. This is `surplus` in Lean.

We need the following fourth moment on the integer progression,

```math
\sum_n P(n)^4\le 2N(1+V)^{240k}.         \tag{6}
```

Expand the four polynomials and take absolute values termwise. Any four rows use primes of squarefree product $q\le X^{4\delta}<X^{.18}<N$, coprime to $W$. For a nonnegative function on the residue classes modulo $q$, the sum on the progression is bounded by $(N+q)$ times its uniform average, since each residue occurs at most $N/q+1$ times. Thus each nonnegative term costs at most $2N$ times its independent prime average.

Only **after** this comparison, bound the row coefficients by 1 and enlarge the row supports to allow every prime up to $X$ outside the excluded primes of the polynomial. At one such prime $p>k^{5/2}$, let

```math
Z_{i,p}=1/p-1_{p\mid T_i(n)},\qquad Y_p=\sum_i|Z_{i,p}|.
```

A row can assign $p$ to one label or to none, so the total local bound for four rows is $\mathbb E(1+Y_p)^4$. The roots are distinct, giving $0\le Y_p\le1+k/p<2$, and $\mathbb E Y_p\le2k/p$. By convexity $(1+y)^4\le1+40y$ on $[0,2]$. The product of the bounds is at most

```math
\prod_{p\le X}(1+80k/p)
 \le \exp\left(80k\sum_{p\le X}1/p\right)
 \le (1+V)^{240k}.
```

For the last step take $s=1+1/V$, so $1/p\le e/p^s$ here, and use the Euler product and $\zeta(s)\le1+V$. This proves (6) without any distribution estimate for four primes.

By Cauchy's inequality, $I\ge1,\ T>1$ and (5)–(6),

```math
|E|>\frac{.0007^2 N}{2 k^4(1+V)^{240k}}
             >\frac{U}{L^{240k+2}},
```

because $L>2k^4/.0007^2$. Lean `count` checks the Cauchy step with the fourth moment of $w_n P(n)^2$, taking $w_n=1/(N I^k)$.

Choose one such pair of labels per $n\in E$. Each prime occurs in at most $k$ chosen pairs, since each $T_i$ is strictly increasing. Retain a pair and remove all those sharing either prime with it. At most $2k$ arguments are removed per retained pair, including itself. This gives more than

```math
U/(2kL^{240k+2})>100M
```

pairs using disjoint prime supports. Lean `pack` checks this finite selection argument for a symmetric relation of bounded degree including the vertex itself.

## 5. Which distances are still possible?

For each placement remove any retained pair having a prime dividing some member of $S$. Each removal consumes a different prime counted in $E_{[A,B]}(S)$, by section 2. Among the remaining pairs discard those contained in $[A,B]$, each of which is missed by $S$. Together these removals cost at most $M$ pairs. Discard also any pair crossing one of the two endpoints of $[A,B]$, at most two pairs. More than $98M$ pairs remain, each wholly outside $[A,B]$. For each of their primes the product consequence of section 1 follows by Euclid's lemma. Lean `productBlock` treats any exponents and any extra factor coprime to the prime.

Take $x_i=i t/m$ for $0\le i<g$. For the useful differences $d$ we have $t\le d\le rt$.

* With $t=2.002$, (4) puts every pair between $.9999B/(1.001r)$ and $1.0003B/1.001<B$. All remaining pairs are below $A$.
* With $t=2.002\cdot 2.71/r$, every pair is between $.9999B/(1.001\cdot 2.71)>.368B$ and $1.0003rB/(1.001\cdot 2.71)<U$. All remaining pairs are above $B$.

The distances among the prescribed points lie in $[.1,64]$ in both cases. Location.lean checks the broad distance bounds needed for the first word and the alternatives for the two more local placements below, taking the numerical hit bounds as inputs. This proves (2) by section 2. For example, for $g=9$ we can select $\lfloor M\rfloor+1$ pairs on each side with all their primes distinct even across sides. After choosing the first family, at most $2(\lfloor M\rfloor+1)$ pairs are lost from the second.

For the more local conclusions use $g=9,m=2$. Choose $x_i=i U/(j_0 y)$ for $0\le i\le8$. An index difference $j$ from 2 through 7 puts both sites in $J(j_0 y/j)$.

* For $1.29B\le y\le1.49B$ set $j_0=2$. The differences 3 through 7 give sites in $[A,B]$, since the lower bound is at least $.9999(2/7)(1.29B)>.368B$ and the upper bound at most $1.0003(2/3)(1.49B)<B$. Thus every remaining pair has $j=2$.
* For $.307B\le y\le.332B$ set $j_0=6$. Differences 2 through 5 give sites in $[A,B]$, by $.9999(6/5)(.307B)>.368B$ and $1.0003(6/2)(.332B)<B$. Thus $j=6$ or $7$. More than $49M$ pairs have one common choice of $j$. All such pairs lie below $A$, and $.9999(.307B)>.306B$ proves the last assertion.

## 6. Mandatory patterns in one exact solution

Write 1 for a selected denominator and 0 for an omission. Every exact counterexample with $\log\log\log(2B)\ge413$ must contain more than $B^{.999}$ **pairwise disjoint** words

```math
1\ 0\ 1\ 0\ 1
```

centered at odd numbers $s=2z+1$. Indeed for the lower family in (2), $z>.199B,\ z+1<A\le.368B$, using $r\le5$. The multiples $2z,2z+2$ are strictly internal and absent. Each forces both of its neighbors. To get disjoint words, first keep the more than $98M$ pairs of section 5 and greedily remove $z'$ with $|z-z'|\le 2$ per chosen $z$. At most five pairs are removed per step. Lean `neighbors`, `forced` and `doubled` verify the internal dilation inference for arbitrary multipliers under the exact identity.

For $\log\log\log(2B)\ge6322$, use the shorter lower interval in section 5, taking for example $y=.32B$. We may require **at the same time** the linked word

```math
1\ 0\ 1\ 1\ 0\ 1
              \quad\text{from }3z-1\text{ to }3z+4.
```

Indeed $.26B<z<z+1<.333B$, so both $3z,3z+3$ are internal omissions. The two selected sites between them are exactly $(3s-1)/2$ and $(3s+1)/2$. In either pattern the zeros are forced by the same two primes as in (3). All the doubled words end below $.67B$, while the tripled ones start above $.77B$. Again removing at most five pairs per step leaves more than $M>B^{.999}$ disjoint instances of this linked pair of words, from the more than $49M$ candidates at one common index difference. Lean `linked` and `disjointWords` check the dilation and spacing of the words.

## 7. Why a third prime cannot come from the same tuple

The forced midpoint $s=2z+1$ is particularly tempting. One more prime with a short enough row dividing $s$ would contradict the cover. In the actual placement there is a deterministic obstruction to obtaining it from **any of the $k$ labels at that argument**, even allowing a large prime factor of a composite label.

In fact take any one of the seven selected sites in the two words. Write it $dz+t$, with

```math
(d,t)\in\{(2,-1),(2,1),(2,3),(3,-1),(3,1),(3,2),(3,4)\}.
```

For every label $l$, every common divisor of $T_l(n)$ and $dz+t$ divides

```math
\begin{aligned}
      \Delta(dz+t)-d c_l T_l(n)
      &=(d-t)h_i+t h_j-d h_l\\
      &=t(h_j-h_i)-d(h_l-h_i).
 \end{aligned}
```

This integer has absolute value at most $12H$, and it is nonzero. For $l=i$ or $l=j$ this follows from $t\ne0,d\ne t$. Otherwise take a prime above $k^5$ in $h_l-h_i$. Its edge is unique. It does not divide $h_j-h_i$ or $t$, so it does not divide the displayed integer. Thus **no prime greater than $12H$** can divide both the selected site and a value of any label in this tuple. In particular all prime values of the labels exceed $X>12H$. Midpoint.lean checks the nonvanishing and divisibility implications in `distinct` and `noThird`.

The obstruction persists across nearby arguments. For $n'$ in place of $n$ in the third label, replace $h_l$ by $h_l+F(n'-n)$ in the calculation. The old determinant is nonzero and has size at most $12H<F$. It stays nonzero after adding the multiple $d F(n-n')$. For $|n-n'|\le X/(12F)$ its new absolute value is below $12H+X/4<X$. Thus no prime value of any of the labels at such an $n'$ can be the missing prime either. One may even take the entire family of witnesses in each assertion within one common block of that length. Indeed before the deletions of section 5 divide the progression into at most $1+12F\eta<L$ such blocks. One block alone has more than $U/(2kL^{240k+3})>100M$ of the disjoint pairs, which suffices for all those deletions.

At the midpoint, inserting an exact affine label would require $2h_l=h_i+h_j$. The two equal differences would violate the unique-edge condition. Changing the progression within this construction cannot alter the determinant calculation. A construction allowing repeated differences would also need new prime information. For this lower family $2z,2z+1$ are consecutive **inside** the original interval. Forcing a short-row prime at the second site in addition to the first would already force the desired interior contact. The six-moment model allows all interior contacts to be absent. The condition that a prospective midpoint has no prime divisor through a fixed small power of $B$ is itself compatible with a product of two large primes. No estimate excluding that possibility was obtained.

## 8. Interpretation and limits

For the nine groups, a proposed new interval ending at $b\in[1.292B,2B]$ with full harmonic mass at least one necessarily contains the upper interval in (2), since its start is at most $.368 b<B$. Similarly a new interval starting at $a\le B/3.504$ and ending at $b\ge A$ contains the lower interval in (2). Even an almost-cover with few large factors in the reduced denominator cannot be transferred this far. The shorter intervals show how local the obstruction can be.

For the original problem the implication goes in the inconvenient direction. It says what the outside prime factors **must** look like if one exact solution exists. A missing supply of such factors outside would contradict that solution. No such shortage is proved here. In particular many old omissions do not force an old adjacent pair of omissions. The primes belonging to one outside pair cannot themselves give a second pair inside. If $z,z+1$ are multiples of $p,q$ in that order, the left site of any other pair with these two primes in the same order is congruent to $z$ modulo $pq$. For reversed order it is congruent to $-1-z$. Here $p,q>X=\sigma U/F$ and $X^2>3U$ by the bounds in section 3, so neither can give another pair on $[2,U]$. Thus the result rules out a class of propagation arguments and leaves both the isolated case and the original problem open.
