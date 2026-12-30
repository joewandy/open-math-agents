# A maximum can force many missed pairs at every scale

Let $S$ be a finite set of distinct integers greater than one with
$\sum_{n\in S}1/n=1$, minimum $m$ and maximum $M$. Write

$$
  g(S)=\#\{i:m\le i<M,\ i,i+1\notin S\}
       =\sum_{x,y\ {\rm successive\ in}\ S}\max(y-x-2,0).
$$

Each run of $r$ omissions costs $r-1$. In Erdős 287 a counterexample would have $g=0$. Below, all percentages use $M$ as denominator, even when the actual span is shorter. The [fresh Lean statements](proof/G28Audit.lean) expand the main quantifiers.

## Theorems

* For **every integer** $X\ge2^{17000}$ there is an $M\in[X,1181X)$ which occurs as the last denominator of an exact sum starting at 2. **Every** exact sum ending there, with any first denominator, misses more than $1.033\%$ of $M$ adjacent pairs.
* There are at least **7,997 distinct** such attainable maxima in $[X,65536X)$ if the guaranteed fraction is reduced to $0.489\%$.
* In the specific family of endpoint tests below with $16\le K\le24$, **1181 is best possible**, even with no cap on the prime. Every smaller rational factor gives arbitrarily late closed intervals with no member. In particular, an interval $[X,1180X]$ of this kind fits strictly inside the second remaining interval of G27.

The scale assertion supplies *some* maxima in every band. It gives no continuum of excluded maxima. The sharpness is about detection by this family. An empty band is compatible with every integer in it being excluded by other reasons.

## One common list

Put $M=Kt,\ t=p^e,\ p$ prime, $e\ge1,\ 1\le K<p$. Look at **all** the multiples of $t$ which the list selects. Their cofactors form a set $J\subseteq[1,K]$ with $K\in J$. Multiply the identity by $t$ and reduce at $p$. The other terms have positive valuation, leaving

$$
   \sum_{j\in J}j^{-1}=0\bmod p,\qquad
   \text{equivalently}\quad p\mid\sum_{j\in J}K!/j .                 \tag{1}
$$

Call a set satisfying both the anchor and (1) an allowed mask. The division in the second test is exact. For $M\ge2^{17000}$ **every such mask**, including all its unselected positions, occurs at the same two endpoints $2,M$ of an exact sum. This is the converse [exactMask](proof/G28Rows.lean) using G27's [longMask](proof/G27LongMask.lean). It says nothing by itself about coverage.

Let $b=\lfloor13533K/100000\rfloor$. A pair $(K,p)$ qualifies if at least one allowed mask exists and every allowed mask meets $[1,b]$. A site in the stated family is $Kp^e$ for a qualifying pair with $16\le K\le24$. Each exact sum ending there satisfies $m\le bt$. There need be no particular small cofactor common to all masks.

The [mass inequality](proof/G28Mass.lean) holds even without the row hypothesis. The union of the chosen sites and their successors, restricted to $[m,M]$, has harmonic mass at most two. It omits exactly the right ends of the $g$ missed pairs. Replacing the rest by the last $M-m+1-g$ integers can only decrease the mass. Integration gives

$$
     \log\frac{M+1}{m+g}\le2,\qquad
     13533M<100000(m+g).
$$

Consequently every list at a qualifying maximum has

$$
        100000 g>(13533K-100000b)t .                                \tag{2}
$$

In the stated range $b/K\le3/23$, giving the second fraction. At $K=16,24$ the fraction is $b/K=1/8$, giving the first. All these exclusions hold from exponent one. The onset in the theorems supplies nonvacuity. [Optimal.md](Optimal.md) sharpens the result on paper by deriving the attainable first denominator and asymptotic optimum for missed pairs.

## What is lost by keeping only individual choices

Here are two [Lean examples](proof/G28Examples.lean) with $t=p^e$ and $Kt\ge2^{17000}$. In each case the **exact projections** at endpoints $2,Kt$ are as follows.

| $K$ | $p$ | Sites tested | Possible selected subsets there |
|---|---|---|---|
| 16 | 1181 | $t,2t$ | All three nonempty subsets |
| 24 | 20107 | $t,2t,3t$ | All seven nonempty subsets |

For instance masks $\{1,3,4,5,8,14,15,16\}$ and $\{2,3,4,5,9,10,12,16\}$ demonstrate the first two alternatives for 1181. Requiring both omissions on that list is impossible. For 20107 even each pair of omissions is possible. Neither example is explained by the high row being identically empty. Removing the anchor permits $\{3,4,5,11,12,13,15\}$ or $\{7,9,12,13,19,20\}$ respectively as nonempty modular choices with no low cofactor. See [all example masks](a/scales.txt).

## Count and spacing

The survey domain has 58,808 pairs with $16\le K\le24,\ K<p\le65536$. The [two finite calculations](a/checked.txt) give the following disjoint counts.

| Observation | Pairs |
|---|---:|
| No mask even before excluding low indices | 9,612 |
| An anchored mask avoids all low indices | 41,199 |
| Some low index is common, no nonempty high row without the anchor | 3,094 |
| Some low index is common, a nonempty high row remains | 1,390 |
| No common low index, no nonempty high row without the anchor | 2,103 |
| No common low index, a nonempty high row remains | 1,410 |

Thus 7,997 qualify on 4,370 prime bases. Among the last 1,410 pairs, 1,012 permit **every** nonempty low choice, including 58 with three low sites. The extra classifications are finite computations. The total of 7,997 is also a [Lean count](proof/G28Count.lean) with [128 blocks](proof/G28Census.lean) checked in the kernel. The [reflected subset test](proof/G28Reflect.lean) is proved in both directions. The [conversion to maxima](proof/G28Multiplicity.lean) takes the least exponent reaching $X$ for each pair. The preceding power is smaller than $X$, so the result is below $pX$. Collisions cannot occur since $p$ is the greatest prime divisor, its valuation recovers $e$, and the quotient recovers $K$. The same argument at $(16,1181)$ gives the first theorem.

For [sharpness](proof/G28Spacing.lean), first bound *all* qualifying primes. Clearing (1) by $D=\operatorname{lcm}(1,\ldots,24)=5354228880$ gives a positive multiple of $p$ no larger than $\sum_{j\le24}D/j=20217344325$. Write $P=2^{35}$. A separate [negative screen](proof/G28Min.lean) through $\lfloor(1181K-1)/16\rfloor$, allowing even composite moduli coprime to $K!$, gives

$$
                1181K\le16p,\qquad p<P .                           \tag{3}
$$

The screen requires an anchored high mask at each tested modulus, a sufficient reason for failure of our test.

Fix $1\le a/b<1181$ with positive integers $a,b$, and any desired starting bound $X_0$. Set $B=4096b,\ A=1181B(X_0+1)$. For $0\le i\le(BP)^P$ record for every integer $2\le p<P$ the bin

$$
          \left\lfloor B A^i/p^{\lfloor\log_p A^i\rfloor}\right\rfloor < BP.
$$

Two records coincide. Their index difference $d$ is positive and $\le(BP)^P$. The normalised values in a bin are at least one and differ by less than $1/B$. Taking ratios, for $Y=A^d=1181B Z$ each $p$ has its own exponent $r$ with
$BY<(B+1)p^r,\ Bp^r<(B+1)Y$.
This is [integer pigeonholing](proof/G28Sync.lean).

Set $X=16(B+1)Z>X_0$. If $e<r$, (3) gives $Kp^e<X$. If $e\ge r$, then

$$
       Kp^e>\frac{16 B Y}{B+1}\ \ge\ \frac{aX}{b},
       \qquad a(B+1)^2\le1181bB^2.
$$

This proves the empty band. Using $a=1180,b=1,X_0+1=2^{18000}$ puts it above $12220d_0$ below. Since $A<2^{18024}$ and $d\le2^{47\cdot 2^{35}}$, the upper end is below $16Y<T$. The argument gives existence without enumerating $X$.

## Location relative to G27

Write $R=29\cdot1066001^{849}-1$, $d_0=1+2675\cdot2^{17000}\operatorname{lcm}(1,\ldots,320)$, and $T=2^{2^{4096(145\cdot2^{400000000000})^{10}}}$. The [locations in Lean](proof/G28Location.lean) use the explicit integer multiplier of $2^{17000}$. [The arithmetic check](a/scales.py) computes it from the least common multiple. The second test interval is just a slice ending at $2^{34000}<T$.

| Strict interval | Exponents for $16\cdot1181^e$ | Exponents for $24\cdot20107^e$ | Distinct maxima from the 7,997 pairs |
|---|---:|---:|---:|
| $R<M<12196d_0$ | 1666–1713 | 1190–1223 | 260,502 |
| $12220d_0<M<2^{34000}$ | 1714–3331 | 1224–2378 | 8,870,129 |

The last column is a [separate integer computation](a/scales.txt), using two exponent searches per pair. Membership in the intervals refers to the ranges left by the G27 joined result. The two windows are historical benchmarks, fixed before the additional G29 intervals. Some individual exclusions may overlap older ones. The new conclusions concern attainability, magnitude of loss and uniform spacing, regardless of any such overlap.
