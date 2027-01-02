# Stopping the divisibility expansion at the first large product

**What has been proved on the actual integers.** In the centered deletion test all fixed divisor terms through $X^{.474}$ together cost less than $10^{-1000}$ under [the short transfer](Short.md). Each remaining term can be stopped when its product first exceeds that cutoff. Its explicit divisor product is at most $X^{.974001}$. Including the short square gives exponent below one. The term can still depend on the marks at smaller primes. This dependence and the prime condition on the chosen label prevent an immediate complete-cycle calculation. The numerical bound in (6) is open.

Use the original common argument and the [notation of the deletion test](Deletion.md). For a fixed deleted index $i$ consider only the other labels in its group, with the marks
\[
 S=\{(j,p): j\ne i,\ p\nmid W',\ p\le X^{.500001},\ p\mid T_j\}.
\]
Every prime has at most one owner. At a subset $A\subseteq S$ let $A_j$ be the primes marked on $j$ and $L(A)$ the number of remaining labels with $A_j$ empty. Give an empty label composite score zero. On a nonempty label apply the **signed composite formula** of [Score](../credit/Score.md) just to $A_j$, even if a singleton. As in [Switch](Switch.md) fill the high gaps at indices 11 through 21. Denote this score by $b(A_j)$, keeping zero if any factor has no assigned index. Cap the absolute value at $10^{12}$ on formal inputs outside the original domain. Define
\[
      \Psi(A)=h(L(A))\left(\sum_j b(A_j)/t-1\right),\qquad
      \partial_D\Psi(A)=\sum_{E\subseteq D}(-1)^{|D|-|E|}\Psi(A\cup E)
                                                                       \tag{1}
\]
for disjoint sets $A,D$. At a genuine value, at most one factor can exceed the mark cutoff since $1+.000001/k<2(.500001)$. Such a factor has index at least 11 after filling gaps and makes no contribution to any nonconstant term of the score. Every composite has a factor within the cutoff. Thus $\Psi(S)$ gives the true test $F_i$ except for the three corrections below.

## Cost of using sets of primes

Write $G$ for the number of partner candidates in the whole group that can have their score changed by filling gaps. Use a majorant counting products with 2 through 20 primes, all above $X^{1/21}$ and one in a filled gap. This majorant may ignore repeated factors. To bound its mass first allow repetitions in ordered tuples and divide by the factorial of the length. For distinct factors the full contribution is one. We account for repeats separately below. The single-label integral in prime units is below $10^{-65}$. In original log coordinates use a gap length at most $3\cdot10^{-100}$, at most 11 gaps and at most 20 choices each of slot and length. Eliminate another slot, use denominator bound $21^{20}$ and bound all remaining free intervals by 1.1. The fixed-bin transfer of [Marginal](Marginal.md) has an absolute error below $10^{-100}$ for indicator weights. At the larger modulus in (2) of [Partners](Partners.md) the product-box proof also has error below $10^{-70}d^2$ after normalization, by retaining the exponential error in place of $10^{-8}d^2$. The same Cauchy calculation, now for the count of distinct-factor gap candidates, gives $\mathcal E G^2<10^{-55}$. Since $\mathcal E(C+\lambda)^2<120$ by [Square](../credit/Square.md) and Mask, the change in the centered test is bounded by
\[
              \frac{.301\cdot10^{12}}{t^2}\sqrt{120\cdot10^{-55}}
                 <10^{-12}.
\]

Repeats above $X^\eta$ have mass at most $kX^{-10^{-9}}$ on taking the union over labels, by Mask §2. Even the crude pointwise bound $10^{14}k^2$ for the absolute integrand of the difference makes this negligible. On labels with a marked prime at most $X^\eta$ the score already vanishes and the value is composite. Repeats at these primes do not require an estimate.

If a reservation is present let $E_*$ be the event that $p_*$ divides a label in the group. It affects at most one label. Write $N=\sum_j B_j$ over the whole group. Then $C+\lambda\le 2N$, and for either test the sum of absolute composite scores is at most $10^{12}(N+1)$, since only the affected label can be erroneously included. By [Mask §2](Mask.md), adjoining the one reserved root by ordinary residue counting,
\[
        \mathcal E [(N+1)^2 1_{E_*}]\le 10^{24}K/p_*,\qquad K=k/11 .
\]
Indeed omit the reservation in all upper block factors and impose just that extra root. Its factor in the complete cycle is $1/p_*$, independent of the polynomial. For one or two selected distinct labels the bounds are $2Ld/p_*$ and $2(Ld)^2/p_*$ before summing, and the constant costs $2/p_*$. The extra exponent is below $10^{-12}$ and all rounding errors fit these bounds. Use $LdK<4\cdot10^8$. This calculation never applies prime distribution at a modulus containing the reservation. Since $p_*>k^2$ the reserved contribution is below $10^{-1000}$. In particular the sum of the three corrections is below $10^{-11}$.

## The exact stop rule

Let $B=X^{.474}$ and $d(D)$ be the product of the primes in $D$. Order the marks by their primes. For nonempty $D$ let $p_D$ be its least prime. Put $S_{<p}=\{(j,q)\in S:q<p\}$. We have
\[
 \begin{split}
 \Psi(S)&=A_i+T_i^*,\\
 A_i&=\sum_{D\subseteq S,\ d(D)\le B}\partial_D\Psi(\varnothing),\\
 T_i^*&=\sum_{\substack{D\subseteq S\\d(D)>B,\ d(D)/p_D\le B}}
                   \partial_D\Psi(S_{<p_D}).                           \tag{2}
 \end{split}
\]
To verify this, expand $\Psi(S)$ into its differences at the empty set by subset inversion. Each subset of product above $B$ has a unique shortest decreasing prefix $D$ that exceeds $B$. The remaining marks in that subset are an arbitrary subset of $S_{<p_D}$. Summing their differences translates the evaluation point from the empty set to $S_{<p_D}$, proving (2). In particular boundary equality belongs on the short side.

Every short coefficient is fixed by the marked factors before evaluating the progression. Its magnitude is at most $2^{|D|} k^3$, by the cap in (1). Thus [Short](Short.md) applies to $A_i$, even when the marks are on many different labels. For the second sum,
\[
   X^{.474}<d(D)\le X^{.474+.500001},\qquad
   X^{.025}d(D)\le X^{.999001}.                                      \tag{3}
\]
The latter bound covers the two rows of $P$ and the selected primes only.

## Which terms vanish

Let $A=S_{<p_D}$, $R$ be the owners in $D$, $r=|R|$, $n=L(A)$ and $Z_A=\sum_j b(A_j)/t$. Define
\[
 H(n,r)=\sum_{v=0}^r(-1)^v\binom rv h(n-r+v)\qquad(0\le r\le n).
\]
Write $J(E)=1$ if $A_j$ is empty for every $j\in E$, zero otherwise. A term below with $J=0$ is omitted without evaluating $H$. With
$b'_j=\sum_{E\subseteq D_j}(-1)^{|D_j|-|E|} b(A_j\cup E)$, we have
\[
 \begin{split}
 \partial_D\Psi(A)
  ={}&(-1)^{|D|-r}J(R)H(n,r)(Z_A-1)\\
  &+\frac1t\sum_{j\in R}(-1)^{|D|-|D_j|-r+1}
   J(R\setminus\{j\})H(n-1_{A_j=\varnothing},r-1)b'_j.              \tag{4}
 \end{split}
\]
In the first term any mark at an already nonempty owner has no effect on $L$. At a new owner all nonempty subsets have the same effect, decreasing $L$ once. Summing their signs gives $(-1)^{|D_j|-1}$. For the score change at label $j$ only nonempty subsets at $j$ contribute and their change of count is fixed. Repeat the calculation on the other owners. This proves (4).

Consequently a crossing term is zero if **two** touched labels already have smaller marks. It is zero even for one such label when that label has a smaller unassigned factor. In particular if $p_D\le X^{1/21}$ every touched owner of a surviving term has no mark below $p_D$. Its least mark can lie above $p_D$ without being selected. For instance, at log sizes .04 on one owner and .045 and .45 on another, selecting .04 and .45 crosses .474 and skips .045. Also
\[
 H(n,r)\ge0,\qquad \sum_{r=0}^n\binom nr H(n,r)=h(0).                \tag{5}
\]
Indeed each $(c+1.4)^{-j}$ in $h$ is the integral of $x^{c+1.4-1}(-\log x)^{j-1}/(j-1)!$ on $(0,1)$. Taking differences changes the factor $x^n$ to $x^{n-r}(1-x)^r$ and the sum is the binomial formula. Equation (5) counts each owner set once. It cannot be applied as if there were only one possible set of prime marks per owner.

## Remaining estimate

By (1) of Partners it is sufficient to prove
\[
          \frac1t\mathcal E\sum_i (I_i-p_i B_i)\,T_i^*\le .00834.       \tag{6}
\]
Here $T_i^*$ denotes the stopped sum in (2), unrelated to the linear form $T_i$. Neither its signs nor the conditions on smaller primes in (4) may be discarded without cost. This reduction removes the fixed short terms exactly up to the stated transfer error. It does not supply cancellation of (6).

[The checker](checks/crossing.py) verifies the exponent and gap allowances. It also evaluates (2) and (4) separately for 2,430 small marked-set examples, including repeated owners, signed score changes and products on the boundary. [The results](checks/crossing.txt) are checks of the algebra only.

[Research Workspace](rw/crossing.rw) checks the affine implications of the three proposed bounds. [Relaxing the open bound to one](rw/unpriced.rw) fails the implication for the original target. The latter test is over a numerical domain and supplies no arithmetic counterexample.
