# The last composite in an empty group

**A sufficient test using one composite and smaller prime divisors at the same integer.** On the paper estimates below, two parts of the original empty-group sum contribute less than **.001345** and **.001**. An upper bound of **.0405** for the remaining signed part would suffice. It is open.

Keep the actual progression, the weight, the common reservation and the full signed [score](../credit/Score.md). Use [the original notation](Comparison.md) for weighted sums. Thus $m=\mathcal E 1$, $H=11t$ counts all prime hits with weights, $C$ is their number in the current group, $Y$ its sum of scores and $\mu=\mathcal E Y/t$. Write $\ell_i$ for the **least** prime factor of $T_i(n)$, also on primes. The $\ell_i$ are distinct within a group since two labels cannot share a prime. Each prime value is greater than $X$, while every composite has $\ell_i\le X^{.500001}$.

Take $z=X^{1/21}$. Let $N$ count the values without a prime factor at most $z$. For a label $j$ define the event
\[
  A_j=\{z<\ell_j,\ T_j\ \text{composite},\
        \text{every other label in the group has a prime divisor below }\ell_j\}.
\]
Write $\Omega$ for the number of factors counted with multiplicity. The open estimate is
\[
 \boxed{\displaystyle
 R=\mathcal E\sum_{j:\ 2\le\Omega(T_j)\le8}
          1_{A_j}\left(1-\frac{Y}{t}\right)\le .0405 .}                 \tag{1}
\]
The test of the other labels in $A_j$ uses only divisors smaller than this one specified factor. There is no primality test left on any partner. On the event in (1) every score can use the original composite rule. The requirement that every partner have a small enough divisor is essential. Treating them independently would change the problem.

## 1. Exact partition

In a group with $N=0$, every value is composite and has score zero. If $N>0$ and $C=0$, the unique maximum of $\ell_i$ gives exactly one $A_j$. Conversely $A_j$ implies $N>0$ and $C=0$. Consequently
\[
 \Theta=\mu-m+\mathcal E 1_{N=0}+R+
             \mathcal E\sum_{j:\Omega(T_j)\ge9}1_{A_j}(1-Y/t).           \tag{2}
\]
The denominator and the selection are unchanged. The group score can be negative, so bounding just the frequency of the last event would be unsafe.

[The sieve calculation](Survival.md) proves the count estimates used below. It uses ordinary divisor counting for the first term and the [single-label distribution estimate](Short.md) for a product of primes when a label is specified. The analytic inputs and their application still need review and formalization. No distribution theorem for a pair of primes or independence between labels is assumed. [The checker](checks/pivot.py) uses rational bounds for the numerical parts.

## 2. Elimination before scores begin

For $h=4,5,6$ let $N_h$ count labels with no prime factor through $X^{h/84}$, ignoring the possible reserved prime in these three counts only. Thus $N=N_4$ unless a label is divisible by the reservation. Put $K=k/11$, $d=J^2/(\rho V I)$ as in [Mask](Mask.md), and
\[
 x_h= K d V\prod_{p\le X^{h/84}}(1-1/p),\qquad x=x_4.
\]
We have $37.5<x<37.7$ and $|x_h/(4x/h)-1|<10^{-100}$. Below, this error is included in the allowances for the moments.

For $b=0,1,2,3,4$ the falling factorial satisfies
\[
 |\mathcal E(N_4)_b-x^b|\le 2\cdot10^{-7}x^b .
\]
At $b=0$ use the stronger mass estimate in Mask §2 before rounding to (5). At every nonnegative integer $a$,
\[
  1_{a=0}\le Q(a)=\frac{(a-32)(a-33)(a-45)(a-46)}{2185920},
\]
since each consecutive pair has nonnegative product and $Q(0)=1$. Its coefficients on $(a)_b$ are
\[
 c=(1,-7/69,13/3312,-5/72864,1/2185920).
\]
This bounds the mass of $N_4=0$ by $\sum_b(c_b+2\cdot10^{-7}|c_b|)x^b$. Translate to powers of $x-37.5$ and retain the positive coefficients at argument $.2$. This gives less than $.00134498$.

The reservation affects at most one label. Its total event mass is at most $2K/p_*$ by direct counting with the two short rows, as in [Crossing](Crossing.md). Since $p_*>k^2$, the actual mass of **$N=0$ is below $.001345$**.

## 3. Final composites with at least nine factors

We may omit groups touched by the reservation or containing a repeated factor above $z$ for a cost below $10^{-500}$ in this part. Use the preceding mass estimate and [Mask §2](Mask.md) for the union of the repeat events. On an empty group $Y/t$ equals the normalized composite sum $Z$ of [Partners](Partners.md), with $\mathcal E(Z-1)^2<3.05$. Apply Cauchy to the exceptional set. All estimates for upper bounds on nonnegative counts below can include the exceptional groups again.

Let $W_a(j)$ indicate a squarefree product of at least nine prime factors, all above $X^{a/84}$, at label $j$. From the single-label integration in Survival,
\[
 \mathcal E\sum_j W_a(j)<m_a,\quad
       (m_4,m_5,m_6)=(.003086,.000381,.000035).
\]
Split by $4/84<\log_X\ell_j\le5/84$, then $5/84<\log_X\ell_j\le6/84$, then above $6/84$. In the first two cases $A_j$ forces $N^{(-j)}_{a+1}=0$, where the superscript removes label $j$. Thus overcounting by $W_a(j)$ is legitimate for the nonnegative prices below, even if a product in a later band is counted twice.

Given $W_a(j)$ use the original weights, normalized on that event with that label and group fixed. For $L_h=N_h^{(-j)}$ and $u_h=4x/h$, [Survival](Survival.md) gives
\[
 |\mathbf E L_h/u_h-1|<e_1,\qquad
 |\mathbf E (L_h)_2/u_h^2-1|<e_2 .
\]

| $h$ | $e_1$ | $e_2$ |
|---:|---:|---:|
| 4 | .0000001 | .000125 |
| 5 | .000002 | .0128 |
| 6 | .000035 | .1155 |

In particular $\mathbf E(L_h-u_h)^2/u_h^2\le (1+e_1)/u_h+e_2+2e_1$. This gives $\mathbf E(L_4-x)^2<39$. The probability of $L_{a+1}=0$ is below $q_a$ for $q_4=.0465$ and $q_5=.157$. Put $q_6=1$ with no further condition for the last band. The conditional expectation of $N_4$ times the indicator of the corresponding necessary condition is bounded by
\[
 r_a=38.7 q_a+\sqrt{39q_a}\quad(a=4,5),\qquad r_6=38.71 .
\]
Indeed $N_4=1+L_4$ here. Apply Cauchy to $L_4-x$ on that condition, or use the first moment for $a=6$.

To control the negative charge, use $(-f)_+\le .12\cdot1_{\ell_i>z}+(-f-.12)_+$ for each score. The [extra integral](Marginal.md) gives $\mathcal E\sum_i(-f(T_i)-.12)_+/t<.000214$. Charge it just once because the $A_j$ are disjoint. Use $N_4$ for the rest. This bounds the contribution of all final composites of length at least nine from above by
\[
 10^{-500}+.000214+\sum_{a=4}^6 m_a(q_a+.12r_a/3.187)
                  <.000992<.001 .                                     \tag{3}
\]
No absolute bound of this size on the signed sum is needed.

## 4. Consequence

By (2), [the checks](checks/pivot.txt) and [the one-label bounds](Marginal.md), **if** (1) holds then
\[
  \Theta\le .999132-.99999+.001345+.001+.0405=.041987<.042 .
\]
This is a conditional implication. The main unresolved part is now supported on a single specified product of two through eight primes in each contributing group. The other labels can have any number of prime factors. A group reaching this part can carry a deficit of either sign. The smaller-divisor conditions on all the other labels remain unpriced.

An alternative [centered test](Crossing.md) uses a prime hit in place of this last composite. The two sufficient allowances are for different sums. They cannot be added together.

[Research Workspace](rw/pivot.rw) checks the arithmetic under [the stated premises](rw/pivot.json). [Lean](formal/PIVOT.md) checks the characterization by a unique maximum, (2), the conditional bound and the consequences for payment and separation. All three numerical bounds on the parts in (2) remain assumptions in that formal result.
