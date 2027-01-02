# Joint counts of labels surviving a prime cutoff

Here we derive the moment inputs to [the last-composite test](Pivot.md) for the actual progression. The unconditional count through four labels uses the short-row estimates and elementary divisor counting. The count with one prescribed product of primes uses the ordinary residue-class discrepancy of [Fixed](Fixed.md) and [Short](Short.md), with the same exception removed. These are paper inputs. A complete-cycle expectation is an auxiliary calculation of a main term.

Use $V=\log X$, $y=X^{10^{-8}}$, $z_h=X^{h/84}$ and the notation of [Mask §1](Mask.md), with $Y$ there replaced by $y$. Let $N_h$ be the number of labels in a group free of factors through $z_h$, ignoring the possible reserved prime. Use $K=k/11$ and $x_h=KdV\mathcal M(z_h)$, with $\mathcal M$ the reciprocal prime product in Mask. Let $W_a(j)$ be the event of a squarefree product of at least nine primes above $z_a$ at one specified label $j$, $a=4,5,6$. We will work in two cases.

* Without a specified label take $h=4$ and $b=1,2,3,4$ other distinct labels. Use exponent $D=.972$ for divisors built from primes above $y$.
* Given $W_a(j)$ take $h=4,5,6$, $b=1,2$ distinct labels other than $j$, and $D=.473$.

$D$ here is a log-size budget, unrelated to the slope. Put $c=0$ or $1$ according as there is no specified label or one. For each prime in $(y,z_h]$ a hit is divisibility on one of the $b$ labels. At most one root can occur. In the complete-cycle main term the hit probability is $b/(p-c)$. The case $c=1$ uses the unit classes of the specified label.

## 1. A finite recursion giving upper and lower divisors

In this paragraph allow any cutoff $z\le z_h$ and remaining exponent $0\le D'\le D$. Write $s=D'/\log_X z$. Let $S(z)$ be the indicator of no hit on $(y,z]$. The definition may also use a strict upper endpoint. Write $w(z)$ for the product of $1-b/(p-c)$ in that range. If the range is empty use the exact constant one. Otherwise the identity using the first hit is
\[
        S(z)=1-\sum_{y<p\le z} 1_{\text{hit at }p}\ S(p^-).            \tag{1}
\]
Use lower children for an upper polynomial, upper children for a lower polynomial, with remaining exponent $D'-\log_X p$. A lower node may instead stop at the zero polynomial. Do so if $s<2$ or if its certified error allowance below equals one. Upper nodes are needed only at $s\ge1$. These rules are pointwise valid by induction on the number of primes. Every selected product is squarefree with log size at most $D'$ and occurs in just one decreasing order, with coefficient of magnitude at most one before assigning owners.

Let $E^\pm(s)$ bound the main-term error at either sign divided by $w(z)$. For the lower zero stop use $E^-=1$. At a continuing node the bound required by (1) is at most
\[
 \sum_{y<p\le z}\frac b{p-c}\frac{w(p^-)}{w(z)} E^\mp(v-1),
                         \qquad v=D'/\log_X p\ge s .                  \tag{2}
\]
The hit at $p$ is independent of all smaller primes **in the complete cycle**. This justifies the recursion for the errors there. Its use with the true weights is justified separately below.

## 2. A check of both errors

For $H_0=20$, take piecewise constant bounds $e^\pm_i$ on $[i/H_0,(i+1)/H_0)$ through $s<100$. At $s\ge100$ use $2^{-\lfloor s\rfloor}$ for both. For grid index $j=\lfloor H_0s\rfloor\ge H_0$ the expression in (2) is at most
\[
 \frac{1}{j^b}\left(
 \sum_{i=j}^{100H_0-1}
   (1+10^{-12})\frac{b(i+1)^b}{i}e^\mp_{i-H_0}
  +\frac{3b[H_0(101)]^b}{100}\,2^{-99}\right).                       \tag{3}
\]
Indeed $w(p^-)/w(z)\le(1+10^{-15})(v/s)^b$ by taking logarithms and using [the reciprocal-prime bound](Mask.md) and the square tail. On a grid interval of $v$ the sum of $1/(p-c)$ is bounded by $\log((i+1)/i)+O(1/\log y)$, also if only part is used. The interval endpoints in prime size have log ratio at most $(i+1)/i$ after taking one logarithm of each endpoint. The additive error is below $100/\log y$ including both endpoints, by the same estimate. Since $v\le10^8$ the indicated relative padding of $1/i$ suffices.

For the tail use unit intervals starting at integers $n\ge100$. Each contributes at most $(1+10^{-12})b(n+1)^b2^{1-n}/(ns^b)$ provided the grid for $99\le s<100$ also obeys $2^{-99}$. The ratio of successive terms is at most $3/5$, so the factor three in (3) suffices. For $s\ge100$ start instead at $n=\lfloor s\rfloor$ to see that (2) is at most $2^{-n}$, since $6b(1+1/n)^b/n<1$ with room for the padding.

[The integer checker](checks/pivot.py) constructs the arrays in units of $10^{-44}$ by rounding every division up. At a lower node the minimum of one and the expression in (3) is allowed for $s\ge2$. The discrete update below $s=2$ uses one. At an upper node it uses the full expression. The checker verifies that the arrays dominate their updates and obey the bound on the last grid interval. The construction needs no assumption that the iterations converge. For a lower entry chosen equal to one, use the zero stop even if an update could do better. The resulting arrays are valid by the finite induction in §1.

For $D=.972$ and $h=4$ the maximum over both signs and all four dimensions is below $8.35\cdot10^{-8}$. For $D=.473$ the bounds vary by $b,h$. [The output](checks/pivot.txt) gives each one before the small-prime and normalization allowances.

## 3. Reattaching the short rows and the actual progression

Below $y$ apply the block polynomials of Mask §2 for the $b$ labels with $d_j=4096+2j$, omitting the reservation throughout. When $c=1$ the prime factors of the specified product exceed $y$, so the corresponding indicators in $P$ vanish. The complete-cycle measure below $y$ is conditioned on avoiding that label's root. Thus each forced hit on another label costs $1/(p-c-b)$ relative to no hits on all $b$. Above the wheel cutoff these reciprocal sums over a block are below one. The probability of no hits through $z_h$ on the $b$ labels in the complete cycle, under that conditioning, equals
\[
     \left(\frac{\mathcal M(z_h)}{\rho}\right)^b (1+\epsilon),
                   \qquad |\epsilon|<10^{-100}.
\]
This follows from the square tail above the wheel and $p_*>k^2$ when a reservation is present. Omitting it whether below or above the wheel costs a relative factor at most $(1-1/p_*)^{-4}$.

On the no-hit event up to $y$ the conditional expectation of $P^2$ is $A_{b+c}$. Write $M_r=J^{2r}I^{k-r}$. The bounds of Mask (2) and (3) apply through $r=4$ with
\[
 |A_r/M_r-1|<10^{-8},\qquad
 E_0(P^2\mid\text{specified sets of hits, }u\text{ in all})
                \le1.00001\cdot9^u M_r .
\]
In the proof there, allow eight selected coordinates across the two rows. The margin $.0125-.0124901-8\cdot10^{-14}$ still exceeds $.000009$, so the same variance bound suffices. Repeated primes in the matched reference cost at most $(k+8)^2\sum_{n>Z_{\rm wheel}}n^{-2}$ in relative units. For $r\le4$ each local unmatched expectation differs from its reference by at most $20/p^2$ from the root probabilities $1/(p-r)$. The relative error after removing these primes is at most $\prod_{p>Z_{\rm wheel}}(1+20(k+1)^2/p^2)-1<10^{-9}$. At a forced prime a fixed owner still gives at most $2+(k-1)/p$ per row. The case of a prescribed product is included by giving that label no hits.

The total error in the small block calculation is below $10^{-100}$ relative to the main term. For instance the absolute contribution of any nonempty contributing block is bounded, after the common factor $1.00001 M_{b+c}$, by $\sum_{u>d_j}144^u/u!$. This allows four owners, absolute binomial sums and the forced-hit bound. Each sum is below $2\cdot10^{-4096-2j}$ by $u!\ge(u/e)^u$. Sum over at most four choices of designated label per block in the lower corrections and use the product of one plus the errors on all other blocks. These block estimates include $P^2$.

For the two ranges of primes write $L_i\le S_i\le U_i$ for their pointwise polynomials and indicators. Multiply the upper polynomials for an upper estimate. For a lower one subtract $(U_1-L_1)U_2+U_1(U_2-L_2)$ from their product. This is valid since $0\le S_i\le U_i$. The two ranges factor in the complete cycle and all tested primes of $P$ are in the smaller range. Thus the errors in §2 suffice with less than $10^{-90}$ additional relative cost, besides the error for $A_{b+c}$.

The expanded modulus away from the fixed progression has exponent at most
\[
             .025+b(8197\cdot10^{-8})+D.
\]
For $c=0$ this is below $.998$. By the Chinese remainder theorem the endpoint error is at most one for each compatible term. At a squarefree union modulus $q$ the sum of absolute coefficients is at most $10^6(1+V)^{2k+2}(10^9 k)^{\omega(q)}$. Indeed each selected prime can occur on either row of $P$, and in its own block or in the decreasing recursion, with a single compatible owner. In all small block lower corrections there are at most $8V$ choices of the designated block and label. Unselected reciprocal factors cost at most $J^k$ for each row by monotonicity as in Mask. The large-prime coefficients have magnitude at most one for a given list of primes and owners. All primes exceed the wheel cutoff, so the last factor is at most $q^{1/(10k)}$. The sum of rounding errors divided by $N_0 I^k$ is below $X^{-.001}$, negligible even against $k^{-4}$.

For $c=1$ the exponent is below $.499$. For a specified label $j$, each compatible term places $T_j$ in a single reduced class modulo $F_j q$, with $F_j=(D_{\rm slope}/c_j)W$. This uses the actual relation $c_j T_j-c_i T_i=h_j-h_i$ on the full sample. The prime $p_*$, if present, is absent from this modulus. Use (2) of [Short](Short.md) for the indicated product count. More explicitly take ordered tuples with all primes above $z_a$ and weight the length $r$ by $1/r!$, for $9\le r\le\lfloor84/a\rfloor$. This includes every possible length since $\log_X T_j\le1+.000001/k$. Both factors of the split in [OneLargeCount](../alternate/correlation/OneLargeCount.md) exceed $X^{1/21}$. The fixed cut and these lengths are covered by the same product-box and repeat estimates as the rough indicator of Short, omitting the unneeded lengths. The coefficient bound above is absorbed by $\tau(F_j q)^{16k}$ times $10^6(1+V)^{2k+2}$. Hence after normalization the discrepancy is bounded by $\exp(-.15V^{.1})$ as there. The main coefficient is the unrestricted count on the image interval divided by $\varphi(F_j)$, multiplied by the complete-cycle expression with unit classes. It is the same coefficient at $b=0$, so it cancels on conditioning. The normalized mass at $b=0$ is greater than $10^{-6}/k$ by §4 and Mask §4. These errors are negligible even after the division and summing all ordered choices of partners.

Thus the single-tuple main term for the survival probability is $(dV\mathcal M(z_h))^b$ in either case, prior to the factors $A_{b+c}/M_{b+c}$ and, only for $c=1$, division by $A_1/M_1$. For the unconditional expectation this statement uses the original unnormalized brackets. Sum over $(K-c)_b$ ordered choices. Replacing $(K-c)_b$ by $K^b$ costs a relative error below $10^{-100}$. With $e$ the upper allowance in §2 for either sign, the relative error in the resulting factorial moment against $(4x/h)^b$ is at most
\[
          (1+e)(1+11\cdot10^{-9})/(1-11\cdot10^{-9})^c-1 .
\]
This dominates the lower error as well. The checker compares it with every allowance in [Pivot](Pivot.md).

## 4. Scale and single-label normalizations

The unrestricted total for all lengths above the cut $1/21$ on the unit simplex is between $11.790649154904$ and $11.790649154905$ by [the marginal calculation](checks/marginal.txt), summing the indicator rather than the score. It equals $21w(21)$ for the function $w$ of Mask §3 by the same convolution identity. The bound $|w(21)-e^{-\gamma}|\le1/22!$ and the reciprocal product estimate there give
\[
  11.79064<V\mathcal M(z_4)<11.79066,\qquad
  \left|\frac{h\mathcal M(z_h)}{4\mathcal M(z_4)}-1\right|<10^{-100}.
\]
In [the G41 harmonic bounds](../Theorem.md) substitute the endpoints $2828,2831$ in the increasing lower and upper expressions. This gives $35<kd<35.122$ with enough precision for $3.187<t<3.194$ on using $|H/(kd)-1|\le10^{-5}$, and $37.5<KdV\mathcal M(z_4)<37.7$.

For $W_a(j)$ integrate a single slot interval $[a,84]$ at total 84 with the [marginal convolution](checks/marginal.py). Divide the contribution of length $r$ by $r!$ and sum from nine through $\lfloor84/a\rfloor$. At the unit total only the interior volumes count. Both degree checks give the following upper bounds, with each lower bound greater than $10^{-6}$ with room for a $10^{-8}$ error.

| $a$ | Upper integral in prime units | Upper weighted count per group |
|---:|---:|---:|
| 4 | .000965985543 | .003086 |
| 5 | .000118964121 | .000381 |
| 6 | .000010661445 | .000035 |

Use [the same transfer](Marginal.md) at $q=1$ with this slot restriction instead of the score. Scaling by $\xi$ moves the endpoints by less than $10^{-98}$ as there. Even at length 21 the strip bound by $21^2\cdot22^{21}\cdot10^{-98}$ is below $10^{-60}$. The resulting mass at the specified label, divided by its prime mass, differs from the integral by less than $10^{-8}$. Multiply the upper endpoints with this allowance by $t\le3.194$ for the last column. No agreement of joint factor profiles was used.
