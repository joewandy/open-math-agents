# Switching to the complement in a single prime test

**Partial paper result.** On the original reserved progression an upper proxy for the score on *every* prime, each semiprime with at least one factor of log size at most $.474$ and a large part of the composites can be replaced by one short sum of divisibility tests. The remaining contribution from at most three or at least 107 factors costs less than $.00175$ in an upper bound for $\Theta$. This statement uses the one-label distribution and scale inputs from [Removal](../alternate/reserve/Removal.md) and [Score](../credit/Score.md). It does not establish $\Theta\le .042$.

There is also a separate condition sufficient for the desired allocation. An upper bound of $.25$ for the single signed sum in (8) would suffice. Only **one** label in the pair carries a remaining factorization and the other is tested for primality. All factorizations in this remaining sum have at least four prime factors and no prime exceeding $X^{.526001}$. This is different from testing the product of two such remaining scores. No estimate of (8) strong enough to conclude is proved here. Section 6 gives a simpler one-sided test using the earlier nonnegative scoring rule.

Throughout, use [Square](../credit/Square.md) and the definitions of [G41](../Theorem.md). In particular $[P^2 G]=\langle G\rangle$ uses the original common argument $n$, the same reserved prime, and $N_0 I^k$ in the denominator. Let $I_j=1_{\rm prime}(T_j)$, $C_g=\sum_{g_j=g}I_j$, $U_g=1_{C_g>0}$, $H=\langle\sum I_j\rangle$, $O=\langle\sum U_g\rangle$, $J_C=\langle\sum C_g^2\rangle$. Use $d=J^2/(\rho VI)$, $T=kd$, $35\le T\le35.122$, $1-10^{-5}\le H/T\le1+10^{-5}$. The letter $D$ below denotes a score. Use $D_{\rm slope}$ for the fixed integer in the original construction.

## 1. A divisor sum designed from the actual score

Put $Y=X^\eta$ with $\eta=10^{-8}$ and $L=.474$. Call $t$ eligible when it is squarefree with every prime exceeding $Y$. Start with the signed score $f$ of [Score](../credit/Score.md). For indices $j=11,\ldots,21$ only, use the contiguous intervals $((2j-1)/42,(2j+1)/42]$. Thus we fill the tiny gaps above $1/2$. All lower bins keep their original endpoints. Call the resulting score $f^*$ and put $\Phi(t)=\max(f^*(t),0)$. The original $f$ is zero if any gap was filled at the value in question, so $\Phi\ge f$ pointwise. Both scores have value $1/3$ on primes. Filling these gaps ensures that a largest prime with log size above $.526001$ really is assigned. The cost in the one-label mean is checked in §3.

For a set $A$ of prime factors above $Y$, apply the **composite formula** in Score with these modified high bins to the members of $A$, including when $A$ is empty or a singleton. Denote its nonnegative part by $G(A)$, taking zero if any prime of $A$ is unassigned. Thus $G(\varnothing)=1/3$. The constant and the integers $c_q$ are those in the second line of [the dual table](../credit/checks/dual.txt). Set
\[
 b(A)=\sum_{B\subseteq A}(-1)^{|A|-|B|}G(B),\qquad
 D'(t)=\sum_{\substack{a\mid t,\ a\le X^L\\a\ {\rm squarefree}\\p\mid a\Rightarrow p>Y}}
 b(\{p:p\mid a\}),\quad D=1_{\rm eligible}D'.
 \tag{1}
\]
Here the product cutoff uses actual primes. There is no rounding in this cutoff. An unassigned prime in $A$ simply changes the sign of $b$ on the other primes. At most nine assigned primes can occur in a summand because each exceeds $X^{1/21}$. Consequently $|b(A)|\le10^5 3^9<2\cdot10^9$ using the coefficient bound in Score, even if $A$ also contains many unassigned primes. For the tail estimate we use the sharper bound $|b(A)|<.633$. Indeed the assigned indices have total lower cost $\sum_i\max(2,2i-1)\le\lfloor42 L\rfloor=19$. The 168 allowable multisets including the empty one were checked by exact subset inversion in [the arithmetic check](checks/switch.py). The largest magnitude is below $.632784$.

Suppose a prime factor $p$ of an eligible $t$ has $z=\log_X p>.526001$. Its complementary product $t/p$ has log size at most $L$. All subsets of its primes occur in (1), and none involving $p$ can occur. Subset inversion therefore gives $D(t)=G(\{q:q\mid t/p\})$. This is exactly $\Phi(t)$, since $p$ has an index above 10 and cannot affect the score. For a prime $t$ the empty set gives the correct value directly. On ineligible values both sides vanish.

Write $\Delta=\Phi-D$, split into $\Delta_{\le3}$ on at most three factors and $\Delta_{\ge4}$ on all other values. We have proved
\[
  \operatorname{supp}\Delta_{\ge4}\ \subseteq\
  \{t\ {\rm eligible}:\ \omega(t)\ge4,\ P^+(t)\le X^{.526001}\}.
  \tag{2}
\]
More precisely $\Delta$ vanishes if the largest factor has log size above $L$ and the complement has size at most $L$, provided the largest factor has index above 10. In this situation its size is at least $1-L$ so the last provision is automatic.

## 2. The price on two and three factors

In prime units the positive part of $\Delta_{\le3}$ has one-label integral below $.00171$, and the negative part has integral below $.000936$. Here the density for ordered sizes $x\le y\le z$ at total $\xi$ is $dx\,dy/(xyz)$ with $z=\xi-x-y$, and similarly $dx/(xy)$ for pairs. Use the actual endpoints $1\le\xi\le1+k^{-100}$ of Removal. In this subsection the calculation can ignore the slivers of width below $2\cdot10^{-100}$ at the lower endpoints of the bins. Their entire contribution is below $10^{-50}$. Indeed there are at most 63 choices of a bin and coordinate, all sizes exceed $\eta$, the density is at most $\eta^{-3}$ and the absolute score difference on three primes is below $10^{12}$. One can eliminate a different coordinate from the one in the sliver. Keep the full range $x\le1/21$ as unassigned.

Write $\beta_i=c_{(i)}/(3c_\varnothing)$ and $\beta_{ij}=c_{(i,j)}/(3c_\varnothing)$, zero beyond degree 10. The following explicit bounds use just the two coefficient blocks in the dual table. In zero-based order the ten singleton entries are
$1,3,6,11,18,29,44,66,96,138$ and $3c_\varnothing=948727907511$. All $1/3+\beta_i$ are nonnegative. We use
\[
\begin{array}{c|rrrrrrrrrr}
i&1&2&3&4&5&6&7&8&9&10\\ \hline
-\beta_i\ \text{at most}
& .33137 & .297 & .260 & .176 & .116 & .043 & .0042 & .00097 & .00789 & .000985
\end{array}
\]
and $\beta_9,\beta_{10}<0$, $1/3+\beta_1+2\beta_{10}=2/(3c_\varnothing)>0$. The two-part entries of degree 9 in increasing order of the first part have indices $88,92,94,95$. For degree 10 these are $126,133,135,136,137$. They are positive, with the following upper bounds.
\[
\begin{array}{c|rrrrr}
 i&1&2&3&4&5\\ \hline
 \beta_{i,9-i}&.00064&.00260&.00543&.03783&-\\
 \beta_{i,10-i}&.00904&.00097&.00156&.00231&.00201
\end{array}
\]

On a semiprime the proxy is exact if $x\le L$. Otherwise it equals $1/3$, so only the negative part of $\Delta$ is charged. At most one factor can have index 10 except at the single point $x=y=.5$ of zero integral. The cost is at most $.000985(.500001-L)/(L\cdot.5)<.00011$.

On a triple with $z\le L$ every pair has size at least $1-L>22/42$, hence every pair has degree above 10. Also $x\ge1-2L=.052$. Thus $D$ equals the unclipped score. It is nonnegative. Indeed for indices $i\le j\le l$ we have $i+j\ge11$. If $i=1$ the two other indices are at least 10, so use the exact value just displayed. For $i=2,3,4$ the other indices are at least $9,8,7$, respectively. For $i=5$ they are at least 6, and for $i\ge6$ all are at least 6. The singleton bounds give the claim in each case.

It remains to take $z>L$ and $x+y>L$. No pair occurs in (1). If also $y>L$ then $x\le .052001$. The proxy is either zero for unassigned $x$, or $1/3+\beta_1$. The score adds at worst two negative $\beta_{10}$ terms before clipping. In particular this case has no positive cost.

Suppose $y\le L$. If $x$ is assigned, both smaller indices $i,j$ are available and $D=1/3+\beta_i+\beta_j$. The only possible additional terms in the unclipped score are $\beta_{10}$ for $z$ of index 10 and $\beta_{ij}$ with $i+j=9,10$, since $x+y>L>18/42$. When $i+j\ge11$, $D$ is nonnegative by the singleton bounds. For $i+j=9,10$ it is also nonnegative except possibly at $(1,9)$, where $D+\beta_{1,9}>0$ by the table. Clipping therefore gives an upper cost of $\beta_{ij}$ for the positive part, zero above degree 10. In all assigned cases with $y\le L$ the negative cost is at most $.000985$.

If $x\le1/21$ is unassigned and $y\le L$, then $y>L-1/21$, so $y$ has index 9 or 10. The proxy equals $\beta_j$, and $\Phi=0$. This case has no negative cost.


For completeness the integral margins can be checked with the following bounds. Put $a_i=\max(2,2i-1)/42$, $u_i=(2i+1)/42$. For $i+j=d_*=9,10$ the area of $x+y>L$ inside the indicated rectangle is at most $(u_i+u_j-L)^2/2$. Divide by $a_i a_j(1-u_i-u_j)$ and multiply by the corresponding coefficient bound. Summing gives less than $.000008$ for degree 9 and less than $.00048$ for the last four terms of degree 10. For $(1,9)$ use the sharper upper bound
\[
 \frac{.00904}{a_9(1-u_1-u_9)}
 \int_{a_1}^{u_1}\frac{x+u_9-L}{x}\,dx <.00071
\]
by $\log(3/2)>.405$. For unassigned $x$ set $h_0=L-u_9$, $b_0=1/21$. The widths available to $y$ of index 9 or 10 are at most $(x-h_0)_+$ and $\min(x,h_0)$, respectively. Integration gives at most
\[
 \frac{.00789\big(b_0-h_0-h_0\log(b_0/h_0)\big)}
 {(L-b_0)L}
 +\frac{.000985\, h_0(1+\log(b_0/h_0))}{u_9 L}
 <.00055
\]
using $.78<\log(b_0/h_0)<.80$. For the combined bound use the unrounded rational expressions, with the stated logarithm enclosures, as checked in [checks/switch.py](checks/switch.py). The total positive cost is below $.00171$.

For the negative part with assigned $x$, take $x$ between $1/21$ and $.264$, $y\ge L/2$ and $z>L$. For fixed $x$ the available $y$-interval has length below $.052001$. For the second possible charge when $y>L$ also require $x\le .052001$. The combined negative cost, including the semiprimes, is at most
\[
 .00011+\frac{.000985(.052001)}{(L/2)L}
 \left(\log(.264\cdot21)+\log(.052001\cdot21)\right)<.000936 .
\]
Here use upper logarithms $1.72$ and $.09$, respectively. The logarithm bounds follow, for example, from the exponential series.

## 3. Switching the label bearing the prime

The transfer needed for the preceding estimates has two forms. Denote the upper integral of either part by $u$ and let $A(t)$ be that nonnegative part. On the reserved progression,
\[
 \langle A(T_j)\rangle\le 1.0001(u+10^{-8})d,\qquad
 \langle I_i A(T_j)\rangle\le 4.22(u+10^{-8})d^2\quad(i\ne j).
 \tag{3}
\]
For the first bound use the product distribution in Removal §§3–4. For the second put the **full product** at label $j$ in that progression count, and majorize the prime at $i$ by the partner square from Square §A square on the partner. In detail, with $P_{ij}$, $Z_i$, $S$ as there the pointwise bound is
\[
 P^2 I_i A(T_j)\le P_{ij}^2 Z_i^2 A(T_j)/S^2.
\]
Indeed the two labels avoid the short row primes when both tests hold, and $Z_i=S$ on a prime. A tested modulus from expanding the square has exponent at most $.025+2(.237)=.499$. At label $j$ it gives one unit class for each compatible assignment, as in Square. The upper integral multiplies the same Gram-matrix estimate there. This uses the relation between the two affinely shifted integers at the actual $n$.

The small changes in the product discrepancy calculation are as follows. There are two or three prime slots exceeding $Y$, with a bounded weight depending only on the bins, the size ordering and comparisons of one or two slot sizes or products to fixed thresholds. It suffices to overcount repeated prime tuples in these upper tests. Split at all bin endpoints and use the product boxes of Removal §3. In place of $.012$ the smallest exponent is $\eta$. In the large-conductor cost $1/\sqrt A+1/\sqrt C$ this still gives at most $2X^{-\eta/2}$, and the small-conductor errors for one slot are absorbed just as there. For sorting boundaries a pair of primes in slots of ratio within $(1+\delta)^2$ of one another contributes $O(\delta x(1+V)^2)$ triples at an endpoint $x$, by fixing one slot, counting at most $10\delta$ times its size in the next slot, then bounding the last slot trivially. The same argument works for two slots, or one can use unordered tuples divided by the ordering factorial. The other boundaries are those of Removal. Charging $10^{12}$ per tuple, fewer than $10^9$ subdivisions by bins and comparisons, and these boundary factors leaves the weighted error below $x\exp(-.2V^{.1})$. For the divisor weights the assignments of primes to the two short rows and two square rows cost at most $(16k)^{\omega(q)}(1+V)^{2k+2}$ at each $q$, hence the $\tau^{2k+1}$ discrepancy estimate suffices. In replacing primes by their integrals, split into the same comparisons, so with two sizes fixed the remaining slot ranges over intervals. Powers, repeated factors and the omissions for nonunits have the same margins as Removal with the smaller constant exponent $\eta$. The factor $4.22$ is valid with these errors since the square has main constant $(1+10^{-7})/.237<4.22$.

We will also use
\[
                 \left\langle\sum_j\Phi(T_j)\right\rangle \le 1.0205T .
 \tag{4}
\]
For the ideal integral the last grid in [the directed bounds](../credit/checks/price.txt) gives at most $1.00397933+.01639621$ by adding back the negative part. The upper positive estimate follows from those same cell bounds. To transfer the original positive part retain the positive columns in the many-slot upper proof in Score, using $1.00001d$ and its endpoint allowances. A newly positive product due to a filled high gap still has at most 20 factors, all of log size above $1/21$, since the first bin keeps its shrunken lower endpoint. In the ordered prime integral use the union over a slot and a gap, eliminate a different coordinate and bound the density by $21^{20}$. The extra interval in that slot has width below $2\cdot10^{-100}$ and the absolute score is at most $10^{12}$. Even allowing 20 lengths, 20 slots, 11 gaps and a factor 2 for the volume of the other variables gives a total extra integral below $10^{-50}$. These fixed slots use the same product count, with the endpoint errors still within the margin in (4).

The upper transfer has a useful tail consequence. For either $\Delta$ or the earlier residual $R$ of [Rule](../alternate/score/Rule.md), the absolute value at $m\ge107$ distinct factors is at most $2^m$, and a nonzero term requires all factors in $(X^\eta,X^{.526001}]$. For $\Delta$ the clipped score already vanishes and the sharper coefficient bound after (1) suffices. For $R$ use [OneLargeCount §1](../alternate/correlation/OneLargeCount.md). In the full-product count of that note replace 140 by 107. Its many-slot proof is unchanged since the upper slot count stays the same. The upper integral, now starting at 107, is bounded by
\[
 \sum_{m\ge107} \frac{2\cdot36^{m-1}}{(m-1)!}
 \le \frac{2\cdot36^{106}}{106!(1-36/107)}
 < .00002444 .
\]
The transfer and boundary errors fit inside $.0000245$ in prime units. In either case the contribution per hit to the absolute value of the centered sum against $C_{g_j}-I_j-a_*$ defined below is less than
\[
 \frac{35.122}{11(.99999)}\,5.221(.0000245)<.00041
\]
by the square with the full product on one side and the single-label count on the other. This applies (3) to the many-slot majorant with the errors of OneLargeCount. No direct estimate on products of two such residuals is used.

Here is one application to the question as asked. Let $D_g=\sum_{g_j=g}D(T_j)$, and write $h=H/11$. Then
\[
 \boxed{\displaystyle
 \Theta\ \le\ .00175+
 \frac{\langle\sum_g U_g(D_g-h)\rangle}{H}
 +\frac{\langle\sum_j U_{g_j}\Delta_{4:106}(T_j)\rangle}{H}.}
 \tag{5}
\]
This follows from $\Phi\ge f$, (1) and the first bound of (3) and the tail estimate. The subscript $4:106$ restricts the number of prime factors to that closed range. It does not assume that an occupied group was selected before the sample was observed. Both displayed averages remain to be bounded. In particular replacing the adaptive mask $U$ by its frequency, even on $D$, has no justification.

## 4. A cancellation for the short term in a prime test

The next argument replaces that adaptive mask by actual prime incidences for a **different sufficient condition**. Let $A_h$ for $h=1,2$ be the exact reference square on conditioning $h$ roots absent at all short primes, as in [Price (15)](../../g39/Price.md) with the G41 changes. Write
\[
 s_h=\prod_{\substack{Z<p\le Y\\p\ne p_*}}\left(1-\frac{1}{p-h+1}\right),
 \qquad b_*=\frac{s_2 A_2}{\rho V s_1 A_1},\qquad
 a_*=(k/11-1)b_* .
\]
Here $Z$ is the wheel cutoff. There is no omission if no exceptional prime is reserved. The harmonic calculation of G41 gives
$1-10^{-6}\le b_*/d\le1+10^{-6}$, since $A_h/(I^{k-h}J^{2h})$ differs from 1 by at most $10^{-8}$ and $s_2/s_1=\prod_p(1-1/(p-1)^2)$ over the displayed primes. Use the exact $b_*$ when centering the short term. A tiny relative error in $b_*$ alone would not suffice when multiplied by a large signed polynomial.

The cancellation is
\[
 \left|\left\langle\sum_j(C_{g_j}-I_j-a_*)D(T_j)\right\rangle\right|
          <10^{-6}H.                                                   \tag{6}
\]
Here is the verification from the filtered character estimates in Removal. Use the same block polynomial $B$ omitting $p_*$, and first take $\mathcal L_j=B(T_j)D'(T_j)$. Write $r$ for the number of distinct prime factors above $Y$ through $X^L$. We have $|D'|\le2\cdot10^9\,2^r$. Consequently the norm and block errors in Removal (8) apply with the extra factor $(2\cdot10^9)^2$. More conservatively, writing $\|u\|^2=\langle u^2\rangle$,
\[
 \|D(T_j)-\mathcal L_j\|\le \sqrt d\left(e^{-4200}+e^{440}/\sqrt{p_*}\right),
\]
where the second term is absent without a reservation. This uses $16^r$ and the same $.76$ majorant there. The exceptional-prime term comes from one extra root modulo $p_*$ in the majorant, and the repeated primes above $Y$ use the same pointwise bound for $P^2$. Summing the norm errors costs at most $\sqrt{kT}(e^{-4200}+e^{440}/k)$ since $p_*>k^2$. Even after multiplication by $\|\sum C_g+a_*\|<100$ this is below $10^{-10}H$. The last norm bound follows from $C^2\le11\sum C_g^2$, $J_C/H\le14.475$ from Square, and $\langle1\rangle\le1.00001$.

To evaluate the short averages set
\[
                 M'=\sum_{\substack{a\le X^L,\ a\ {\rm squarefree}\\p\mid a\Rightarrow p>Y}}
                    b(\{p:p\mid a\})/a .
\]
Then for $i\ne j$,
\[
 \left|\langle\mathcal L_j\rangle-s_1A_1M'/I^k\right|\le10^{-10}d,
\qquad
 \left|\langle I_i\mathcal L_j\rangle-s_2A_2M'/(\rho V I^k)\right|
       \le10^{-10}d^2.                                                 \tag{7}
\]
For the first formula ordinary residue counting applies. For the second use the one-prime discrepancy with the restricted modulus from Removal §§2–4. The joint exponent of the moving factors is at most $.025+.474+.00008196<.4991$, and the fixed factor fits inside $.4993$. The coefficient bound there changes by a factor at most $2\cdot10^9$ for the divisor row. At $p>Y$ the change from $1/(p-1)$ to $1/p$ costs less than $X^{-10^{-9}}$ after summation by the same divisor estimate. Thus the independent main-term calculation factors at $Y$. Above $Y$ it is exactly $M'$, with $|M'|\le 2\cdot10^9 e^{19}$ by Removal. A prime factor in a short row is always below $Y$. Below $Y$ replace the block polynomial by the exact no-hit indicator in the residue model. In each block with $s$ hits the conditional factor on $P^2$ is at most $1.00001\,9^s$ times the appropriate blank-coordinate weight as in Removal §4. The same argument applies on conditioning the first prime root absent throughout and then exposing the second label's block hits, now of probability $1/(p-1)$. Relative to the cost of no hits, the error is bounded by the same sum $\sum_{l\ge0}4\cdot10^{-4096-2l}$ since $0\le B-1_{\rm no\ hits}\le B^4-1_{\rm no\ hits}$. These errors remain below $10^{-12}$ in (7) after charging $|M'|$ and $s_h\le 2/(\rho\eta V)$. Conditional on no hits the remaining square has expectation exactly $A_1$ or $A_2$. The principal prime integral contributes $1/(\rho V)$ with relative error below $k^{-100}$, again negligible after charging $|M'|$. This proves (7). The two main terms in (7) cancel **before** any estimate of $M'$ is needed in (6). Summing the errors and applying the norm estimate proves (6).


## 5. What would suffice for separation

Let the remaining scalar be
\[
 \boxed{\displaystyle
 \mathcal A=\frac1H\left\langle
 \sum_j\big(C_{g_j}-I_j-a_*\big)\Delta_{\ge4}(T_j)
 \right\rangle .}
 \tag{8}
\]
All factors here are observed on the actual sample at the same argument. The target $\mathcal A\le .25$ would give the $.086$ allocation. With the additional projection moments in (14) of G41, even $\mathcal A\le .30$ would give the required separation.

To see this, expand the ordered distinct-label terms of the mixed sum with the prime counted first. Since $\Phi$ is nonnegative and has value $1/3$ on primes,
\[
 \begin{aligned}
 \frac{J_C}{3H}
 &\le \frac{\langle\sum_g C_g\sum_{g_j=g}\Phi(T_j)\rangle}{H}\\
 &=\frac13+\frac{a_*}{H}\left\langle\sum_j\Phi(T_j)\right\rangle
   +\mathcal A+\frac1H\left\langle\sum_j(C_{g_j}-I_j-a_*)
                 (D(T_j)+\Delta_{\le3}(T_j))\right\rangle .
 \end{aligned}
\]
Use (6) on the short term. In the low-factor remainder pay only the positive part against the other primes and only the negative part against $a_*$. By (3), the cost of those two contributions is at most
\[
 \frac{35.122}{11(.99999)}
 \big[4.22(.00171+10^{-8})+1.000001\cdot1.0001(.000936+10^{-8})\big]
 <.0261 .
\]
Substituting (4) gives
\[
 \frac{J_C}{H}
 \le 1+3\left(\frac{1.000001\cdot1.0205\cdot35.122}{11(.99999)}
         +.0261+10^{-6}+\mathcal A\right)<10.855+3\mathcal A.
 \tag{9}
\]
Thus $\mathcal A\le .25$ would imply $J_C/H<11.605$ and $O/H\ge H/J_C>.086$ by Cauchy. The same estimate also gives separation under the weaker $\mathcal A\le .26$ via $C^2\le 3\sum C_g^2$ in the absence of separation and $H/\langle1\rangle>34.999$.

For the extra margin with the projection moments, put $C=\sum C_g$. Expansion of $[(PC-TP-Q)^2]\ge0$ and (14) of G41 give
\[
 \frac{\langle C^2\rangle}{3H}\ge
 \frac{(1-8\cdot10^{-5})T+.474-3\cdot10^{-5}}{3(1+10^{-5})}>11.82.
\]
Only the single-prime and ordinary residue estimates are needed for these moments, with the same reservation and the one-prime estimate in Removal. If no separation occurs then $C^2\le3\sum C_g^2$ pointwise, contradicting (9) for $\mathcal A\le .30$.

Paying for at least 107 factors as in §3, define $\mathcal A_{4:106}$ by restricting (8) to 4 through 106 factors. Then $\mathcal A_{4:106}\le.26$ suffices for $.086$, since $10.855+3(.26+.00041)<11.648$ and [Square](../credit/Square.md) gives $O/H\ge(23-J_C/H)/132$. For separation with (14), $\mathcal A_{4:106}\le.32$ suffices.

Neither (6) nor the calculation of the one-label mean bounds (8). The remaining factors in (8) must not be averaged independently.

## 6. A version with no low-factor charge

There is a direct variant for the alternative [scoring rule](../alternate/score/Rule.md). Use its $F=1_{\rm eligible}D_{\rm alt}+R$ with prime score 1 and all scores nonnegative. Its divisor coefficients have magnitude at most $2^{\omega(a)}$. The proof of (6) applies with $D$ replaced by $1_{\rm eligible}D_{\rm alt}$. In (7) use $|M'|\le e^{38}$, and in the norm estimate use $|D_{\rm alt}|\le4^r$ exactly as in Removal. The constants still fit. The earlier triple calculation gives $R=0$ on up to three factors and on all values with a prime above $X^{.526001}$. Put
\[
 \mathcal B=\frac1H\left\langle
           \sum_j\big(C_{g_j}-I_j-a_*\big)R(T_j)\right\rangle .
\]
The same expansion, now using $\langle\sum F(T_j)\rangle\le2.491T$ from Removal and the prime score 1, gives
\[
  J_C/H\ \le\ 1+\frac{1.000001\cdot2.491\cdot35.122}{11(.99999)}
        +10^{-6}+\mathcal B\ <\ 8.954+\mathcal B.                        \tag{10}
\]
Consequently each of the following is sufficient.

* $\mathcal B\le2.67$ for $.086$ by Cauchy.
* $\mathcal B\le2.69$ for $.086$ using the integer correction in Square.
* $\mathcal B\le2.86$ for separation using (14).

One may keep (10) with $T$ in place of $35.122$ to gain a little more. This version bypasses the need for the older bound on the signed product $R_iR_j$. The new bound on $\mathcal B$ is open. The constants for $\mathcal A$ and $\mathcal B$ use different prime scores and different residuals. Their sizes do not compare the difficulty of the two questions.

### Two parts of the earlier residual can be charged immediately

For exactly four factors and largest log size at least $.462$ let $M_{j,\pm}$ be the unweighted positive and negative masses of $R$ on the full transformed interval $J_j$, in units of $|J_j|/V$. [LargeFour (5)](../alternate/correlation/LargeFour.md) gives $M_{j,+}\le.04468$ and $M_{j,-}\le.00524$ by the two nonnegative majorants there. We can keep the actual positive weight before subtracting the centering term. On this four-factor region write $R^\pm$ for those actual parts. The one-label estimate and the switched square give
\[
 \begin{aligned}
 \big|\langle R^\pm(T_j)\rangle/d-M_{j,\pm}\big|
 &\le .00001 M_{j,\pm}+10^{-9},\\
 \langle I_i R^+(T_j)\rangle/d^2&\le4.22M_{j,+}+10^{-9}\qquad(i\ne j).
 \end{aligned}
\]
Here one needs the discrepancy for the actual positive part, not an identification of the upper majorant with that part. Use the four-slot proof of LargeFour §3, subdividing by the ordering, by subsets below $L$ and by each affine piece of the clipped scores. Formula (1) of [Factors](../alternate/score/Factors.md) or the original divisor sum shows that inside a retained product box the change in the positive part is bounded by $10^4\delta/V$, with $\delta=\exp(-2V^{.1})$ the relative mesh size. The new subset boundaries have at most $O(\delta X^L)$ possible products at a crossing and at most $O(x/X^L)$ complementary products at endpoint $x$. Both multiplicities are at most 24. Ordering boundaries use the estimate in §3 above with one extra harmonic sum. For repeated factors use the same deletion on the sample and in the unrestricted totals as in Removal, since all slot primes exceed $Y$. These losses keep the discrepancy at most $x\exp(-.2V^{.1})$ with the divisor weights, more than sufficient for the displayed errors. For the one-label estimate the two-sided ratio follows from $A_1/(I^k\rho V)$.

Thus in the part of $\mathcal B$ under consideration, retain the subtraction against the positive mass and discard the nonpositive prime test against the negative mass. This gives an upper charge bounded by
\[
 \frac{35.122}{11(.99999)}\left[3.221(.04468)+1.0002(.00524)\right]<.477 .
\]
Here $3.221$ allows for $4.22-1$ after the positive one-label lower bound and the ratio $b_*/d$, with more than $10^{-8}$ available in the brackets for endpoint errors. The tail in §3 costs another $.00041$. Consequently it suffices to bound $\mathcal B$ on **4 through 106 factors, excluding four factors with largest log size at least $.462$**, by $2.21$ for allocation via the integer correction, or by $2.38$ for separation with (14). Indeed $8.954+.477+.00041+2.21<11.648$ and the same sum with $2.38$ in the last position is below $11.82$.

## 7. Returning to the original mask

For use with (5) there is also a way to expose an exact cost of replacing the adaptive mask by a prime count. Set
\[
 V_D=\frac{\langle\sum_g(D_g-h)^2\rangle}{H},
 \qquad m_D=\frac{\langle\sum_g D_g\rangle}{H}.
\]
For any real $\lambda$, (6), $D=1/3$ on primes and Cauchy give
\[
 \frac{\langle\sum_g U_g(D_g-h)\rangle}{H}
 \le \lambda(1/3+a_*m_D-h)+10^{-6}|\lambda|
    +\sqrt{V_D\,\big(O/H-2\lambda+\lambda^2 J_C/H\big)}.
\]
Indeed the last factor in parentheses is the exact squared norm of $U_g-\lambda C_g$ summed over groups and divided by $H$. The first two moments of the block-polynomial approximation to $D$ admit ordinary residue counting since $.025+2(.474+.00008196)<.974$. This inequality does not by itself guarantee a small enough cost for the mask. The upper bound (5), the allocation criterion (9) and the alternative criterion (10) have distinct unresolved inputs. None is claimed as an unconditional solution or a Lean proof.


## Arithmetic checks

[The integer script](checks/switch.py) uses the checked-in score coefficients, evaluates all 168 possible assigned multisets in (1), checks the shell inequalities for the ordered triples, encloses the few logarithms by exponential series, and verifies the numerical margins with integer and rational operations. [The output](checks/switch.txt) covers only the finite inequalities. From the research root run the following command.

    bash g41/wide.sh - <g41/bias/checks/switch.py
