# A full upper bound from signed divisor sums on surviving labels

**On the actual G41 sample, the paper estimates below give $\Theta\le.275368$.** This improves [the earlier .359523 bound](Upper.md) for the same signed score and denominator. It does not prove the required .042. The argument makes no assumption about how the prime events on two different labels are coupled. The analytic inputs are the short-row estimates, ordinary single-label distribution with a common reserved prime, and the elementary sieve comparison of [Survival](Survival.md). These require mathematical review and formalization.

The construction uses [the last-composite calculation](Pivot.md). Only labels still surviving the sieve at $z=X^{1/21}$ can carry a score. On these labels a signed sum of observed divisibilities estimates the score. More terms fit by charging for the size of each actual product. Subtracting a multiple of the number of hits also reduces the estimate on empty groups.

## 1. A price valid on the full population

Use $\mathcal E$ for the original weighted sum over points and groups divided by eleven, $m=\mathcal E 1$, $C$ for a group's prime count and $t=\mathcal E C=H/11$. Write $A=Y/t$ for its original sum of scores divided by $t$. Let $B_i$ be an arbitrary real estimate on label $i$, with $G=\sum_{i\in g} B_i/t$. Define
\[
 u=\mathcal E G,\qquad v=\frac1t\mathcal E\sum_i B_i^2,\qquad
 r=\frac1t\mathcal E\sum_{i:\,T_i\ {\rm composite}}(B_i-f(T_i))_+ .
\]
In these formulas all sums inside $\mathcal E$ run over the current group. Put $V_0=1_{C=0}$ and $b=.0135$. Since $V_0 C=0$, we have, with $L=1-G-bC$,
\[
 \begin{aligned}
 \Theta
 &=\mu-m+\mathcal E[V_0(1-A)]\\
 &\le\mu-m+r+\mathcal E (L)_+\\
 &\le\mu-m+r+\tfrac12\left(m-u-bt+\sqrt{m\mathcal E L^2}\right).        \tag{1}
 \end{aligned}
\]
The last inequality uses $2(L)_+=L+|L|$ and Cauchy. Only overpayment on composite labels is charged because $V_0$ vanishes whenever there is a prime. No hypothetical empty-group probability is inserted.

## 2. The divisor sum and its one-label costs

Let $S_i$ require no prime divisor of $T_i$ through $z$ except the possible reservation. For $1\le j\le8$ count the distinct prime divisors in the interval
\[
        \max(2,2j-1)/42 < \log_X p\le(2j+1)/42
\]
by $n_j$. For a multiset $q$ of these indices put $w(q)=\sum_{j\in q}(2j+1)$ counting multiplicity, $b_j(q)$ its multiplicities and
\[
               B_i=S_i\sum_{w(q)\le18} c_q\prod_j {n_j\choose b_j(q)} .    \tag{2}
\]
The coefficients $c_q$ are the 46 signed integers at the beginning of [the checker](checks/proxy.py) divided by one million. List the nondecreasing partitions by increasing sum and lexicographic order within each sum, including the empty one, and discard those with $w>18$. Forty coefficients are nonzero. In particular a prime gives $B_i=c_\varnothing=.295208$. A numerical fit suggested this list. The bounds use the list as fixed data.

For the one-label averages in (1) first enforce avoidance of the reserved prime too. For each group the sum of the errors for a bounded charge with bound $10^{14}$ is at most $2\cdot10^{14}K/p_*$ by [the reserved root count](Crossing.md). There is at most one affected label. The bound on the charge follows from $|B_i|\le 2^{21}$ by counting subsets and $|f|\le10^{12}$. Repeats above $z$ have negligible mass by Mask §2. This argument is only used on the single-label inputs. The moments on two distinct labels use (2) as stated.

Apply [the marginal transfer](Marginal.md) to the three charges. It applies to the unshrunken intervals of (2) as well as the original shrunken intervals of $f$. At exact total log size one the zero-volume endpoint strips may be discarded. For the actual total use the same strip bound including length 21 as in Survival §4, with the bounded charges above. Each answer is within $10^{-8}$ of its continuous integral. [The recorded enclosures](checks/proxy.txt) give
\[
             u>.96752,\qquad v<.24136,\qquad r<.10659.               \tag{3}
\]

## 3. Two labels

Write $V=\log X$, $\Lambda=V\mathcal M(z)$ and $d=J^2/(\rho V I)$ as in [Mask](Mask.md). Use harmonic mass $\log(b/a)$ on $a<\log_X p\le b$. Define
\[
  \lambda_q=\Lambda\prod_{j=1}^8
        \frac{\log((2j+1)/\max(2,2j-1))^{b_j(q)}}{b_j(q)!},
        \quad M=\sum_q c_q\lambda_q .
\]
From Survival §4 use $11.790649154903<\Lambda<11.790649154906$. The checker gives $0<M<.96754$ and $\sum_q |c_q|\lambda_q<11$. For distinct labels $i,j$ in the same group, with prime indicator $I_i$, we claim
\[
     \langle I_i B_j\rangle \le d^2(M+.0912),\qquad
     \langle B_i B_j\rangle \le d^2(M^2+.0241).                       \tag{4}
\]

Expand the binomials in (2) by assigning a distinct prime to each occurrence and dividing by the product of factorials of multiplicities. Cross-label coincidences are incompatible. All these marks exceed $z$, so are disjoint from the two short rows and the survival tests. Partition each interval into cells
\[
        n/(42P)<\log_X p\le(n+1)/(42P),\qquad P=100 .
\]
If the sum of the upper cell numerators is $a$, the mark product is at most $X^{a/(42P)}$. For one copy of (2) we have $a\le18P$.

For the second inequality of (4) fix the cells and marks in both copies with total upper numerator $a+a'$. Apply Survival §§1–3 with two roots and
\[
         D=.972-(a+a')/(42P),\qquad s=21D\ge 2.412 .
\]
Use an upper polynomial on the two survival indicators together for a positive coefficient product, a lower one for a negative product. The mark conditions multiply the main term by $\prod_p 1/p$ at the marked primes. The selected marks use at most the support subtracted from the budget. The total moving exponent including the small block sieve and the two rows is below $.998$ as before. Each selection gives at most one residue using the fixed shifts. A prime outside the survival range has at most two possible owners. Each assignment then specifies its two multisets and determines all cutoff choices. Thus the coefficient bound and the total endpoint estimate of Survival still apply, allowing a further factor $100^{\omega(q_0)}$ at a union modulus $q_0$ if needed. This factor is harmless because the selected primes exceed the wheel cutoff. This argument sums the remainders over the combined moduli.

For the first inequality of (4), use a prime at $i$ in place of the single-label product in Survival. The fixed additional marks are at label $j$. Their main factors are $1/(p-1)$ by the reduced-class condition. In this case use one root and
\[
          D=.473-a/(42P),\qquad s=21D\ge .933 .
\]
Since the mark and sieve primes are all above the wheel and avoid the reservation, [Short](Short.md) applies to the full expansion, with moving exponent below $.499$ including both short rows. The nonnegative prime mass before conditioning uses the full prime integral, within relative error $10^{-100}$ of $|J_i|/V$ by the endpoint scale and the filtered estimate at modulus one. The normalized main term has coefficient $A_2/(I^k\rho V)$ times the partner survival density $\mathcal M(z)/\rho$ and the mark factors. This yields $d^2\Lambda$ times the mark factors before the small relative errors. In the two-survivor case the corresponding coefficient is $d^2\Lambda^2$.

When $s<1$, a negative coefficient can use the zero lower bound. For a positive one sieve only through $X^D$. The survival main factor relative to the desired one is $1/s$ within relative error $10^{-100}$ by Mask §3. Here $D>.04$ so this still covers all primes in the rows. The upper error is consequently $(1+E_1^+(1))/s-1$ before the tiny relative errors.

The same [error recursion](Survival.md) is used with 80 grid points per unit in place of 20. Its proof only needs the grid padding in (3) there, which remains ample since each prime logarithm exceeds $10^{-8}V$. Let $E_2(s)$ be the larger of the two relative error bounds, and $E_1^\pm(s)$ the individual one-root bounds including the rule just given below one. All used errors are less than ten.

## 4. Accumulating the cost

For each upper sum $a$ let $p_a,n_a$ be the positive and absolute negative contributions to $M$ after expanding each harmonic logarithm over its cells. A product of several such sums is an ordinary convolution. The only numerical errors from the sieves in (4), prior to the final padding, are bounded by
\[
 \begin{aligned}
 \delta_1&=\sum_a\left(p_a E_1^+(s_a)+n_a E_1^-(s_a)\right),
        &s_a&=21(.473-a/(42P)),\\
 \delta_2&=\sum_{a,a'}(p_a+n_a)(p_{a'}+n_{a'}) E_2(s_{aa'}),
        &s_{aa'}&=21(.972-(a+a')/(42P)).
 \end{aligned}
\]
The checker gives $\delta_1<.091103,\ \delta_2<.023979$. It uses the odd series through degree 11 in $1/(2n+1)$ for $\log((n+1)/n)$, with a geometric tail. Positive convolutions are rounded upwards in units of $10^{-24}$. The signed main value uses both directions of rounding separately.

The actual reciprocal sums over each cell differ from the harmonic logarithm by less than $10^{-100}$ for either $1/p$ or $1/(p-1)$, by Mask §3. When replacing the distinct marked primes by these products, the repeated choices cost less than $10^{-100}$ in total by $\sum_{p>z}1/(p-1)^2\le 2/(z-1)$, with at most twelve slots, each with reciprocal sum below three. Thus the signed main term and both error sums have negligible further changes. The common row factor $A_2/M_2$ differs from one by less than $10^{-8}$, including when the prime label is conditioned on being free of all small row primes. The small-block, normalization and discrepancy errors of Survival are negligible in comparison. Since the sieve relative error is below ten, the checker allows $2\cdot10^{-7}$ times 11 or $11^2$ respectively to cover all these changes. This proves (4).

## 5. Final numerical bounds

As $K d/t\le 1/.99999$ and the two bounds in (4) are positive, they imply
\[
 \begin{aligned}
 \mathcal E CG &\le .295208+1.058761175118\,t,\\
 \mathcal E G^2 &\le .24136/3.187+.960252856562 .
 \end{aligned}
\]
The diagonal terms are the proxy value on primes and $v/t$, respectively. Use also $\mathcal E C^2\le14.475t$ from [Square](../credit/Square.md). Expanding gives
\[
     \mathcal E L^2
       =m-2u+\mathcal E G^2+2b(\mathcal E CG-t)+b^2\mathcal E C^2
       <.122419574317 .
\]
Using $3.187\le t\le3.194$, $\mu\le.999132$ and $.99999\le m\le1.00001$ in (1) gives $\Theta<.275409$. The [rational check](checks/proxy.txt) carries more digits in the two cross terms before rounding. It uses an integer square root with upward rounding for the last radical. The principal loss still includes a one-sided charge for all composite overpayments and a second-moment bound for a positive part. Neither is expected to be exact.

For the stronger bound keep the same $m,t$ across the terms. The elementary inequalities $(L\pm.35)^2\ge0$ give $(L)_+\le L/2+5(L^2+.35^2)/7$. In place of the last line in (1) use
\[
 \Theta\le \mu-m+r+(m-u-bt)/2+5(\mathcal E L^2+.35^2m)/7 .
\]
Substitute the three moment bounds in the expansion above before rounding $m,t$. The coefficient of $m$ is positive and that of $t$ negative, so the upper bound uses $m=1.00001$, $t=3.187$. [Exact arithmetic](checks/proxy.txt) gives an upper price of .275367054981. [Research Workspace](rw/proxy.rw) and [Lean](formal/PROXY.md) separately check the implication to **.275368**. The moment bounds, the score mean and the overpayment estimate are hypotheses in those checks.

The [comparison check](ModelCheck.md) explains why even accurate control of these components need not give .042. The [second method](Tilt.md) uses products of two different weighted sums and gives an upper bound of .29628.
