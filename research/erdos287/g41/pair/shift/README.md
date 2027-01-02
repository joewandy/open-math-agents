# Localizing pairs of shifted products by their least factors

**Partial paper result.** Take the actual ordered pairs in [Pairs](../../direct/Pairs.md), with the score for two or three prime factors $F=F_{23}$. Write $x_p=\log_X p$ and $y_q=\log_X q$ for the least prime factors $p,q$ at the two labels. Restrict $W_F$ by the displayed conditions on these sizes, keeping its original denominator. Under the single-label mass estimates there, for every 1-Lipschitz function $\psi$ and $V^{-1/2}\le\epsilon\le.001$,
\[
 \frac{11 W_F(|x_p-\psi(y_q)|\le\epsilon)}{M_F^2}
       \le 1355\epsilon .                                                   \tag{1}
\]
The functions may even vary with the ordered pair of labels. For example, the choice $\psi(y)=y+\log_X(c_j/c_i)$ and $\epsilon=V^{-1/2}$ covers $1/2\le c_i p/(c_j q)\le2$. Also
\[
 \frac{11 W_F(x_p>.4999,\ y_q>.4999)}{M_F^2}<.00021.                       \tag{2}
\]
Both inequalities use the same $n$ for the two labels. The second concerns products of two primes with both log sizes close to $.5$ on each side, where every nonempty mark in the score vanishes. This controls only a small part of the sum. For example, taking $\psi(y)=y$, $\epsilon=10^{-6}$ leaves an allowance of **1.076645** for the complement in the original 1.078 test. The [projection improvement](../projection/README.md) would allow 1.186645 there under its hypotheses. Neither complementary bound follows here.

The key arithmetic fact is that the shift fixes the numerator modulo $q$ even as all other divisors in the sieve vary. This permits an elementary fourth moment over those divisors. The proof below does not use spectral distribution, a generalized Riemann hypothesis, or independence of the two factorizations. As with the other paper estimates it requires review. The computations check the constants and finite examples.

## 1. A rectangle estimate before normalization by the composite mass

Use the common reserved [G41 sample and short rows](../../Theorem.md) as in [Removal §1](../../alternate/reserve/Removal.md), including the choice of $W'$ before forming any sums. Write $\rho=\varphi(W)/W$, $V=\log X$, $N_0=.002X/W$, $d=J_1^2/(\rho VI)$, $T=kd$ and $\langle f\rangle=\sum_n P(n)^2 f(n)/(N_0 I^k)$. The form at $i$ runs through one unit class modulo $F_0=(D/c_i)W$ on $J_i=(t_-,t_+]$ of length $N_0 F_0$, with $X\le t_-<t_+\le10DX$. At primes outside $W'$ the other roots in this coordinate are distinct units $(h_i-h_l)/c_i$ by [Setup](../../../g39/Setup.md). Recall that $\varphi(F_0)=\rho F_0$, all primes of $D$ divide $W$, and $\log(10D),\log F_0,\log W<V^{.005}$. We use $\log V>2\cdot10^7 k^2$, $Z=2^{k^{3/2}}$ and the [elementary harmonic bounds](../../direct/projection/README.md#scale-and-harmonic-checks).

On the support of $F$ the least factor exponent is in $(4/65,.500001]$ by $t_+\le10DX$. Partition this domain into the thirteen [mark bins](../../direct/Coupled.md#2-a-fixed-divisor-score) and the final interval $(17/65,.500001]$. In bin $a=4,\ldots,16$ use the upper score $\alpha=1+c_a$ from the singleton coefficient. In the last interval take $\alpha=1$. Indeed at most two factors can be in the mark bins since $3\cdot17<65$. If there are two in bins $a\le b$, the [check](check.py) verifies $(1+c_a+c_b+c_{ab})_+\le1+c_a$, including the case $a=b$. All upper scores lie in $(0,1]$.

For $i\ne j$ and subintervals $\mathcal I=(x,x']$, $\mathcal J=(y,Y]$ each within a single bin, let $B_i(\mathcal I)$ denote $F(T_i)$ restricted to least exponent in $\mathcal I$, and similarly at $j$. Put
\[
 A=x/2-.0005,\qquad B=\min(x,.249),\qquad C=y,\qquad e=.025 .
\]
Choose the support parameters by
\[
\begin{array}{c|cc}
 & w & r\\ \hline
 y<.401 & 7/4 & (.99975-\tfrac74(Y+e))/2\\
 y\ge.401 & 2 & (.99975-\tfrac74Y-\tfrac32e)/(3/2).
\end{array}
\]
Let $\mathcal V$ be the volume of $0\le a\le A,\ 0\le b\le B,\ 0\le c\le C,\ a+b+wc\le r$. It is at least $10^{-6}$ by the cube of side $.01$. The estimate is
\[
 \frac{\langle B_i(\mathcal I) B_j(\mathcal J)\rangle}{d^2}
 \le
 \frac{1.0001\alpha_{\mathcal I}\alpha_{\mathcal J}}{\mathcal V}
      |\mathcal I|\left(\log(Y/y)+\frac{200}{V}\right) + X^{-.0001}.    \tag{3}
\]
For subrectangles one may keep the original larger rectangle's sieve parameters and use the smaller intervals in the width and logarithm. Each of the inequalities below remains valid with those choices.

## 2. An integer count with the common shift

In this section $u,v$ denote the remaining cofactors. Write $T_i=pu$, $T_j=qv$, so
\[
                c_i p u-c_j q v=h_i-h_j.                               \tag{4}
\]
Keep $q$ prime with $y_q\in\mathcal J$. Erase the two divisibility indicators at $i,j$ from every short row, replacing them by zero to get $P_{ij}$. This preserves $P$ where the two scores are positive. For this $q$ let $\mathcal S_q$ consist of triples $(a,b,c)$ with $abc$ squarefree, $(abc,qW')=1$, and $(\log_X a,\log_X b,\log_X c)$ in the volume region. Write
\[
 L_q=\sum_{\mathcal S_q}\frac1{abc},\qquad
 S_q=\sum_{\mathcal S_q} A_a(p)A_b(u)A_c(v),\qquad
 A_a(p)=\prod_{\ell\mid a}\left(1/\ell-1_{\ell\mid p}\right)
\]
with products over primes. On the specified pairs $S_q=L_q$, since $A,B\le x$, $C\le y$ and all remaining prime factors are at least the corresponding least factors. No sieved prime is the fixed $q$.

Upper bound the weighted count by summing
$\alpha_{\mathcal I}\alpha_{\mathcal J}P_{ij}^2 S_q^2/L_q^2$ over **integer** $p,u$ with $x_p\in\mathcal I$, $pu$ in the class modulo $F_0$, $pu\in J_i$, $q\mid T_j$. Here $x_p$ just means $\log_X p$ for the enlarged sum. The class gives an integer $n$ from $pu=T_i(n)$, and (4) gives $v=T_j(n)/q$. Every true pair occurs using its own least factors. The added terms are nonnegative, including possible repetitions or additional factors at the reserved prime.

Cut the real $p$ interval into boxes $(P_0,P_1]$ of ratio at most $1+\Delta$ with $\Delta=X^{-.000001}$, using this ratio until the last box. Extend $u$ to $(t_-/P_1,t_+/P_0]$, keeping the progression and (4) on this larger set. This step may extend $n$ beyond the original endpoints. The polynomial formulas still hold there and the square remains nonnegative. There are at most $1+2V/\Delta<X^{.000002}$ boxes. If $U_0,V_0$ are their real side lengths then
\[
 \sum U_0 V_0\le (1+10^{-8})|J_i| V|\mathcal I|.
\]
Indeed each area is $(P_1/P_0-1)(t_+-t_-P_0/P_1)$, the ratio increment is at most $(1+\Delta)\log(P_1/P_0)$, and $t_+/|J_i|\le5000D$.

Expand $P_{ij}^2 S_q^2$. Write $R$ for the squarefree product of selected hits in ordinary short coordinates and $s,t,z$ for the least common multiples of selected hit divisors in the slots $p,u,v$ respectively. Then
\[
 R\le X^e,\quad st z^w\le X^{2r},\qquad s\le X^{2A},\quad t\le X^{2B}.   \tag{5}
\]
Different ordinary roots at one prime, a shared prime of $R,z$, or a shared prime of $st,Rz$ are incompatible. **A prime may divide both $s$ and $t$.** The ordinary selections also avoid $q$ since they are short. Put $p=sa,\ u=tb$ in each compatible term. The exact conditions become
\[
 ab\equiv\gamma\pmod m,\qquad
 m=F_0 q R z,\qquad
 \gamma\equiv\frac{h_i-h_j}{c_i st}\pmod q .                          \tag{6}
\]
Here $\gamma$ is the unique unit class also satisfying the prescribed $F_0$ class, all ordinary roots and the $j$ root at $z$, each divided by $st$. The Chinese remainder theorem applies because $qRz$ is squarefree and coprime to $F_0$, and $(st,m)=1$. The congruence is equivalent to all selected tests after the substitution.

For fixed $R,s,t,z$ the sum of absolute expansion coefficients over all root choices is at most
\[
 (1+V)^{2k+6}(100k)^{\omega(Rstz)}.
\]
At each selected prime record its ordinary owner or selected sieve slots and the nonempty subsets of the two copies using a hit in each such slot. Unselected occurrences supply reciprocal factors, bounded by an unrestricted harmonic sum in each remaining slot. This includes unselected occurrences of a prime selected elsewhere. We use $L_q\ge1$ for errors.

## 3. Completing the congruence and averaging over tested divisors

The main term for (6) on real side lengths $U=U_0/s,\ L=V_0/t$ is
$UL\varphi(m)/m^2$. To bound the error complete both interval indicators in the finite Fourier expansion modulo $m$. A frequency $h$ represented by $0<|h|\le m/2$ costs at most $1/|h|$ after division by $m$, by the geometric series. Frequency zero costs the count of integers divided by $m$, even when an interval contains many full periods. The remaining sum at frequencies $h,k'$ is
\[
 K_m(h,k'\gamma)=
 \sum_{a\in(\mathbb Z/m)^\times}\exp\big(2\pi i(ha+k'\gamma/a)/m\big).
\]
Factor using the Chinese remainder theorem, multiplying both arguments at a coprime factor by the inverse of its complementary factor. Bound the $F_0$ part by $F_0$ throughout.

For prime $\ell$, orthogonality gives
\[
 \sum_{h,k'\bmod\ell}|K_\ell(h,k')|^4
   \le 3\ell^2(\ell-1)^2 .
\]
Indeed the pairs of nonzero residues with prescribed sum and inverse sum number at most two when the sum is nonzero, since then their product is determined. At zero sum the $\ell-1$ pairs all have zero inverse sum. Rescaling a nonzero first argument to one now gives
\[
 \sum_{a\bmod\ell}|K_\ell(1,a)|^4\le3\ell^3,\quad
 |K_\ell(h,k')|\le2\ell^{3/4}(\ell,h,k')^{1/4}.
                                                                         \tag{7}
\]
The case of first argument zero follows by summing the nontrivial or trivial additive character.

**Axis terms.** With one frequency zero the prime factor is bounded by $(\ell,h)$ for the remaining frequency $h$. For $b_0=qRz$ use
$\sum_{1\le h\le m}(b_0,h)/h\le\tau(b_0)(1+\log m)$ by summing over divisors. Including replacement of integer lengths by real lengths in the double-zero term, this costs at most
\[
 10 F_0\tau(b_0)(1+\log m)(U+L+1)/m
\]
per coefficient. Sum $1/(qRz)$ harmonically. For the $U$ part sum $1/s$ harmonically and count $t\le X^{2B}$. For $L$ sum $1/t$ harmonically and count $s\le X^{2A}$. The exponents apart from small factors are at most
\[
 .500001+2B,\quad 1-x+2A,\quad 2A+2B,
\]
all at most $.999$, using $U_0\le X^{.500001}$ and $V_0\le10DX^{1-x}$.

**Two nonzero frequencies, first row of the table.** The sum of
$(h,k')^{1/4}/|hk'|$ over the two nonzero frequencies is at most
$12(1+\log m)^2$ by summing $d^{1/4}$ over common divisors and using $\sum_{d\ge1}d^{-7/4}<3$. Thus (7) costs $(qRz)^{3/4}$ apart from small factors. For each $q,R$,
\[
 \sum_{st z^{7/4}\le X^{2r}}z^{3/4}\le X^{2r}(1+V)^2
\]
by counting $t$ first. Summing also $q\le X^Y$ and $R\le X^e$ gives exponent $\tfrac74(Y+e)+2r=.99975$.

**Two nonzero frequencies, second row.** If $q$ divides at least one frequency, bound its complete sum by $q$. The sum of $1/|hk'|$ with the factor $(h,k',Rz)^{1/4}$ now gains $1/q$ up to a factor two and the logarithms above, since $(q,Rz)=1$. The exponent is at most $Y+\tfrac74 e+2r<.9$.

Otherwise (6) makes the $q$ factor exactly
\[
 K_q\left(1,\ \frac{hk'(h_i-h_j)}{c_i F_0^2\,st(Rz)^2}\right).           \tag{8}
\]
At fixed $q,h,k'$ its numerator is a fixed unit, regardless of the short roots. By (5),
\[
       st(Rz)^2\le X^{2r+2e}\le X^{149/375}<X^{.401}\le q .
\]
For a given denominator $l=st(Rz)^2$ the number of choices of $(s,t,R,z)$ is at most $3^{\omega(l)}$. At exponent two a prime is in both $s,t$ or in just one of $R,z$. At exponent one there are two choices. Distinct denominators give distinct residues in (8).

Split $s,t,R,z$ into dyadic blocks of the form $[a,2a)$ with lower endpoints $S_1,T_1,R_1,Z_1$. In a block write $N=S_1T_1R_1Z_1$. Hölder and (7) bound the sum of the absolute values of (8) over the tuples by
\[
 N^{3/4}\left(3 q^3\max_l 3^{\omega(l)}\right)^{1/4}.
\]
Use (7) pointwise on the $Rz$ part, bounding its common divisor factor by $(h,k')^{1/4}$ before summing frequencies up to $X$ in absolute value. Thus apart from small factors the block costs
\[
 q^{3/4}(S_1T_1Z_1^2)^{3/4}R_1^{3/2}
      \le q^{3/4} X^{(3/2)(r+e)} .
\]
Summing over $q$ gives exponent $\tfrac74Y+\tfrac32(r+e)=.99975$. This saving uses the specific shift in (8).

For clarity, all the small factors together in any of these sums cost below $X^{.00001}$. One upper bound is
\[
 X^{.000002}10^{12} D F_0 (1+V)^{2k+40}
        \max_{n\le X^3,\ (n,W')=1}(10^5 k)^{\omega(n)}.
\]
This allows for all boxes, at most $(2+2V)^4$ dyadic blocks, both signs of the frequencies, the coefficient estimate, divisor factors for squarefree arguments and the fourth moment multiplicity. For the last factor use $\omega(n)\le3V/\log Z$, and for the rest use the scale estimates in §1. In particular $m<X$ from (5) and the table. Hence the total absolute error before normalization is below $X^{.9998}$. As $N_0=.002X/W,\ I\ge1,\ d>35/k$, this costs less than $X^{-.0001}d^2$ after normalization.

## 4. Main term and its overlaps

For any compatible selected tests the main area factor is
\[
 U_0 V_0\,\frac{\rho(1-1/q)}{F_0 q}
       \frac1{st}\prod_{\ell\mid Rz}\frac{1-1/\ell}{\ell}.
\]
This is exactly the first part through $1/(F_0 q)$ times a finite residue calculation. At each sieve or short prime $\ell$ draw $p,u$ independently modulo $\ell$. Their zero tests have probability $1/\ell$ each and joint probability $1/\ell^2$. The ordinary roots and the $v$ test are distinct nonzero product classes for $pu$, with probability $(1-1/\ell)/\ell$ each. Different primes use independent residues. This reproduces the area factor also when $s,t$ share a prime. It represents only the completed main term.

Adapt [the square overlap calculation](../../credit/Square.md#overlap-in-the-square). Sum out the erased short coordinates in $P_{ij}$, giving a nonnegative coefficient at most $J_1^2\prod y(m_l)$ on the $k-2$ ordinary coordinates. For $P_{ij} S_q$ the local states are 1, a single local test $1/\ell-1_{\rm hit}$ in any ordinary or sieve slot, and the product of one ordinary and one sieve test. There are fewer than $4k$ states. A single test has absolute mean at most $1/\ell^2$ and second moment at most $1/\ell$. For two different tests the expectation of the absolute product is at most $4/\ell^2$, by the hit probabilities just given. Every state has absolute value at most one. Thus the absolute row sums of the local Gram matrix for constant, single and double states are bounded respectively by
\[
   1+20k/\ell^2,\qquad (1+20k/\ell)/\ell,\qquad 20k/\ell^2.
\]
Tensor over primes and use $2|ab|\le a^2+b^2$ on row coefficients. Inactive factors together cost at most $\exp(20k/(Z-1))$. At fixed sieve row $(a,b,c)$ extract $\prod_{\ell\mid abc}(1+20k/\ell)/\ell$. Ordinary primes then have factor $1/\ell$ times a multiplier bounded by $1+20k/\ell$ off $abc$, or $1+20k$ on $abc$. Expand the extra terms and remove the chosen primes from ordinary coordinates, using monotonicity of $y$ and at most $k$ owners per removed prime. This gives at most
\[
 I^{k-2}\exp(20k^2/(Z-1))\prod_{\ell\mid abc}(1+20k^2/\ell).
\]
Remove extra factors on the sieve row by the same expansion, with three owners and downward closed support. The remaining sieve sum is at most $L_q\exp(300k^2/(Z-1))$, including the extracted factors. Therefore the residue expectation of $P_{ij}^2 S_q^2$ is at most $(1+10^{-8})J_1^4 I^{k-2}L_q$.

To bound $L_q$ below, begin with all three integer slots coprime to $W'$ in the region, weighted by $1/(abc)$. The unrestricted harmonic sum up to $X^t$ on a slot differs from $\rho' Vt$ by at most $k^4$, with $\rho'=\varphi(W')/W'$. Replacing the slots one at a time by their linear measures costs at most $3k^4(1+V)^2$, since each section is an initial interval. For a repeated prime square in one slot or a prime shared between two slots, remove that square or both occurrences. This loses at most $6/(Z-1)$ in relative units. Excluding $q$ costs at most $3/q$ by the same argument. Since $\mathcal V\ge10^{-6}$, $1/\rho'\le24\log Z$ and $\rho'/\rho\ge1-1/k^2$, this proves
\[
 L_q\ge(1-10^{-8})(\rho V)^3\mathcal V.
\]

After inserting the box areas, $|J_i|=N_0 F_0$ and the normalization $N_0 I^k L_q^2$, the scalar left for each $q$ is at most
\[
 \frac{(1+10^{-8})^2}{1-10^{-8}}\,
 \frac{J_1^4}{I^2(\rho V)^2}
 \frac{|\mathcal I|}{q\mathcal V}\,\alpha_{\mathcal I}\alpha_{\mathcal J}.
\]
Here $J_1^4/(I^2(\rho V)^2)=d^2$. Finally $\sum_{X^y<q\le X^Y}1/q\le\log(Y/y)+200/V$ by [Removal §4](../../alternate/reserve/Removal.md), since $12/y\le195$. This proves (3).

## 5. Numerical consequences and the remaining region

Split each of the fourteen bins on the $q$ axis into 256 equal intervals $J=(y,Y]$. For each $p$ bin $I$ use the parameters of the rectangle $I\times J$. By elementary inclusion-exclusion its volume is
\[
 \mathcal V(I,J)=\sum_{i,j,l=0}^1
   (-1)^{i+j+l}\frac{(r-iA-jB-lwC)_+^3}{6w}.
\]
The [exact check](check.txt) gives
\[
 1.0001\sum_J \alpha_J\frac{Y-y}{y}
     \max_I\frac{\alpha_I}{\mathcal V(I,J)}
        <3993,
\]
with the sharper computed upper value $3992.6487020728$. Each slice is rounded upward to a multiple of $10^{-10}$.

For (1) subdivide each $J$ into intervals of length at most $\epsilon/100$, using at most $1+100|J|/\epsilon$ of them. Above any such interval the strip fits in an interval of width $2.02\epsilon$ on the $p$ axis by the Lipschitz property, allowing padding for endpoints. Intersect this interval with the fourteen bins. Their total width stays at most $2.02\epsilon$. Use (3) with the frozen parameters. The logarithms telescope within $J$ to $\log(Y/y)\le (Y-y)/y$. There are fewer than $4000+50/\epsilon$ subintervals in total. The $200/V$ errors and all the additive errors of (3) cost in units of $d^2$ at most
\[
 (4000+50/\epsilon)
 \left(2.02\epsilon\cdot 1.0001\cdot10^6\frac{200}{V}
      +14 X^{-.0001}\right)
   < 2.02\epsilon\cdot.001
\]
by $\epsilon\ge V^{-1/2}$. There are $k(k/11-1)$ ordered within-group pairs and $M_F\ge2.44073\cdot.99999\,kd$ on the stated mass inputs. Dividing gives (1) since $2.02(3992.6487020728+.001)/(2.44073\cdot.99999)^2<1355$. For (2) use the single rectangle $(.4999,.500001]^2$ and $\log(Y/y)\le(Y-y)/y$. Even with $10^{-12}$ added per $d^2$ for both errors, its cost is below $.001245$ per $d^2$, giving the stated ratio.

There is a quantitative limitation to (3). Consider **only** covering the square $[.489,.500]^2$ by rectangles charged according to that formula, in either orientation. Every contributing rectangle has both score caps one and $Y\ge.489$. Either row of the support table then gives $\mathcal V<.072^3/12$. On the square the logarithmic density in the second variable is at least 2. Even with arbitrary subdivision and ignoring errors, these upper charges cost at least
\[
       2\cdot.011^2\cdot12/.072^3 >7.78
\]
in units of $d^2$ for each ordered pair. Using $M_F\le 2.444032\cdot1.00001\,kd$ and $1-11/k>.99999$, this already costs over 1.30 in the ratio. This is a lower bound on the expense of this particular estimate. It gives no lower bound on actual shifted products. Wider regions still need other estimates, for example retaining at least one complete factorization in the count. The overall pair test is open.

To reproduce the arithmetic and the small congruence, inverse-energy and Gram examples from the checkout, run

    bash g41/wide.sh - <g41/pair/shift/check.py | cmp - g41/pair/shift/check.txt
