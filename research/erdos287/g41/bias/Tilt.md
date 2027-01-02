# Two signed short factors and a complete label

**Paper bound on the original sample.** The two-factor inequality below gives
$\Theta<.29628$ for the full signed [Score](../credit/Score.md). It leaves
the $.042$ target open. The argument uses the one-label and ordinary
residue estimates of [Upper](Upper.md), [Fixed](Fixed.md) and
[Short](Short.md). Those analytic inputs require review and formalization.

## Pointwise inequality

Let $M(C)=\langle\sum_i C_i\rangle/H$ and
$K(C,D)=\langle\sum_g\sum_{i\ne j\in g} C_iD_j\rangle/(tH)$ on the
actual sample, with ordered pairs and $t=H/11$. Keep $m=\langle1\rangle$.
For arbitrary real $A_i,B_i,g_i$ put
\[
 W_i=A_i^2,\quad D_i=A_iB_i,\quad J_i=B_i^2,\quad
 F_i=A_i g_i,\quad R_i=g_i^2-2g_iB_i.
\]
Apply $2uv\le u^2+v^2$ with $u=A_i(g_j-B_j)$ and $v=A_j(g_i-B_i)$.
Since $uv=(F_i-D_i)(F_j-D_j)$,
\[
 K(F,F)\le 2K(F,D)-K(D,D)+K(W,J)+K(W,R).                       \tag{1}
\]
If $W,D,J$ are short divisor sums, every term on the right uses
at most one complete factorization, even when $g$ uses a whole profile.

Set $c_i=F_i$ on primes and $\min(f_i^+,F_i)$ on composites. Then
\[
 U_g(Y_g-t)\le\sum_{i\in g}(f_i^+-c_i)+(\sum_{i\in g}F_i-t)_+.
\]
Each prime forces occupancy, and the composite difference is
nonnegative. Use $x_+\le x/2+zt/4+x^2/(4zt)$ with $z=.45$ to obtain
\[
 \Theta\le M(f^+)-M(c)+(M(F)-m)/2+zm/4
       +(m-2M(F)+M(F^2)/t+K(F,F))/(4z).                          \tag{2}
\]

## Short factors

Take $\eta=10^{-8}$, $Y=X^\eta$. Use the nonnegative even block
polynomial $E_i$ of [Removal §4](../alternate/reserve/Removal.md),
omitting the possible reserved prime. Define
\[
 Z_s(T_i)=\sum_{\substack{e\mid T_i\\p\mid e\Rightarrow p>Y}}
           \mu_{\rm Mob}(e)(1-\log_X(e)/s)_+,\qquad
 (A_i,B_i)=\sqrt{E_i}\sum_\nu(a_\nu,b_\nu)Z_{s_\nu}(T_i).
\]
All short terms use a single power of $E_i$. On the support of $g_i$
below, $E_i=1$.

| $420s_\nu$ | 20 | 40 | 60 | 80 | 90 | 99 |
|---|---:|---:|---:|---:|---:|---:|
| $10000a_\nu$ | −326 | −74 | −929 | −985 | −1528 | 8341 |
| $10000b_\nu$ | 190 | 410 | 642 | 778 | 649 | 3294 |

Write $[u,v]=\sum_{\nu,\lambda}u_\nu v_\lambda/\max(s_\nu,s_\lambda)$
and $w=[a,a]$, $d=[a,b]$, $j=[b,b]$. Here $d$ is a coefficient.
Use $d_{\rm hit}=J_1^2/(\rho VI)$ for the prime parameter of [Mask](Mask.md).
The estimates needed are
\[
\begin{split}
 M(W)&<1.002,\qquad M(J)<1.607,\\
 |K(D,D)-d^2|&<.00002,\qquad |K(W,J)-wj|<.00002,\\
 |K(C,P)-pM(C)|&<.00001M(|C|)+10^{-10},                         \tag{3}
\end{split}
\]
where $(C,P,p)=(F,D,d)$ or $(R,W,w)$.

For the first two lines the modulus exponent is at most
$.025+2(.00008196)+4(99/420)<.969$. Use the short moment calculation
in Upper term by term. Unequal ramp lengths preserve the decreasing
integrands and the same bound of 15 masks in the large-prime expansion.
The sum of absolute coefficient products is below 16. Thus even with
two $e^{-\gamma}/\eta$ factors the $10^{-30}$ errors cost below
$10^{-12}$. The difference $\min(s,s')-G_{2,\eta}(s,s')$ is positive
semidefinite by the monotonicity in Upper, with diagonal at most
$\eta$. Every entry is bounded by $\eta$ in magnitude, so the error
in $[u,v]$ is at most $\eta\sum|u_\nu|/s_\nu\sum|v_\nu|/s_\nu<49\eta$.
Use Upper's relative $10^{-10}$ no-hit errors and Mask (2)'s relative
$10^{-8}$ errors on the complete-cycle factors $A_1,A_2$. Mask §2
and Fixed §4 give $|H/(k d_{\rm hit})-1|<2\cdot10^{-8}$ since
$|\xi-1|<k^{-100}$. The pair count is $(k^2/11)(1-11/k)$.
These estimates give the first two lines with ample room. Factorization
of the two Poisson integrals occurs only after residue counting and
the collision estimate in Upper.

For the last line the partner exponent is at most
$.00008196+2(99/420)<.474$. With the short weight and fixed modulus
it fits $.4993$. First take $C$ constant on a prescribed multiset
of log intervals of up to five slots above $Y$, including the prime.
Use Short (2)–(3) with the interval cuts of Fixed §3, at most ten
cuts per multiset. The repeat and nonunit deletions of Short apply.
Allow two divisor rows in the modulus coefficient bound, giving at
most $100(1+V)^{2k}(32k)^{\omega(l)}$ since there are at most five
rows including the block and $k$ possible owners. This fits the same
$\tau(F_i l)^{16k}$ allowance. Above $Y$ replace $1/(p-1)$ by $1/p$
as in Removal §4. Below $Y$ the partner block is conditioned on the
first root being absent. Relative to no hits the block error proof
in Upper already allows $1/(p-2)$ and two owners. Its no-hit probability
is the ratio of the two-root to one-root probabilities. Thus the ratio
of the paired to single main factors, before the number of partners, is
\[
 \frac{A_2}{A_1}\frac{1+\delta}{\rho V}(p+\epsilon),
 \qquad |\delta|<10^{-9},\quad |\epsilon|<10^{-6},
\]
by the preceding kernel estimate. Multiplying by $(k/11-1)/t$
gives error below $5\cdot10^{-6}$ in the coefficient of $M(C)$.
This ratio is common to all boxes. Discrepancy errors are summed
absolutely, without dividing by any box count.

For $C=F,R$ refine the slots to widths at most $10^{-40}$ keeping
$g$ constant. Each ramp changes by at most
$2^5\cdot5\cdot21\cdot10^{-40}$, so replacing $C$ by a representative
costs less than $10^{-34}$ pointwise on the eligible set $S$ of Short.
Fewer than $10^{220}$ boxes of weight at most $10^5$ are needed.
The absolute discrepancy $e^{-.14V^{.1}}$ and power-saving errors
absorb that loss. To price the pointwise error use $M(S)<10^8$
by Mask (4), $|D|\le(W+J)/2$ and $K(S,W)+K(S,J)<10^9$ by the same
calculation with the eligible indicator from Short. This gives (3).

## Lower sum on complete profiles

Set $\ell=2z+2(d-1)$, $Q=10^7$, $w_0=\lfloor Qw\rfloor/Q$ and
$\ell_0=\lfloor Q\ell\rfloor/Q$. Both $\ell_0$ and $4z-\ell_0$
lie in $(0,1)$ and $w_0>1$. Define
\[
 L_i=c_i-\frac{\ell_0 F_i+F_i^2/3.187+w_0 R_i}{4z}.
\]
A choice of $|g_i|\le3$ gives
\[
 M(L)\ge .3245323+.57632907891003+.26251328526240
                +.03001711179115+.00404559305674-10^{-12}.         \tag{4}
\]
The five contributions are in order of number of factors. Put $g_i=0$
on unpriced cases. All omitted scores are still included in $M(f^+)$.

At total log size one take $n=46200,4200,714,252$ for $r=2,3,4,5$
respectively. The cells are $x_i=(d_i+u_i)/n$ with sorted integer
indices $d_i\ge1$, $0\le u_i\le1$ and $\sum u_i=q=n-\sum d_i$ in
$\{1,\ldots,r-1\}$. A subset of size $h$ has sum of $u_i$ between
$\max(0,q-r+h)$ and $\min(q,h)$. Insert the endpoints with the
appropriate signs into the subset expansions for $A,B$ to enclose
both on the whole cell. The empty subset contributes the constant,
and the full subset contributes zero. Unshrunken score bins align
with the mesh. Round the positive part of the score down.

For fixed $g$ the gain $L$ is concave in $A$ and affine in $B$.
Use the worse endpoint of $B$ from the sign of $g$, then the lesser
gain at the two endpoints of $A$. For a prime both are known exactly
and $c=F$. In [the checker](checks/tilt.py) floating point only
proposes an integer multiple of $1/Q$ for $g$. Both endpoints are
then evaluated downwards with integers. Use $g=0$ when the result is
nonpositive. Thus each advertised gain is nonnegative.

With one coordinate eliminated the unit cube slice has volume
$v(r,q)=\sum_{h=0}^q(-1)^h\binom rh(q-h)^{r-1}/(r-1)!$ by
inclusion-exclusion. Its barycentre has every coordinate $q/r$.
Since the density $1/\prod x_i$ is log-convex, Jensen gives the
lower cell mass in prime units
\[
 \frac{n\,v(r,q)}{\prod_j m_j!}\prod_i\frac{r}{r d_i+q}
\]
where $m_j$ denotes multiplicity of cell index $j$. This includes
all permutations with the ordered integral's reciprocal factorial.

For actual squarefree products use raw sizes $\log_X p$. Set $g=0$
on composites whenever a size is within $10^{-60}$ of a grid
endpoint. Everywhere retained, normalizing by $\xi$ gives the same
cells and the true shrunken score indices agree with those used
above. Ramp changes under normalization cost less than $10^{-90}$
per ramp by the same subset bound and $|\xi-1|<k^{-100}$. Thus
$L$ exceeds its cell bound minus $10^{-80}$ on these events. Apply
Fixed (3) at divisor one to each multiset with the strips removed.
Normalization supplies the same $1/\xi$ as in the prime denominator.
The strips cost below $10^{-25}$ by the union bound with $50001$
endpoints per slot, width $4\cdot10^{-60}$, density at most $50000^5$,
gain at most 10, and elimination of another variable. This proves (4).

Since $c_i\le F_i$, the nonnegative lower bounds also give
$w_0 R_i\le |F_i|+10^{-79}S_i$, so
$|g_i|\le |A_i|+2|B_i|+10^{-38} S_i$ by the quadratic inequality.
By Cauchy and (3), $M(|F|)<4$. As $R_i\ge-J_i$, $M(|R|)<6$.

## Substitution

Use $M(f^+)<1.01524$ from [Marginal](Marginal.md), $m\le1.00001$
and $t\ge3.187$ from Mask and [Survival](Survival.md). Combining
(1)–(4) gives
\[
 \Theta\le 1.01524+1.00001\frac{(z-1)^2}{4z}
           +\frac{wj-d^2}{4z}-M(L)+\mathcal E,\qquad
 \mathcal E\le\frac{(2\cdot4+6)10^{-5}+2(.00002)+(4+6)/Q+10^{-8}}{4z}
 <.000101 .
\]
The last two numerator terms include coefficient rounding and
additive errors. Before this allowance the price is below $.296175$,
giving $\Theta<.29628$.

Reproduce [the finite check](checks/tilt.txt) from the project root.

    bash g41/wide.sh - <g41/bias/checks/tilt.py

For the signed 64-bit arrays the absolute coefficient sum bounds the
box endpoints by $100Q$. The checker bounds $|g|\le3$, the endpoint
products by 8 and the credited gain by 10 in real units. Thus penalty
numerators have magnitude below $2000Q^2$. In the density product
the largest coordinate is divided out first, so the initial factor
is at most five. Subsequent factors are at most one with intermediate
multipliers at most 11. The $10^{14}$ density unit fits these bounds.
Accumulated sums and final comparisons use Python integers. This
verifies the numerical part only. There is no spectral input, GRH
assumption or redraw of any partner.
