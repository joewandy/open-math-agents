# What is needed from the prime estimate

This section specifies the analytic dependencies in [the theorem](Theorem.md). We give the reduction to a **single upper sieve on the partner of a prime**, and the parameter checks for adapting [G23](../g23/weighted/distribution.md). The prime estimate below is an input to the result. Neither the prime theorem at Peng's published parameters nor an estimate counting products instead of primes is sufficient by itself. We give the relevant distribution statement explicitly to make that distinction testable.

## 1. Four groups on one progression

Use the theorem's $j,J,k,M,R,L$, and put

```math
\eta=1/R,\quad S_0=k^{900k},\qquad S=kRS_0,\qquad U=4S<k^{902k}.
```

Divide the $k$ labels equally among groups $g_i=0,1,2,3$, with within-group indices $0\le l_i<k/4$. Choose integers

```math
h_i\in[g_i S+l_iS_0,\ g_i S+l_iS_0+S_0/100].
```

Thus $g_iS\le h_i<g_iS+\eta S$. Use the [G22 simultaneous translation](../g22/local/geometry.md) with this one change of intervals. Here are the details that depend on the scale.

For $p\le2k$ prescribe $h_i=(r+1)p^a\bmod p^{\lceil k/(p-1)\rceil}$, writing $i-1=(p-1)a+r,\ 0\le r<p-1$. The modulus product is below $k^{8k}$. Each interval retains at least $k^{891k}$ choices. The valuation of each difference at these primes equals the smaller endpoint valuation. Require the $h_i$ to be distinct modulo $2k<p\le k^5$. For the alternative character input below, add the single prime $p_*>2k$ if present. The sum of forbidden fractions at any step remains below $10k$ by the estimate $2\log(k^5)/\log(2k)$ for the medium prime reciprocal sum and at most $k^{-4}$ extra cost. The [G22 truncated counts](../g22/local/geometry.md#positions) retain the rounding allowance $k^{420k}$ even for one extra prime. Conditional on the other coordinates the chance of any specified residue at a remaining prime $p>k^5$ is at most $2/p+k^{-460k}$. The bound for two edges sharing such a prime is, summed over all edges and primes, at most

```math
\frac{k^4}{8}\left(8/k^5+2U k^{-920k}\right)<1 .
```

Thus one can choose the shifts so every such prime divides at most one difference. Each difference is larger than $S_0/2$ and has a large prime factor, since its small part divides the modulus product.

Form $D$ from $p^k$ for every $p\le2k$, and $p^{a+1}$ for every large prime dividing a difference to exact power $p^a$. Form $c_i$ from the exact small powers of $h_i$ and the large powers $p^a$ on incident edges. Choose $1\le u\le D$ divisible by the small powers of $D$. At every large prime put $u=-h_i\bmod p^a$ for either incident endpoint. Choose a lift avoiding both zeros modulo $p^{a+1}$. All other endpoints are already units. Then

```math
c_i T_i(n)=Dn+u+h_i,\qquad T_i(n)=A_i n+b_i,\quad
 A_i=D/c_i,\quad b_i=(u+h_i)/c_i .
```

Every $p\mid D$ divides every slope and no intercept. For $i\ne l$, $|h_i-h_l|$ divides both $c_i,c_l$ strictly, by the other incident edges. In the coordinate $T_i$ the other roots are $(h_i-h_l)/c_i$, nonzero with absolute value below one. Every prime dividing a numerator, denominator or cross determinant divides $D$. These roots are distinct units at all other primes.

We have $c_i\le k^{8k}U^{k-1}<k^{1000k^2}$ and $D\le(2k)^{2k^2}U^{k(k-1)}<k^{1000k^3}$. Also $D>8S$ by the small factors alone, since $\log D\ge k\vartheta(2k)>k^2$ by [Rosser–Schoenfeld, Theorem 4](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7). Set

```math
X=SM/D,\qquad V=\log X,\qquad Z=2^{k^{3/2}},\qquad
 W=\prod_{p\le Z} p,\qquad w=\varphi(W)/W .
```

On the alternative route exclude $p_*$ from $W$. All primes of $D$ are below $U<Z$ and avoid $p_*$. Use $W'=W$ unless a prime was reserved, in which case $W'=Wp_*$, and write $w'=\varphi(W')/W'$. All variable divisors avoid $W'$.

Take the sample

```math
(1-4\eta)X<n\le (1-3\eta)X
```

in any class $n_0\bmod W$ avoiding all roots. Its reference length is $N=\eta X/W$. The endpoints for $T_i$ are $x_\pm=A_i(1-c_\pm\eta)X+b_i$, where $c_-=4,c_+=3$. They are between $X$ and $2DX$ as $A_i\ge2,\ b_i\le2D$. In particular

```math
V>2^{9000J k^2},\qquad .99L<V<L,\quad
 \log F_i\le\log D+Z\log Z<2^{k^{1.6}},\qquad F_i=A_iW .
```

These follow by taking logs using $\log L\ge10000J k^2\log2-1$. Also $c_i<V^{1/8}$, $R(u+h_i)<SM$ and $R<V$. The reduced fixed residue is $A_i n_0+b_i\bmod F_i$. Each root height is below $F_i$, and $\varphi(F_i)=A_i\varphi(W)$. The class is selected before applying any prime estimate.

## 2. Precise distribution input

Write $v=\log x$, with $x=x_-$ or $x_+$ at label $i$. Use the von Mangoldt function $\Lambda$. In addition to single-prime control as in item 1 below, require item 2 for the following coefficients, uniformly for the reduced fixed classes above.

1. For the ordinary expansion with moving modulus $q\le X^{.019}$, use [Peng v1 (6)](https://hexagonmath.org/pdf/2612.00039v1#page=9) with the individual $10^8x^{31/32}\log(2000 F_i q x)$ error allowance of [G22](../g22/local/count.md#counting-the-mass-and-single-primes), or the weighted mean replacement in [G35 Classical](../g35/Classical.md). In the latter case use its mean error $x\exp(-.3v^{.1})$ after restoring divisor powers, for complete moduli prime to the reserved prime.
2. In the [estimate (D) notation](../g22/local/distribution.md#estimate-used) choose a second label $j'\ne i$ for the main root $a=(h_i-h_{j'})/c_i$. Let $q$ be squarefree, $(q,W'D)=1,\ q\le X^{.019}$, in a dyadic interval $[x^\theta,2x^\theta)$, $0\le\theta\le.019$. At each prime of $q$ choose any one other root, excluding the main one. Call this system $u_q$, including the empty choice. Allow $|\gamma(q,u_q)|\le\tau(q)^2$. The independent coefficient $\lambda_t$ is the convolution of the two upper Rosser coefficients below, divided by $(100V)^{4\cdot10^{18}}$. Use squarefree $t$ with $(t,qW'D)=1$. The required bound is

```math
\left|\sum_{q,u_q}\gamma(q,u_q)\sum_t\lambda_t
\left(\sum_{\substack{m\le x,\ m=A_i n_0+b_i\ (F_i)\\m=a\ (t),\ m=u_q\ (q)}}\Lambda(m)
 -\frac{x}{\varphi(F_i)\varphi(qt)}\right)\right|
 \le x\exp(-v^{1/100}/4).                                      \tag{D38}
```

The first upper coefficient is on $Z<p<X^{10^{-12}}$ at level $X^{.000004}$, the second on $X^{10^{-12}}\le p<X^{1/4}$ at level $X^{.553}$. Use the [prefix convention of G22](../g22/adversarial/switch.md#direct-and-reversed-sieves), omitting $p_*$ throughout when applicable. The total level available to the main coefficient is thus $X^{.553004}$. The bound uses a single prime in the inner sum, with divisibility tests on its partner. It does not assume an asymptotic count of pairs.
## 3. Checking the distribution calculation

The following is a proposed paper derivation of (D38) by changing the parameters and support in [G23 distribution](../g23/weighted/distribution.md). The argument also gives an alternative to its spectral step. We retain (D38) as an explicit verification boundary. The inputs for this derivation are identified here and in [Spectral](Spectral.md).

**Scale.** Use $H_*=100(10^{18}+20+J)$, $\tau_*=5\cdot10^{-11}$, and $b'<2\cdot10^{12}$ as in [G22 §2](../g22/local/distribution.md#2-accounting-for-the-starting-scale). The rational checks give $10^6b'(k+3)H_*<k^{1.1}$, $10^6(k+3)H_*k^{-1.2}<10^{-100}$, $10^{100}<Jk^{.2}$ at $j=2402$. These persist since $(1+1/J)^{10}<2$ and $k$ doubles. Thus for $v'\ge v/2$

```math
(10^{100}F_i k(2+v'))^{2^{k^{1.8}}}\le \exp((v')^{.001}/100). \tag{D1}
```

At the lower endpoint two logarithms give less than $2k^{1.8}$ on the left, more than $4J k^2$ on the right. The ratio of the first logs decreases. Also

```math
F_i^{100} e^{1000v^{7/12}}(2+v)^{1000}\max\tau(n)^h\le x^{10^{-26}}, \tag{D2}
```

for either $n\le x^{10k}, h\le 10^4 H_*$ or $n\le x^{10},h\le10^4(k+3)H_*$. Use
$\tau(n)\le n^z(1-2^{-z})^{-2^{1/z}}$ at $z=k^{-1.2}$. The exponent of $x$ from the first factor is below $10^{-100}$ after the power $h$. The logarithm of the constant is below $2^{k^{1.3}}$. In the small prime split of the mean estimate the reciprocal parameter $4h_0/(\tau_*/2)$, $h_0=2\cdot10^{18}+100+J$, is also below $k^{.1}$. This handles increasing $J$ without fixing the divisor power at its first value.

**Boxes.** Split the main modulus at dyadic length $x^\xi$. If $\xi+\theta<.5-\tau_*$, apply the complete modulus mean estimate of [Peng pp. 11–12](https://hexagonmath.org/pdf/2612.00039v1#page=11) or the alternative in §4 below. The fixed factor and rounding fit in $\tau_*/2$. For all larger boxes retain the roughness and fourfold Heath–Brown decomposition used there. After normalization of at most eight exponents to sum one, either there is a smooth variable of exponent $m\ge.465$ or a subproduct of exponent $\nu\in[.065,1/3]$. If no such subproduct exists, the exponents below .065 sum to less than .065 by a minimal crossing, and at most two exceed $1/3$. Those two cannot both be below .465. The long individual variable must be smooth by the restrictions on the Möbius variables. In the subproduct the longest variable has length at least $x^{.065/8}/2>x^{1/128}$, enough for the ratio estimate.

**Placing the long prime factors.** Put $b=.553$. At each odd place the sum of the earlier base-$X$ exponents plus three times the current exponent is at most $b$, by the upper Rosser prefix rule. The coefficient two works at every place by monotonicity. In each dyadic box meeting the support choose a single witness and plan at those lengths. There are fewer than $10^{13}$ factors. Doubling endpoints costs less than .000001 in total, and changing the base from $X$ to $x\ge X$ can only decrease the exponents at the witness. This chooses the partition before separating the sums. No extra tests depend on the free variables in the sums.

* Type I uses two capacities .185 and .406, reserving .000004 for the short factor in the second and the indicated enlargement in both. Their sum suffices. At each step one bin can take the next factor because the sum of remaining capacities dominates twice its length.
* Type II takes $W_0=\nu-\theta-.000002$, positive and at most $1/3$. Use the [six placements of G22](../g22/triple/packing.md) rescaled from .5661 to $b$, with first capacity $W_0$, middle $4b/9$, last $2b/3-W_0$ and shared middle-plus-last bound $b-W_0$. That placement proof uses only $0\le W_0\le 2b/3$. In particular, if the remaining shared capacity is below either remaining individual one, use the first and that bin for the rest by the two-bin rule. Otherwise, after the first six factors both remaining individual capacities exceed $b/9$ and every remaining factor is at most $b/9$. Put the short divisor in the last bin. Thus for the actual ideal exponents

```math
s\le W_0+.000001,\quad d\le4b/9+.000001,\quad
 f\le 2b/3-W_0+.000005,\quad d+f\le b-W_0+.000005.
```

In particular $\xi=s+d+f\le.553006$, and $\beta=\nu-\theta+d+f\le.553007$.

This is the unmarked placement from the **product** part of G23 applied only to the main sieve factors. The variable counted in (D38) is still a prime power with von Mangoldt weight. Its decomposition, the small-modulus mean, the smooth case and the ratio comparison must all follow the **prime** calculation. On the long sieve slots use the [Fourier tests, ordering and coloring](../g22/triple/distribution.md#keeping-the-factors-disjoint) of G22. Use the short divisor as a single independent coefficient. The number of interval tests and slots fits the same normalization $(100V)^{4\cdot10^{18}}$. At a nonempty assignment the sum of the two exponents indexing the Type I split is at most .553006, including dyadic enlargement. The greater sum of the two capacities is not substituted for the actual modulus length.

**Dispersion.** Use [G22 shared distribution](../g22/adversarial/shared-distribution.md) through (5), with the preceding placements. We spell out the points that can change when the underlying variable is a prime and the support is shortened.

For Type I the class at $F_i$ is fixed and the auxiliary class is separated before squaring on the free variables. The diagonal, the complete zero frequency, and both remaining length terms fit by [Spectral](Spectral.md). The original calculation with (22) instead uses G23, typeI since $\xi-.406\le r\le.185$, where $r$ here is the exponent of the first factor.

In Type II write $N_1=x^\nu,\ M_1=x^{1-\nu},\ Q=x^\theta,\ S_1=Qx^s$, and factor the main modulus as $s_0 a b_1$ in the three bins, with $r_1=a b_1$. Set $A=x^d,\ E=x^f,\ R_1=AE$. These letters are local. Clear the main root denominator, calling the new numerator $\mathfrak a$. The fixed congruence uses one residue of the short variable at $F_i$ and its corresponding long residue. The color restrictions of $s_0,a,b_1,q$ are retained in both squares, averaging over colors only at the end. Fix the auxiliary modulus and its entire root assignment on the outside of the first Cauchy inequality, together with the long variable and $s_0$. Thus the two columns have identical unit conditions on $s'=s_0 q$. The shared length is $S_1$, including the full $Q$. The norm prefactor costs $M_1 S_1\exp(v^{.001})$ by (D1). Normalize the square at $M_1 N_1^2/S_1$.

Use the base, mixed and comparison estimates in [the first square](../g22/adversarial/shared-distribution.md#the-first-square-and-the-common-class). In the base moments, the remaining main divisors are counted on the progression $(mn-\mathfrak a)/s_0$ of step $mq$. Its available length divided by step has scale $N_1/S_1\ge x^{.000001}$. The mixed-term retained modulus is below $x^{.574}$ including the small Möbius divisor and fixed factors, whereas $M_1>x^{.66}$. For $\Delta=(r_1,r_2)$ the joint class forces $s'\Delta\mid n_1-n_2$. Outside the diagonal one discards $\Delta>\exp(v^{1/16})$ by counting that single class twice as in G22. On the retained set
$F_i\Delta s'\le N_1\exp(-3\sqrt v)$.
The actual zero frequency has density $1/[s'r_1,s'r_2]$ on compatible short pairs. The ratio average restores $1/\varphi(s'\Delta)$, giving precisely the comparison density. This uses [Peng (15)](https://hexagonmath.org/pdf/2612.00039v1#page=16) with the indicated long short-box factor, or §4. No ratio constraint is deleted at the auxiliary primes.

Strip $\Delta$ as in [G22 (3)](../g22/adversarial/shared-distribution.md#the-shared-correction-and-the-second-square), denoting the remaining factors again by $r_i$. Put $K=N_1/S_1,\ H_1=R_1^2S_1/M_1$. Here $\log_x H_1<.22$ and $H_1/A<x^{-.038}$. The real phase in that identity costs less than the previous power budget since $H_1 x^{10^{-12}}/x<x^{-1/3}$. Fix $t=(n_1-n_2)/s'\ne0$ and $h\bar a\bmod q\Delta$, where $h$ is the first Poisson frequency. The only inner variables are $a,h$. The inverse condition on $c=n_1 r_2,\ z=n_2 b_1$ is $(\Delta a z,c)=1$. The fixed correction phases, after multiplication by $h$, are outer data. Count the decompositions of $c,z$ by their divisor functions. Cauchy and then replacement of the two outer ranges by nonnegative smooth cutoffs give the factor $Q/(A R_1^2 N_1^2)$ in [G22 (4)](../g22/adversarial/shared-distribution.md#the-shared-correction-and-the-second-square).

After opening, $q\Delta\mid ha'-h'a$. At zero determinant pay for **every** $q$, giving $Q^2 K H_1/A$, with exponent $2\beta-d+4\theta-1<-.0023$. Otherwise $q$ divides a nonzero determinant, costing a divisor power. The norm squared is at most $K A^2 H_1^2$ up to (D2) and the cutoff losses, by the line count $1+O(H_1(a,a')/A)$ and the summed gcd bound in [G22](../g22/adversarial/shared-distribution.md#spectral-evaluation). The full five exponents and payment are checked in [Spectral](Spectral.md) using the signed spectral theorem. Alternatively use the G23, unmarked, budgets and typeII inequalities to apply Peng (22). For the latter, $2\beta-d<.92362,\ 2\beta+3d<1.92362,\ (624\beta+551d)/256<1.91531$ by the numerical checks. The two resulting exponents are below $-.00018$.

In either spectral calculation one now uses the [G23 box and boundary summation](../g23/weighted/distribution.md#from-a-packing-to-a-distribution-bound). In particular the gain after the roots exceeds $\tau_*/4$, the box errors are bounded by $x\exp(-v^{1/30}/4)$ and $x\exp(-v^{1/16}/40)$ before accumulation, and (D1) pays for retained boxes and divisor moments. The roughness removal and short-box discards are the prime ones of [Peng §5](https://hexagonmath.org/pdf/2612.00039v1#page=12). This is the claimed application of those proofs to (D38), as distinct from invoking Peng's Theorem 5.1 at different parameters.
## 4. Character alternatives and limits of the claim

One can take Peng (6) and the character input to (15), with the strong zero-free result cited there. This retains dependencies that have not been re-established here. For the other route use [G35 Classical](../g35/Classical.md) and [G35 Ratios](../g35/Ratios.md), including the cited explicit estimates in [G32](../g32/Inputs.md). The only new numerical issue in those proofs is the decrease from $\log k>3900$ to $\log k>1664$. In particular

```math
v^{.001}>10^{100} k^{100}(1+\log v)^{100}
```

still follows from $\log v>5000 J k^2$. Take logs at the lower endpoint, using $J\le k$, and the ratio then increases. All of (D1), (D2), $V\le v\le1.01V,\ .99L<V$ hold.

In this route reserve $p_*$ **before** constructing the shifts. Use the possible single exceptional primitive character for height and conductor through $Y_0=\exp(L^{.4})$ in the strip $\Re s\ge1-1/(20\log Y_0)$, as in [G35](../g35/Classical.md#reserve-a-prime-before-choosing-the-sample). Its conductor exceeds $L^{.7}$ by the explicit real zero separation there. Since $\log8+2k\log(2k)<.7\log L$, a prime $p_*>2k$ divides that conductor. It is below $X^{10^{-12}}$. If no exception occurs there is no reserved prime. The construction keeps $F_i$ and the moving moduli prime to this prime. In particular $1-1/(2k)<w'/w\le1$. Omitting one possible prime from a **nonnegative upper sieve** is harmless for majorization. There are no negative profile terms requiring a correction for this omission.

For the complete modulus mean split primitive conductors at $\exp(v^{.1})$, with upper length $H_2=x^{.5-\tau_*/2}$. Use the [G35 discrepancy and mean argument](../g35/Classical.md#primes-products-and-small-complete-moduli). The first range uses the error $Y_0^{-1/6}$ per character after restoring lost prime powers. In the other range the terms after removing the conductor multiplier are bounded by $x\exp(-v^{.1}),\sqrt x H_2,x^{2/3}\sqrt{H_2},x^{5/6}$, with factor $10^6(1+v)^{10}$. Restore divisor powers by Cauchy and (D1). This gives the error in item 1, also for all small complete moduli in (D38).

For the ratio comparison use [G35 Ratios, (1)–(3)](../g35/Ratios.md). The lower endpoint $x^{1/128}/2$ for a factor permits the $\sqrt T$ convolution cutoff there. Use the smaller prime-count cut $v^{.07}$ on the moving moduli in place of $v^{1/3}$ throughout the actual and comparison terms. It still gives a saving $\exp(-.2v^{.07})$ by the progression moments. It dominates the cost of $\Delta\le\exp(v^{1/16})$. At fixed $F_i\Delta s'$ and $\Delta$ the splittings and labels cost at most $(2k)^{2v^{.07}}$. Their logarithm and those of the truncated weights, reciprocal sums, fixed factors and stripped intersection are bounded in total by

```math
10^{30}\big((1+\log k)v^{.07}+v^{1/16}+v^{.001}\big)<v^{.1}/10.
```

The modulus avoids $p_*$. The power gap $S_1/N_1\le x^{-.000001}$ easily pays the ratio length requirement. This is the use of the second character argument. It supplies no estimate on nonzero determinants.

**What remains conditional.** The displayed application of the earlier proofs, including the separation of the two column coefficients and the ratio restoration, is an analytic argument for review. It is not a locally checked theorem about primes. Both spectral calculations retain that common dependency. If one accepts only the finite results, one obtains the implication from the sample, geometry and moment bounds in [G38Bridge](lean/G38Bridge.lean), the prime charges in [G38Defect](lean/G38Defect.lean), the unconditional attainment and endpoint restrictions, and the length calculations. They alone do not exhibit any prime pair at the assigned cap.
