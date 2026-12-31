# G41 · A pair beyond the last possible start

**Paper theorem from the analytic inputs below.** Set

```math
k=11\cdot2^{4079},\quad J=4083,\quad R=10000Jk^2,\quad M_0=2^{2^R}.
```

For every integer $M\ge M_0$ there are consecutive integers

```math
\frac{2.997}{8.0001}M<z<z+1\le M
```

omitted by **every** exact sum of distinct unit fractions with denominators in $[2,M]$. In particular every increasing list of such denominators ending at $M$ and summing reciprocally to one has a successive difference of at least three.

The [integer comparison](family/README.md) gives the exact first covered family index. The simpler sufficient condition $M\ge2^{2^{2^{8192}}}$ covers the assigned $M=42\cdot30^{2^{2^{8200}}}$. The assignment with 434 in place of 8200 is below the new threshold. Previously [G39](../g39/Assigned.md) obtained a pair above $.332M$ at the larger assignment. [Exact lists](../g40/Assigned.md) can start at $.36M$ there. The new lower endpoint is above $M/e$. This distinction is essential.

Read the [three corrections and audit boundary](Review.md) as part of the proof. We apply them in the sieve input here, in the [smooth estimate](spectral/Costs.md#domain) and in the [Fourier bounds for the reduced level](assign/Reduced.md#column-at-the-second-cusp).

## Proof dependencies

The two changes with respect to the eleven groups in [G39](../g39/marks/Return.md) are a larger support for the short polynomial and a different distribution estimate for pricing two primes. Simply increasing the support in the earlier proof fails. The [history of the failed support test](Challenge.md) also records why the first proposed replacement did not work.

* Use the [effective character estimates](../g39/Characters.md), [preparation](../g39/Preparation.md), [smooth-factor proof](../g39/Smooth.md), [first square](../g39/Columns.md) and [off-diagonal reduction](../g39/OffDiagonal.md) with the changes specified below. Use the signed classical inequality of [Spectral](../g39/Spectral.md) for the smooth sum. For Type II use the trace identities, transforms, regular-spectrum bounds, (20), Lemma A.2 and fixed option in (22) of [Peng v1, Appendix A](https://hexagonmath.org/pdf/2612.00039v1#page=23) with the cusp normalization of [Pascadi v2, Lemma B](https://arxiv.org/pdf/2404.04239v2#page=13). This includes the $7/64$ bound on exceptional parameters. The gain in the second column is proved here.
* Use the signed weights in [G23](../g23/weighted/count.md) and the direct [expectation proof (L1)–(L7)](../g39/Sieve.md) after the short tilt and for the long sieve. Use $K=1+10^{-15}$, $Z=2^{k^{3/2}}$, and the [reciprocal totient correction](../g39/marks/Review.md). This replaces the previous reference to the numerical argument of [Bordignon, Johnston and Starichkova v6, Proposition 13](https://arxiv.org/pdf/2207.09452v6#page=14). See [Sources](../g39/Sources.md) and [Evidence](../g39/Evidence.md) for versions and scope.
* The numerical premises are the directed [price and coverage check](assign/Packing.md), [reversed prefix check](reverse/Packing.md), [length inequalities](assign/algebra.txt) and [scale check](scale.txt). [Lean](lean/README.md) separately checks the arbitrary-tail implication and the path from six moment bounds and arithmetic geometry to an ordered-list gap. It does not prove the analytic estimates or the threshold.

## One sample and two polynomials

Take the construction in [Setup](../g39/Setup.md) with the eleven-group substitutions of [Return](../g39/marks/Return.md#one-class-at-all-eleven-groups). Use $B=\log M$ to reserve at most one prime $p_*>2k$ before choosing positions. Put $S_0=k^{900k}, S=10^6 k S_0$, so $11S<k^{902k}$. There are $k/11$ labels per group $g=0,\ldots,10$. The construction puts

```math
gS\le h_i<(g+.0001)S,\qquad c_i T_i(n)=Dn+u+h_i.
```

The $T_i$ are primitive linear forms. Differences of shifts divide both incident $c_i$ strictly. All primes of $D$ divide every slope and no intercept. Other roots in each tested coordinate are distinct and nonzero away from $D$. The construction only needs the separation $>S_0/2$, the bound on $11S$ and the same small-prime congruences. Its bounds $D<k^{1000k^3},\ c_i<k^{1000k^2}$ still hold.

Put $X=SM/D,\ V=\log X,\ Z=2^{k^{3/2}}$. Take the single class of $n$ avoiding every root modulo $W=\prod_{p\le Z,p\ne p_*}p$. Take $W'=[W,p_*]$, or $W'=W$ without a reservation. Use $w=\varphi(W)/W,\ w'=\varphi(W')/W'$. The sampled values satisfy $2.997X<n\le2.999X$ on this class, of continuous mass $N_0=.002X/W$. At either transformed endpoint $x$, $X\le x\le10DX$ and $v=\log x$ satisfies

```math
V>2^{9000J k^2},\quad \log v>5000J k^2,\quad
 \log F<2^{k^{1.6}},\quad c_i<V^{1/8},\quad
 \log(10D)<V^{.005}.
```

Indeed $\log k<J\log2,\ \log B\ge R\log2-1$ and the fixed class modulus is $F=(D/c_i)W$, with $\varphi(F)=(D/c_i)\varphi(W)$. All the small-factor comparisons of Characters and Spectral hold here. In particular the reserve is common to all the labels. All hits are primes $>M/c_i$.

Use the weights of [Price](../g39/Price.md) with

```math
\ell=\log k,\quad h=\frac{.01249V}{k(\ell-19)},\quad
 Y_0=10^{-14}V,\quad \delta=.0125,\qquad \lambda=.474 .
```

For $y(m)=1_{\log m\le Y_0}/(1+\log(m)/h)$ let
$I=\sum y(m)^2/m,\ J_1=\sum y(m)/m$ over integers coprime to $W'$. Use

```math
P(n)=\sum_{\rm rows}\prod_{i=1}^k\left(y(m_i)
 \prod_{p\mid m_i}(1/p-1_{p\mid T_i(n)})\right).
```

Rows have squarefree product coprime to $W'$ of size at most $X^\delta$. In $Q_l$ replace the $l$-th weight $y(m_l)$ by $1_{e^{Y_0}<m_l\le X^\lambda}$, keeping its local factors. Apply the size bound $X^\delta$ to the other coordinates only, and squarefreeness and coprimality to the full row. Set

```math
Q=\frac{J_1}{wV}\sum_l Q_l,\quad
 T=\frac{kJ_1^2}{wVI},\quad M_d=I^{k-d}J_1^{2d},\quad
 [H]=\frac{\sum_n H(n)}{N_0 I^k}.
```

Let $C_g$ be the number of prime hits in group $g$ and $C=\sum_g C_g$. Every bracket uses the same progression and endpoints, with **no approximation** to the normalizing power $I^k$.

## Harmonic and single-prime estimates

The [directed inequalities](scale.py) give $2828<\ell<2831$ and

```math
\ell-20<\log(1+Y_0/h)<\ell-19 .
```

Indeed $2.718^{20}10^{-14}(\ell-19)>.01249$ and
$2.719^{19}(10^{-14}(\ell-19)/.01249+1/k)<1$.
Use the two harmonic sums of Price, each with error $k^4$. Here $h/Y_0,k^4/(w'h)<10^{-20}$ and $1-1/(2k)\le w'/w\le1$. Thus with $a=10^{-10}$

```math
35<\frac{.01249(1-a)(\ell-20.001)^2}{(1+a)(\ell-19)}
 \le T\le
 \frac{.01249(\ell-18.999)^2}{(1-a)(\ell-19)}<36.
```

The ordinary mean log sum is at most $kh J_1/I<.0124901V$. After allowing four marked log lengths $Y_0$ the reserve is still greater than $.000009V$. The variance sum is at most $1.01khY_0$, so the product truncation costs less than $10^{-9}$ by Chebyshev. The independent reference model in Price therefore gives the same relative error $10^{-8}$ against $M_d$ for $d=0,1,2$. Repetitions and differences from the local reference still cost at most $(k+3)^2\sum_{j>Z}j^{-2}$ and $\prod_{p>Z}(1+10(k+1)^2/p^2)-1$ respectively.

For the terms involving $Q$, apply [the second polynomial](../g22/adversarial/shared.md#a-second-polynomial) with the estimates of [Return](../g39/marks/Return.md#rechecking-the-moments). The harmonic mass through $X^\lambda$ coprime to $W'$ differs from $\lambda wV$ by less than $10^{-12}wV$. The removed initial part costs at most $2\cdot10^{-14}wV$. In the reference comparison the untested long coordinate must match or contribute zero. It cannot match a short coordinate. Thus the $Q_l^2$ and $P Q_i$ at prime $i$ main terms gain this long mass in place of $I$ and of one $J_1$ respectively. On deleting error primes drop the lower cut of that coordinate, giving the same enlarged references and $10^{-9}$ relative error as in Return. The long coordinate is outside the ordinary product cut.

For untested terms $2\lambda+2\delta=.973<.98$ absorbs all rounding. The modulus for a single prime test has moving part through $X^{\lambda+2\delta}=X^{.499}$. Use (3) of Characters including the divisor weights, at both endpoints. This uses its effective large-sieve bound and does not use the old $31/32$ error at the increased support. The $k^2$ summations and extra logarithmic factors including $(1+V)^{4k}$ cost less than $\exp(V^{.005})$.
Removing higher prime powers adds at most a constant times $\sqrt{10DX}\log(10DX)\,X^{.499}$ times the same type of factors, negligible in the normalization. Prime log weights differ from one by at most $\log(10D)/V$. For the signed mixed term charge $k\log(10D)\sqrt{[P^2][Q^2]}/V$ by Cauchy. With $e_0=10^{-5}$ this proves

```math
\begin{gathered}
 [P^2]\le1+e_0,\qquad (1-e_0)T\le[P^2C]\le(1+e_0)T,\quad
 [P Q]\le e_0 T,\\
 [Q^2]\le(\lambda+e_0)T+e_0 T^2,\qquad
 [P Q C]\ge(\lambda-e_0)T-e_0 T^2.                       \tag{14}
\end{gathered}
```

## Distribution on the required coefficients

We need the two assertions of [marked distribution](../g39/marks/Distribution.md#exact-support) at the present scale. Use auxiliary squarefree $q_{\rm all}\le X^{.025}$ with primes at most $X^{10^{-14}}$, independent root choices and the same coefficient bound. On the direct side use the labelled cells and levels of [Packing](assign/Packing.md), including each term of the negative comparison separately. On the reverse side use the unrestricted product count of each negative profile as main numerator, with its smallest labelled bin distinguished and upper level .56986. The added short divisor has exponent at most .000004 in both versions. The error at each endpoint before the exterior coefficients is $x\exp(-v^{.01}/4)$ as in (6) of Preparation.

Here are the changes proving these assertions. The small complete moduli and the fixed class use [the same character argument](../g39/marks/Distribution.md#small-complete-moduli-and-the-fixed-class). The reverse factors exceed $x^{.055}$, with the distinguished prime exponent strictly between .0588 and .221 on the retained boxes. Factorial division keeps the residual product coefficient at most one, even with repeated factors. The fixed and twisted character tests use the real endpoints of the chosen short prime interval.
There are at most five labelled marks. The same multiplicity argument bounds the complete modulus weights by $\tau_2(F q_{\rm all} t)^{J+10}$ for main divisor $t$. The global truncation with order 100 in Preparation, $v^{.03}$ distinct primes and $E_{.045}=\exp(v^{.045})$ grouped coefficient bounds applies before any separation. All main products have exponent below .57452 and the joint moving modulus has exponent below .600. Truncations on the original variables need only the global moment and the number of label choices. Neither depends on the smaller .019 auxiliary limit. Perform the dyadic, color and interval separations on the surviving large boxes as in Preparation with the [placement instructions](assign/Packing.md#from-13-to-the-actual-moduli).

See [the four Lean deductions and their remaining hypotheses](Additional.md) for the finite calculations behind the next steps. For Type I the [smooth inequalities](spectral/Costs.md#domain) allow the full auxiliary range. For Type II use [Moving](assign/Moving.md), first retaining only part of the auxiliary modulus in the common indices. Equation (9) holds by Packing. The intersection comparison allows different targets there. The second square gives (10) with the common factors removed from the level. For clarity the argument from that point consists of the following steps.

1. Use the [spacing estimate](assign/Reduced.md#a-spacing-bound-for-divided-determinants) on $h/D_0$. Divisor counting on the output alone would not recover $D_0$.
2. At small common divisor use the positive same-cusp trace calculation in [Transfer](spectral/Transfer.md) with the changes in [Reduced](assign/Reduced.md#column-at-the-second-cusp). Keep both determinants and their auxiliary rotations. The [product count](spectral/Count.md) in its reduced form and the [Fourier annuli](spectral/Costs.md) pay for the extra exceptional weight. At large common divisor the fixed-level option suffices with the actual smaller level and coefficient norm.
3. [The resulting exponents](assign/Reduced.md#prices-at-the-reduced-level) including the zero determinant are all below $-.00008$ before the $10^{-8}$ length allowance. Return through the two squares and the comparisons of Columns. Count the boxes as in marked distribution, with the truncation errors already summed at their original stages. This proves the two error assertions.

## Pair estimate with signs and errors

Fix different labels $i,j$. Write $P_E$ for $P$ with the divisibility indicators on these two labels set to zero. At two primes this equals $P$. For $y=T_j(n)$ use roughness through $X^{4/68}$, and for each full squarefree rough bin profile $\lambda_*$ sum the table coefficients over subsets of prime occurrences to obtain $A(\lambda_*)$. Count the empty subset once. Add the correction $(-A)_+$. At two primes the combined coefficient is 1, and on all squarefree inputs the two terms together are nonnegative. Both are multiplied by $P_E^2\Lambda(T_i)/V$. This is the [G23 pair test](../g23/weighted/count.md) applied at a **single argument**. Divide by

```math
\mathcal M=N_0 M_2/(wV)^2=N_0 I^k (T/k)^2 .
```

* In the direct term extend to subsets of distinct prime divisors on nonsquarefree inputs. Repeated large primes cost at most $20DX^{1-4/68}$ integers since the sum of $p^{-2}$ above the cutoff is at most $2X^{-4/68}$. Use $|A|\le3\cdot2^{17}$, $|P_E|^2\le X^{.025}(1+V)^{4k}$. This fits $X^{.98}$ in total. Removing higher powers at label $i$ from the correction costs below $X^{.9}$. In the correction add repeated factorizations freely by positivity.
* In the direct term keep the sign of every coefficient. Use both upper factors on positive terms. On negative terms use zero below remaining parameter 2, otherwise $U_s L_l-(U_s-L_s)U_l$ with short and long ranges as in [Prices](../g35/Prices.md). These inequalities apply to the no-hit indicator before multiplying by the signed coefficient. For the possible reserved prime use [the two-root square](../g35/Classical.md#a-short-two-root-estimate-at-the-reserved-prime) as in Return. Its ordinary rounding uses the additional root only there. The combined exponent for the two polynomial rows and the square is $.025+.000004<.03$, still allowing all divisor factors under the original .03 rounding bound. The independent-model cost $10^{26}/p_*$ including the extra root remains below $10^{-9}$ even after multiplication by $2\cdot3\cdot2^{17}$, since $p_*>2k>2^{4079}$. The reverse upper sieve can omit the reserve.
* The tested auxiliary moduli from $P_E^2$ have precisely the smoothness needed above. At a particular assignment of roots the coefficient is bounded by $\tau_2(q_{\rm all})^2(1+V)^{2k}$ by Price. A conflict with a prime of the partner sieve contributes zero. For coprime products, the tested local density is $1/\varphi(q_{\rm all}t)$ conditional on the first prime or the switched product. The fixed density of $\Lambda/V$ is $N_0/(wV)$. In the reverse direction use the actual unrestricted count divided by $\varphi(F)$. These are the main terms of the distribution estimates. No independence of prime tests in the sample has been assumed.
* The short overlap uses the conditional blank indicators of [Return](../g39/marks/Return.md#signed-pair-and-actual-location) for $U_s$ and for $U_s-L_s$. The tilt to $1/(p-k+1)$ and the bound $1.1\cdot10^{-6}$ for the normalized difference still apply with parameter $4\cdot10^6$. Thus the per-unit absolute volume allowance .00015 includes the possible negative long lower expectation near parameter 2. Replacing the mark prime measures costs less than $10^{-8}$ as in G23, even with $3,653,461<10^7$ cells and coefficient sizes through 3. The direct rate before these errors is at most 3.273362, with volume below 3.1.
* The [reversed integral](assign/Packing.md#fixed-table-and-checks-of-the-search-output) gives density at most $.035254/V$ on this interval. For the unrestricted count use the prime substitution in Return, charging at most $10^{12}(1+V)^2\exp(-v^{.4}/10)x_+/H$ per prime with remaining product $H$. At most 17 factors, 43,925 negative profiles and coefficients below 4000 give less than $10^{-10}$ in normalized density error, since the other reciprocal masses are at most $2V$ each and $x_+/(x_+-x_-)<5000$. Here $4(.56986)\in(2,3)$, so the reversed price per unit is at most $(2/.56986+.00015)(1+10^{-9})<3.511$.
* For the endpoint errors the explicit [transfer bound](../g23/weighted/count.md#transfer-at-the-fixed-and-variable-moduli) applies with fewer than $10^7$ cells, $5\cdot10^4$ contributing profiles and $2V$ auxiliary dyadic lengths. These errors and the elementary powers above fit $10^{-9}\mathcal M$, by $M_2>1$, the bound on $W$ and the scale inequalities. In particular the factor $(1+V)^{2k}$ from the auxiliary expansion is paid **after** the distribution bounds. All errors outside the two quoted rates fit $.00015(3.1)+10^{-6}<.00050$.

The resulting upper bound per ordered pair in units of $\mathcal M$ is

```math
3.273362+3.511(.035254)+.00050=3.397638794<3.398 .
```

An [independent integration](second/README.md) of the same table and emitted levels gives a slightly smaller upper bound. Use only the displayed coarser inequality. Adding the diagonal from (14) and at most $k^2/11$ ordered off-diagonal pairs gives

```math
[P^2\sum_g C_g^2]\le(1+e_0)T+3.398T^2/11.                 \tag{15}
```

## Location and the actual list

Suppose no argument has two occupied groups at distance 3 through 8. At most three groups are occupied at each argument, since every circular distance in the cycle of eleven groups is then at most two. Hence $C^2\le3\sum_g C_g^2$. Expanding the nonnegative square $[(PC-TP-Q)^2]$ against (14) and (15) contradicts

```math
1-8e_0-\frac{3(3.398)}{11}-\frac{3-.474+6e_0}{T}
  \ \ge\ 1-8e_0-\frac{3(3.398)}{11}-\frac{2.52606}{35}>.001.
```

Choose two hits at such a distance at the same $n$, and put $d=h_j-h_i>0$. Then $2.9999S\le d\le8.0001S$. Dividing the two equations by $d$ gives consecutive integers $z=(c_i/d)T_i(n)$, $z+1=(c_j/d)T_j(n)$ in the claimed range, using $0<u+h_i, u+h_j<.0001SM$.

Each associated prime $p$ exceeds $\sqrt M$ and $m=\lfloor M/p\rfloor<V^{1/8}$, so $m!\,m<p$. If an exact list used a multiple, multiply the sum by $p$ and reduce modulo $p$ on the remaining unit denominators. The selected cofactors would give a nonempty sum of $m!/j$ divisible by $p$, strictly positive and less than $p$. Thus both positions are absent in every exact list through $M$. The whole tail from $z+2$ through $M$ has mass at most $\log(M/(z+1))<1$. An exact list ending at $M$ must straddle the pair, giving the required gap.

Finally $2^{8190}<R<2^{8192}$ by integers. For $r=2^{2^a}$, $2^r<42\cdot30^r<2^{8r}$. This proves the two assignment comparisons without constructing an endpoint. The third natural logarithm at $M_0$ is between 5676.64 and 5676.66. The remaining assignment has third logarithm below 301, and none of the distribution or moment arguments here gives the missing sign there.

See the [reproduction guide](REPRODUCE.md) for all numerical and Lean checks.
