# From the prime estimate to distinct sites at the same cap

Use the parameters of [Analysis](Analysis.md), including the chosen character convention. All steps involving primes take its specified estimates as inputs. The rational checks use an outward remainder for the logarithm series.

## 1. One class and its reference measure

Use the short centered polynomial of [G22](../g22/local/count.md#a-finite-polynomial). For a label $i$ let $P_i(n)$ be the prime indicator of $T_i(n)$. A row consists of $k$ positive integers $m_i$ whose product is squarefree, coprime to $W'$ and at most $X^\delta$, with

```math
\delta=.0095,\qquad h=\frac{.00943V}{k\log k},\qquad
 Y=10^{-13}V,\qquad y(m)=\frac{1_{\log m\le Y}}{1+\log(m)/h}.
```

At each $n$ put

```math
P(n)=\sum_{\rm rows}\prod_i\left(y(m_i)\prod_{p\mid m_i}
        (1/p-1_{p\mid T_i(n)})\right).
```

In the reference harmonic sums $I=\sum y(m)^2/m,\ J_1=\sum y(m)/m$ allow **all** integers coprime to $W'$. Set

```math
M_d=I^{k-d}J_1^{2d},\qquad T=\frac{kJ_1^2}{wVI},\qquad
  [H]=\frac{\sum_n H(n)}{N I^k},\qquad N=\frac{X}{RW}.
```

For now sum in one class $n_0$. $M_d$ here denotes a reference mass, distinct from the size threshold $M_0(j)$. The mean number of hits is compared with $T$, using $w$ for the actual reduced progression density. No approximation to $w'/w$ is raised to the power $k$.

**Reference pairing.** In $P_E$ set hit indicators at a set $E$ of $d\le2$ marked labels to zero. Under the independent residue model with these roots avoided, each ordinary root has probability $1/(p-d)$ at prime $p$, and ordinary roots at that prime are mutually exclusive. In the reference square pair ordinary labels identically with local weight $1/p$, giving an unmatched ordinary label zero weight. A marked occurrence always gets $1/p$ per occurrence. Dropping the row restrictions gives $M_d$. The lower comparison uses $k-d$ independent integers of law $y^2/(mI)$ and $2d$ of law $y/(mJ_1)$. A squarefree total product below the cutoff gives a permitted pairing.

Write $l=\log k$. The [elementary harmonic estimate](../g22/local/count.md#size-and-concentration) gives

```math
|I-w'hY/(Y+h)|\le k^4,\quad |J_1-w'h\log(1+Y/h)|\le k^4 .
```

Indeed $1/w'\le5\log Z$, $\sum_{p\mid W'}\log(p)/p\le2\log Z+1$ even with the extra prime. Also $k^4/(w'h),h/Y<10^{-20}$. We have

```math
l-19<\log(1+Y/h)<l+\log l\le1.005l .
```

The two outside comparisons hold at $l=1664$ and persist since $Y/h=10^{-13}kl/.00943$ and $(\log l)/l$ decreases. Thus $I>1,\ |I/(w'h)-1|<10^{-10}$ and

```math
T\ge \frac{.00943(1-10^{-10})(l-19.001)^2}{(1+10^{-10})l}>15 .
```

The right side increases with $l$ in this range. An ordinary logarithm has mean at most $hJ_1/I$ and second moment at most $h^2(w'Y+k^4)/I$. Their sum has mean at most $.00948V$ and variance at most $1.01khY$. Keeping the sharper mean $.00943(1.005+.001/l)V/(1-10^{-10})$, the Chebyshev error after allowing $4Y$ is below $1.5\cdot10^{-9}$. A prime repetition has probability at most $(k+3)^2\sum_{m>Z}m^{-2}<10^{-12}$, by monotonicity of $y$. This includes repetition within a coordinate.

The comparison with the actual model costs less than $10^{-9}M_d$ by [the G22 matrix argument](../g22/local/count.md#the-independent-residue-model). Locally, entries differ by at most $10/p^2$. Expand by the set of error primes, delete their assignments using monotonicity, and enlarge the remaining reference sum to $M_d$. The relative error is bounded by $\prod_{p>Z}(1+10(k+1)^2/p^2)-1$. Thus the expectation of $P_E^2$ in the model is within $10^{-8}M_d$ of $M_d$.

## 2. Transfer and price of two labels

An actual joint test on the unmarked labels uses a squarefree product $q\le X^{.019}$. In an expansion of $P_E^2$ a specified choice of ordinary roots at $q$ has absolute coefficient at most $\tau(q)^2(1+V)^{2k}$. Indeed each tested prime is assigned to a nonempty subset of the two rows with the stated label. Remaining factors get reciprocal weights and their sums can be enlarged to unconstrained harmonic sums. Distinct tested roots at the same prime are incompatible. Total absolute term count with multiplicity for the crude rounding estimate is bounded by $X^{.019}(1+V)^{4k}$ from the ordered factorizations of each row and the two choices of indicator or constant per prime. See [G22](../g22/local/count.md#counting-the-mass-and-single-primes).

For mass, actual progression rounding therefore costs less than $X^{.99}$. For a prime at $i$ evaluate the tested label exactly at a prime, so $P=P_{\{i\}}$, and transfer $\Lambda(T_i)/V$ first. The main density is

```math
(x_+-x_-)/(V\varphi(F_i))=N/(wV).
```

The single-prime error on the first route is below $X^{.99}$ since $31/32+.019=.98775$ and (D1) absorbs the other factors. On the second route use the mean from Analysis with complete modulus $F_i q$ and the stated divisor powers, absorbing coefficients of size $(1+V)^{2k}$. Higher powers cost at most $100\sqrt{2DX}(1+V)^2 X^{.019}(1+V)^{4k}$. For primes $1\le\log T_i/V\le1+10^{-9}$. Thus

```math
[P^2]\le1.001,\qquad .999 T/k\le [P^2P_i]\le1.001T/k .
```

For distinct labels $i,j'$, use pointwise

```math
P^2P_iP_{j'}\le P_{\{i,j'\}}^2\frac{\Lambda(T_i)}V
           U_s(T_{j'})U_l(T_{j'}),
```

where the two nonnegative upper weights have exactly the supports of (D38), **without** its normalizing divisor. At two primes they each equal one. No subtraction and no switched product are needed. A prime of $q$ cannot divide a simultaneous main test $t$ since their required roots are distinct. Apply (D38) at both endpoints to each dyadic block. For each compatible assignment the likelihood in the main term is $1/\varphi(qt)$ after fixing the reduced class. Thus under the prime test at $i$ the local probability at $j'$ is $g_p=1/(p-1)$. The errors divided by $N M_2/(wV)^2$ are below $10^{-9}$. Indeed the absolute total is at most

```math
10^{30}VD X (100V)^{4\cdot10^{18}}(1+V)^{2k}
                  e^{-V^{1/100}/4}.
```

Use (D1), $M_2>1$, $R<V$, $\log W\le Z\log Z$ and $N=X/(RW)$. This also dominates all effects of the decreased sample length in the preceding single-prime comparison. These bounds are uniform in the chosen reduced class.

For completeness, the short upper test shares primes with $P_E$. Let $\mathcal E$ be the expectation of $P_E^2$ under avoidance of both roots. Conditional on the set $H$ of partner hits in the short range, the ordinary roots at those primes must be blank. The nonnegative conditional expectation is bounded by

```math
\mathcal E\prod_{p\in H}\left(1-\frac{k-2}{p-2}\right)^{-1}.
```

On the empty hit set the expectation is exactly $\mathcal E$. Applying the bound to $U_s-1_{H=\varnothing}\ge0$ changes the local probability to $g'_p=1/(p-k+1)$. The normalization factor cancels against the ratio of no-hit products. Thus the short upper expectation including $P_E^2$ is at most
$(1+1.1\cdot10^{-6})\mathcal E\prod_{\rm short}(1-g_p)$.
This is the [G22 probability change](../g22/local/count.md#short-range) with the [explicit sieve constants](../g22/adversarial/switch.md#estimating-the-expectations). The long range is independent of the ordinary variables.

Specifically use [Bordignon, Johnston and Starichkova, Proposition 13 and Table 1](https://arxiv.org/pdf/2207.09452v6#page=14) for the prefix upper sieve. The dimension excess at $u\ge Z$ is bounded by $10/\log^2 u+20k/u<10^{-10}$ for either probability, by [Rosser–Schoenfeld Theorem 7](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7). An omitted prime decreases this reciprocal product. The excess over $F(s)$ is below $1.1\cdot10^{-8}$, and the short parameter is $4\cdot10^6$. On both ranges together the no-hit product equals $4e^{-\gamma}/(wV)$ to relative error $10^{-9}$, including the possible $4/p_*$ allowance. The long parameter $4b$ is strictly between 2 and 3, so $4 e^{-\gamma}F(4b)=2/b$. The resulting bound with all errors is

```math
[P^2P_iP_{j'}]\le (2/.553+.0002)(T/k)^2<3.62(T/k)^2 .
```

The order of normalization matters here. The independent estimate uses $\mathcal E\le(1+10^{-8})M_2$ and $M_2/((wV)^2 I^k)=(T/k)^2$.
## 3. Use all admissible classes before choosing labels

Let $A_0$ be the number of residues modulo $W$ avoiding the roots. **Fix the shifts and the forms just once.** At primes of $D$ no residue is forbidden. Every other prime in $W$ exceeds $2k$, with at most $k$ forbidden residues. Hence

```math
\frac{A_0}{W}\ge\exp\left(-2k\sum_{p\le Z}\frac1p\right)
       \ge(1+\log Z)^{-6k}\ge k^{-12k}.
```

For the middle bound use $s=1+1/\log Z,\ 1/p\le e/p^s$, the Euler product and $\zeta(s)\le1+\log Z$. Write

```math
N_*=\frac{A_0 X}{R W}>\frac{M}{L^k}.
```

Indeed $\log D+\log R+12k\log k<(1000 k^3+13k)\log k< k\log L$. Use the **same** $P$ on the disjoint union of all classes. Every estimate in §2 uses the same normalization per class. Thus it holds with the sum taken over the union and $N_*$ replacing $N$. No distribution between the reduced classes is assumed.

This sum matters even for the assigned maximum. At $j=2402$ the single class has at most $1+M/W$ arguments. By Rosser–Schoenfeld Theorem 4,
$\log W\ge\vartheta(Z)-\log Z>Z/2$, whereas
$\log(1000 k\log L)<\log(1000 k)+5684<\log(Z/2)$.
Thus that one class cannot supply $M/L^{250k}$ distinct arguments, even counting every argument. This does not by itself disqualify the weaker power bound in one class.

Let
$w_n=P(n)^2/(N_* I^k)$,
$C_g(n)=\sum_{g_i=g}P_i(n)$ and $C=\sum_g C_g$.
The mass and single-prime bounds give $\sum w_n\le1.001$ and $\sum w_n C\ge.999T$. There are fewer than $k^2/4$ ordered pairs of distinct labels in a common group. Including the single-prime diagonal,

```math
\sum w_n\sum_g C_g^2\le1.001T+.905T^2 .
```

With $C^2\ge2TC-T^2$, the total weighted number of ordered cross-group hits is at least

```math
\sum w_n(C^2-\textstyle\sum_g C_g^2)
  \ \ge\ (1.998-1.001-.905)T^2-1.001T
  \ \ge\ (379/15000)T^2>1 .
```

A same-group price of four would fail this comparison. No independence between different forms at a given argument is used.

## 4. Control concentration and remove coincidences

Use the [G23 fourth moment argument](../g23/propagate/README.md#4-many-disjoint-pairs) on each residue. Expanding $P^4$ and taking absolute values termwise first, each four-row selection has underlying squarefree modulus $q\le X^{.038}<N$, prime to $W$. Each nonnegative term therefore sums to at most $2N$ times its independent uniform average by counting complete and partial periods. **Only now** drop the coefficient and size restrictions. A prime $p>Z$ can occur on each row at most once. If $Y_p=\sum_i|1/p-1_{p\mid T_i}|$, then $Y_p<2$ and its uniform mean is at most $2k/p$ since roots are distinct. The local bound is the mean of $(1+Y_p)^4$, at most $1+80k/p$ by the chord between 0 and 2. Multiplying and using the same zeta comparison through $X$, then adding the classes, gives

```math
\sum P(n)^4\le 2N_*(1+V)^{240k},\qquad
 \sum w_n^2\le\frac{2(1+V)^{240k}}{N_*}\le\frac{L^{243k}}M.
```

Here $I>1$, $1+V\le2L$ and $2^{240k+1}\le L^{2k}$.

Put $B=\lfloor4M/L^{250k}\rfloor$. If every ordered pair of labels in different groups succeeded at most $B$ times, Cauchy on each pair's common arguments would bound the total cross count by
$k^2\sqrt{B\sum w_n^2}\le1$, since $4k^4\le L^{7k}$.
This contradicts §3. The [formal sum and selection](lean/G38Score.lean) implement precisely this step. In particular we select a single pair of labels **after** summation, rather than allowing separate labels in each residue and assuming they match.

Order those labels $i,j'$ by increasing group. For every successful argument

```math
\Delta=h_{j'}-h_i,\quad
 z=\frac{Dn+u+h_i}{\Delta}=\frac{c_i}{\Delta}T_i(n),\qquad
 z+1=\frac{Dn+u+h_{j'}}{\Delta}=\frac{c_{j'}}{\Delta}T_{j'}(n).
```

The multipliers are positive integers and are coprime because they divide consecutive integers. The bounds $(1-\eta)S\le\Delta\le(3+\eta)S,\ u+h_{j'}<\eta SM$ give $z+1\le M$ and
$z>(1-4\eta)M/(3+\eta)>(1-5\eta)M/3$.
Since $D>8S>2\Delta$, distinct arguments give disjoint pairs. Each prime value exceeds $M/c_i$ or $M/c_{j'}$, respectively, since $(1-4\eta)S>1$. It is therefore above $M^{.99}$, and for $m=\lfloor M/p\rfloor< L^{1/8}$ we have $m!\,m<p$ by $m!\le m^m$.

Within either label the prime function is strictly increasing. Removing an argument and any others sharing either of its primes costs at most three arguments. The two primes at the same argument are distinct by adjacency. Retain greedily until no arguments remain. The [formal selection](lean/G38Primes.lean) gives a set of cardinality greater than $B/3$, hence greater than $M/L^{250k}$. Finally $250 k\log L<.001L$, by $\log L<\sqrt L$ and $\sqrt L>250000 k$. This proves the power comparison.

For any selected multiple of one of these primes, if the reciprocal sum had denominator prime to $p$, multiplication by $p$ and then $m!$ would force the selected cofactor numerator to vanish modulo $p$. It is positive and at most $m!\,m<p$. The prime must therefore divide the denominator. All the primes retained above are distinct. This proves the claimed charge per site, including both sites of one pair. For an exact list no charge is possible.
