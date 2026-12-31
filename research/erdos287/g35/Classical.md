# A second way to handle the possible exceptional character

This is an additional written argument. The first route in [Theorem](Theorem.md) retains the strong half-plane input used in [Peng (6)](https://hexagonmath.org/pdf/2612.00039v1#page=9). Here we replace that part, including its use for the Möbius sums in (15). Both routes require the remaining dispersion argument and the spectral inequalities in (22). We use the explicit character results in [G32 Inputs](../g32/Inputs.md), with the precise versions there. The kernel does not check these estimates.

## Reserve a prime before choosing the sample

Write $B=\log M,\ Y_0=\exp(B^{.4})$. For conductors and absolute heights through $Y_0$, the strip $\Re s\ge1-1/(20\log Y_0)$ has at most the real exceptional zero for a single primitive quadratic character, as in [G34 §1](../g34/Sample.md#1-reserve-one-prime-before-constructing-the-forms). In this statement the pole of the principal function is understood. Its exceptional conductor $r$, if present, exceeds $B^{.7}$ by the same explicit separation. Since $\log 8+2k\log(2k)<.7\log B$ and the odd part is squarefree, choose a prime divisor $p_*>2k$. In the absence of an exception ignore every restriction on this prime.

Require distinct positions modulo $p_*$ in the construction. It is already a medium prime if $p_*\le k^5$, and otherwise the one extra forbidden set in [G34 §2](../g34/Sample.md#2-a-common-progression) costs at most $k/p_*<k^{-4}$ in the reciprocal sum. With $S_0=k^{900k}$ the truncations through $60k$, bound $k^{420k}$ on rounded progressions and probability bound for the remaining large primes are unchanged. A single prime larger than the entire interval can simply be omitted from this restriction when the positions are distinct. Thus $p_*\nmid D$.

Keep $Z=2^{k^{3/2}}$. Use $W=\prod_{p\le Z,\ p\ne p_*}p$ in the fixed sample class, and forbid $W'=Wp_*$ in all moving divisors and polynomial coordinates. Here $W'=W$ if there is no exception. In particular every prime through $Z$ is forbidden in the polynomials and $F=A_iW$ is prime to the reserved prime. Put $w=\varphi(W)/W,\ w'=\varphi(W')/W'$. Then $1-1/(2k)<w'/w\le1$. The possible extra prime is below $X^{10^{-12}}$.

In $I,J_1$ and the long-coordinate harmonic mass use the **actual** restriction by $W'$. The [elementary harmonic estimate](../g22/local/count.md#size-and-concentration) with error $k^4$ holds for $w'$, since $1/w'\le5\log Z$, $\sum_{p\mid W'}(\log p)/p\le 2\log Z+1$. Retain $w$ in $N/(wV)$, $T$ and the multiplier of $Q$, since prime progression densities involve the sample class. Thus $M_d$ uses $I^{k-d}$ exactly, without raising an approximate ratio to the $k$-th power. Only the at most two marked coordinates and the single-long-coordinate rate $L/(wV)$ involve uncancelled local factors. In particular the bounds on $T$ allow a relative loss $1/(2k)$, much smaller than the .001 slack in each logarithmic endpoint. In the six moments the changes in the long reference estimates are below $10^{-10}$ in their coefficients. The matrix comparison, collisions and ordinary rounding are unchanged, as the excluded coordinate occurs in no polynomial. The short no-hit product divided by $w$'s reference value is changed by a factor $1+O(1/p_*)$ of absolute difference at most $4/p_*$. In the direct and switched estimates this is below $10^{-10}$, inside the .00015 allowance. At the two marked labels a further argument is required because the direct sieve is signed.

## A short two-root estimate at the reserved prime

In the direct term impose roughness with the possible exception of $p_*$. Call it $R'$. The comparison on the old rough inputs stays valid. On extra inputs with $p_*\mid T_j$, all the other prime divisors are at least $X^{4/68}$, so $|A|\le 2^{17}$ regardless of the valuation at $p_*$. We bound their cost in absolute value. As before remove higher powers at $T_i$ with negligible cost, using $|P_E|^2\le X^{.019}(1+V)^{4k}$. For $T_i$ prime and $R'=1$, neither labelled root occurs at primes

```math
Z<p<y_0=X^{10^{-12}},\quad p\ne p_* .
```

In the integer mass calculation majorize this by a single Selberg square for the **union** of the two roots, of level $X^{.000004}$.

Here is the normalization. Choose ordinary residues uniformly in the model. At a prime in this range let a hit mean either of the two roots. A hit has probability $g_p=2/p$. On a non-hit the other $k-2$ roots each have probability $1/(p-2)$. On a hit none of them occurs. Thus conditional on an exact hit set $H$, the nonnegative expectation of $P_E^2$ is at most

```math
{\mathbb E}_E P_E^2 \prod_{p\in H}(1-(k-2)/(p-2))^{-1}.
```

This is conditioning the avoided-root model on blank ordinary indicators at $H$. By the same change of variables as [G22, (4)–(5)](../g22/local/count.md#short-range), the tilted hit probability is $g'_p=2/(p-k+2)$. For clarity take the Selberg coefficients there with $l(p)=g'_p/(1-g'_p)$ and $\sqrt{D_s}=X^{.000002}$. Their model square has expectation $1/\sum_{r\le\sqrt{D_s}}l(r)$ over squarefree products from this range. Multiplying the denominator by $\prod_p(1-g'_p)$ gives the probability of a product at most $\sqrt{D_s}$. The expected log of that product before truncation is at most $6\log y_0$ since $g'_p\le3/p$. By Markov the probability exceeds .99. The normalization of the tilt cancels against the change in this product of local factors. Consequently the model upper bound including the independent root at $p_*$ is

```math
\frac{1.01 M_2}{.99\,p_*}\prod_p(1-2/p)
       \le \frac{10^{26}M_2}{p_* w^2 V^2}.
```

Use $1-2/p\le(1-1/p)^2$ and the same Mertens product with $w'$.

For transfer to the progression the extra congruence at $p_*$ is fixed and prime to all the others. Each expanded divisor of the square has coefficient at most $3^{\omega(t)}$ and at most $2^{\omega(t)}$ assignments of its roots. The two polynomial rows have products at most $X^{.0095}$ each, with at most $(2k)^{\omega(m)}$ terms per product $m$. Every compatible term costs at most one in rounding. Summing these bounds gives less than $X^{.03}$ by (D2) at the present scale. Incompatible terms vanish. Even after the factor $2^{17}$, $\Lambda/V<2$ and the reserved-prime loss, the rate is below $10^{-9}$, since $p_*>2k$, $k>2^{5600}$. The reversed product uses only the original profiles, and its upper sieve may omit $p_*$ freely. This deals with the sign without assuming any prime estimate on a modulus containing $p_*$.

## Primes, products and small complete moduli

Write $v=\log x$, $X\le x\le10DX$, so $V\le v\le1.01V$, $.99B<V<B$, $\log F\le2^{k^{1.6}}<v^{.001}$. The proof in [G34 §4](../g34/Sample.md#4-weighted-progression-estimate) works for every $x^{.001}\le t\le 2x$ and $10^5\le m\le \exp(3v^{.1})$ avoiding $p_*$. Namely the discrepancy for a reduced class, normalized by $\varphi(m)/t$, is at most $Y_0^{-1/5}$. The low-height term is now bounded by
$50Y_0^3\log^2Y_0\exp(-v^{.6}/21000)$,
still below $Y_0^{-1}$. The high zeros cost at most $10^4\log Y_0/Y_0$, smoothing costs $2Y_0^{-1/4}$, and the last explicit term is below $t^{-1/2}$. For primitive characters of conductor at most $R=\exp(v^{.1})$ avoiding $p_*$, sum reduced classes modulo $Wr$ as in [G32, (2)](../g32/Distribution.md), restoring at most $10v^2$ in lost prime powers. The normalized character error is at most $Y_0^{-1/6}$, also for the principal character after subtracting its main term. Partial summation supplies the analogous prime interval estimates. These suffice for the unrestricted prime products of Prices, for the fixed class in the large-modulus comparison and for the short prime in the reversed count. In the unrestricted comparison $e^{-v^{.4}/10}$ can replace $X^{-z/32}$ in the error there. Each nonempty prime interval tested has lower endpoint at least $X^z$.

For complete moduli $m=Fqt$ below $H_1=x^{1/2-\tau_*/2}$, $\tau_*=5\cdot10^{-11}$, take the maximum discrepancy over unit classes and sum over moduli prime to $p_*$. Use the [primitive mean calculation](../g32/Distribution.md#2-all-conductors-together) with this $H_1$. Small conductors cost at most $10v R xY_0^{-1/6}$. On dyadic blocks of larger conductors the four terms after removal of the conductor multiplier, apart from the polynomial $10^6(1+v)^{10}$, are bounded by $x/R,\sqrt{x}H_1,x^{2/3}\sqrt{H_1},x^{5/6}$. This includes the dyadic count and induction errors. Thus the total prime discrepancy is below $x e^{-.8v^{.1}}$. Use this also in the one-prime estimates for both polynomials, including $PQ$ of complete level below $x^{.4991}$.

For the actual labelled product on a retained box use the [product large sieve](../g22/adversarial/switch-distribution.md#small-complete-moduli) with short length $N_1\ge x^{.054}$ and long length $M_1\le x^{.946}$. Below $R$ the character sum on the short prime with extra coprimality is bounded by $N_1 e^{-v^{.4}/10}$, since the extra primes cost at most $2v$. Above $R$ the three corresponding terms from Cauchy and the multiplicative large sieve are bounded by $x/R,\sqrt{x}H_1,x^{.974}$, with factor at most $10^6(2+v)^{25}$. The unrestricted-to-unit comparison costs less than $x^{.95}$ after reciprocal modulus summation by roughness, as in G23. Here one can bound the coefficient per integer by 17 directly using the distinguished prime and unique factorization. The same discrepancy bound follows.

Finally, to restore divisor multiplicities use Cauchy as in [G32 §3](../g32/Distribution.md#3-reinstating-the-expansion-coefficients), with the trivial bounds $100x(1+v)^2/m$ for either discrepancy. For any of the exponents $h_0$ in [G23](../g23/weighted/distribution.md), (D1) bounds $\sum_{m\le x}\tau(m)^{2h_0}/m$ by $\exp(v^{.001})$. Indeed $\tau^{a}\le\tau_{2^a}$ for integer $a\ge1$, with $\tau_j$ counting ordered $j$-factor decompositions, and use the reciprocal harmonic sum to power $2^a$. This gives a bound $xe^{-.3v^{.1}}$ after absorbing the powers of $1+v$. The loss of a power saving in these parts is harmless. The short-ratio term inside the remaining large-modulus estimate needs a separate [argument](Ratios.md).
