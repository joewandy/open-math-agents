# Distribution problem and reductions

Use the endpoints $x$, scale $v$, class $a_0\bmod F$ and wheel $W'$ from [Setup](Setup.md). The small primes omitted from the moduli include any reserved prime. Write $\tau_2$ for the number of divisors, $\omega$ for the number of distinct prime factors and $e(t)=\exp(2\pi i t)$. A convenient loss notation in the proof is $E_a=\exp(v^a)$. In particular $E_a^{10^{30}}<E_{a+.001}$ here for positive $a$, by the scale estimates in [Characters](Characters.md).

## Target

At prime label $i$, fix a partner label $j\ne i$ and let $A/B'$ be its root $(h_i-h_j)/c_i$ in lowest terms, $B'>0$. Take squarefree $q\sim Q=x^\theta,\ 0\le\theta\le.019,\ q\le X^{.019}$. Each prime of $q$ chooses any root other than the prime label and the partner. Write $b$ for the whole CRT choice. Take $|\gamma(q,b)|\le\tau_2(q)^2$, independent of $t$. The main modulus $t$ is a product of the following two squarefree divisors with coefficient $\lambda_t$ the corresponding product of signed upper Rosser weights.

* At $Z<p<X^{10^{-12}}$ use any real coefficients of absolute value at most 1 on divisors through $X^{.000004}$.
* At $X^{10^{-12}}\le p<X^{1/4}$ use the upper weight at level $X^{b_0}$ for $b_0=.540$ or $.553$. Write this divisor as a list of strictly decreasing primes. Its weight is the sign $(-1)^{\text{length}}$ if each odd position has the product of its predecessors times its cube below the level, and zero otherwise. Allow the empty list.

Always impose $(qt,W'F)=1,\ (q,t)=1$. The assertion to prove in this and the following notes is

```math
\left|\sum_{q,b,t}\gamma(q,b)\lambda_t
 \left(\sum_{\substack{u\le x,\ u\equiv a_0\bmod F\\ u\equiv b\bmod q,\ B'u\equiv A\bmod t}}\Lambda(u)
        -\frac{x}{\varphi(F)\varphi(qt)}\right)\right|
 \le x E_{.01}^{-1/4}.                                             \tag{6}
```

The three sums include restrictions to subintervals of $q$ without changing the argument. This uses the **unnormalized** coefficient. The bound after division by $(100V)^{4\cdot10^{18}}$ in D38 follows immediately if (6) holds. The one-pair proof needs only .540. The labels can vary independently at primes of $q$. There is no estimate assumed on the density of prime pairs.

## Truncate on the original integers

Use dyadic $t\sim x^\xi$, starting intervals at 1. Below $\xi+\theta<.5-.8\tau$, $\tau=5\cdot10^{-11}$, $Fqt\le x^{1/2-\tau/2}$. Each complete modulus has multiplicity including weights at most $\tau_2(Fqt)^{J+4}$ by splitting the primes of $qt$, including the choice of labels. Apply the weighted version of (3). For larger blocks first replace $x/\varphi(F)$ by the sum of $\Lambda(u)$ in the fixed class with $(u,qt)=1$, keeping the divisor $\varphi(qt)$ in the denominator. The cost is at most

```math
(xY^{-1/5}+10v^2)\sum_{l\le x}\tau_2(l)^{J+4}/\varphi(l)<x/E_{.2}.
```

The fixed-class estimate in Characters and the cost of prime powers at factors of $qt$ give the two terms. Use $l/\varphi(l)\le e(1+v)$ and the divisor moment there.

The next reduction concerns **absolute** counts before Fourier expansion, on the original variable $u$. For each possible root write $L_j(u)=B_j u-A_j$, with numerator and denominator at most $F$. No $L_j(u)$ vanishes for a positive integer $u$, since each root has magnitude strictly below 1 and is nonzero. For a fixed $u$ the total absolute weight of actual congruences is at most
$\prod_j\tau_2(|L_j(u)|)^4$.
Indeed the main divisor divides its own factor and each auxiliary prime must divide its own labelled factor. Each label at an auxiliary prime is unique, and $\tau_2(q)^2$ is paid in these powers. The comparison term has a constant bound by the preceding reciprocal divisor sum.

For clarity, even the sum over $u\le2x$ of

```math
(2+v)^{100}\tau_2(u)^{100}\prod_j\tau_2(|L_j(u)|)^{100}
```

is at most $xE_{.002}$. Hölder with at most $k+1$ factors reduces to individual orders $100(k+1)$. Each absolute linear value occurs at most twice and is at most $4Fx$. Enlarge to that whole interval and use $\sum_{n\le y}\tau_2(n)^a\le y(1+\log y)^{2^{\lceil a\rceil}}$ and the scale comparison. This works even though the polynomial has many factors. Drop $qt$ with $\omega(qt)>v^{.03}$. The loss on the actual sum is at most $x E_{.002}/E_{.03}$ using $1_{\omega(l)>v^{.03}}\le\tau_2(l)^2/E_{.03}$. The comparison has the same estimate by reciprocal sums. On the surviving moduli each of the following costs fits $E_{.034}$, also after multiplication of any $10^6$ of the indicated elementary factors.

1. $\tau_2(tq)^{10^{18}}$, $(10k)^{\omega(tq)}$ and the number of splittings of a fixed modulus among at most $10^{13}$ slots.
2. The total number of allowed small-cardinality divisors of a **single** nonzero integer of size at most $x^{10k}$, with at most $v^{.03}$ distinct primes and squarefree. Indeed the integer has at most $20kv$ distinct primes and the number is bounded by $(1+20kv)^{1+v^{.03}}$. This applies to the product of the $L_j$, and later to each rescaled $mn-A$.

These bounds replace a progression-moment input for the products of linear factors in the first square. They are used only against larger savings. In particular the $E_{.034}$ loss is **not** charged against the thin endpoint bands below.

## Prime decomposition and thin boundaries

Restrict both terms to products without prime factors $\le z_0=\exp(v^{1/4})$. Only at most $2v z_0$ small-base prime powers are lost. The preceding global moment and Cauchy suffice. Apply the fourfold Heath–Brown identity to $\Lambda(u)$ through $x$, with the roughness indicator on each factor. For a direct derivation let $U=\mu 1_{[1,x^{1/4}]}$ and use Dirichlet convolution. The fourth convolution power of $\mathbf e-U*1$ vanishes through $x$, since the base vanishes through $x^{1/4}$ and $\mathbf e$ is the convolution unit. Multiply by $\Lambda$ and expand, using $1*\Lambda=\log$. The $j$-th term has $j$ restricted Möbius factors, $j-1$ ordinary factors and one logarithm with coefficient $(-1)^{j-1}\binom4j$. Their combined absolute multiplicity is at most $16(1+v)\tau_2(u)^7$, since the first seven factors in an eight-factor decomposition are divisors of $u$ and determine the last. The exponent seven also covers the shorter terms.

Discard products below $x/E_{.02}$. Partition the remaining individual variables at ratio $1+1/E_{.015}$, clipping the Möbius intervals at the cutoff. Keep boxes wholly between these product endpoints. Partly intersected boxes occupy the two bands of total length at most $40x/E_{.015}$ above and below the endpoints. The **sum** over discarded products costs less than $x E_{.015}^{-1/3}$ by Cauchy and the global squared moment, since every factorization lies in only one box. The number of interior boxes is at most $E_{.015}^{10}$.

Divide logs of lower endpoints by the log of their product. If there is a factor of exponent $m\ge.465$ it is smooth (coefficient 1 or log before the roughness test), since the Möbius cutoff has exponent below .251. Otherwise a subproduct has exponent $\nu\in[.065,1/3]$. Indeed, if this fails, the terms below .065 have sum below .065 by minimal crossing. At most two remaining terms exceed $1/3$, too few to reach 1. A longest factor of the subproduct has exponent at least $.065/8$ and lower endpoint above $x^{1/128}$. Call these cases Type I and Type II. The normalization of any individual or aggregate exponent changes lengths by a factor between $E_{.02}^{-2}$ and $E_{.02}^{2}$. Retain the **actual** endpoints for all smooth functions and for (5).

For either grouping the convolution coefficients in each side satisfy $|\alpha(n)|\le(2+v)^8\tau_2(n)^8$. Truncate a grouped coefficient where its absolute value exceeds $E_{.045}$. If the interval scale is $N$ its removed squared norm is at most $N E_{.045}^{-2}(2+v)^{2^{33}}$ by the fourth moment. In the original bilinear expression the cost is at most $x E_{.045}^{-1/2}$ per box by Cauchy on that side, the ordinary divisor moment on the other and the $E_{.034}$ bound for all compatible divisors. The same applies to comparison terms. In Type I do this only to the nonsmooth side. In Type II the short coefficient will be restored **only for the zero-frequency comparison** by an explicit norm bound.

## Split the main divisor before opening any squares

At a witness in the support use logarithms to base $X$ of the decreasing long primes. Odd positions obey the cubic prefix bound. At every position the preceding sum plus twice the current term is at most $b_0$ by using the preceding odd test if necessary. There are fewer than $10^{13}$ slots. Put the slots into dyadic intervals first, and take any one witness in the whole box meeting the restrictions. A partition chosen on this witness remains a length bound throughout the box after adding .000001 to any bin or union of bins. The total dyadic enlargement is at most $10^{13}\log 2/V$, and moving to base $x\ge X$ can only decrease these exponents.

**Type I.** Use two capacities .185 and .406, reserving .000004 for the short divisor in the second and .000001 each for enlargement. The remaining sum exceeds $b_0$. The two-bin rule works because the remaining total is at least twice the size of each next item. For the actual two lengths $x^r,x^s$, use $r+s\le b_0+.000006$ as well as the separate bounds.

**Type II.** Let $W_0=\nu-\theta-.000002$. Take three capacities $W_0,d_0,f_0-W_0$, with an additional shared bound $b_0-W_0$ on the last two. For .540 use $d_0=.270,\ f_0=.380$. The first two slots are each at most .180. Put one in the middle and one in the larger outside bin. Every further slot is at most $.540/5=.108$, below the excess $d_0+f_0-b_0=.110$. To execute this plan, at each step switch permanently to the two-bin rule on the first and shared capacities if either remaining individual capacity of the last two is at least the remaining shared one. Until then each planned step fits the shared bound. Both individual remainders then exceed the excess, by invariance of their sum minus the shared capacity. Place each tail item in the middle and repeat the switch test.

For .553 take $d_0=4b_0/9,\ f_0=2b_0/3$. Here is the initial plan in units $b_0/9$, with the first six slots $a,b,c,d,e,f$ padded by zeros if needed. The middle has size 4 and the other two sum to 6. The prefix inequalities are $3a,a+b+3c,a+b+c+d+3e\le9$.

* If $a+d+e\le4$ use these in the middle and put $b,c,f$ outside. We have $2b\le6,\ b+2c\le6$ by $2b+3c\le9,\ c\le9/5$, and $3(b+c+2f)/2\le a+b+c+d+3e$.
* If $b+c+e\le4$ put these in the middle and $a,d,f$ outside. Now $2a\le6,\ a+2d\le(9+a)/2\le6$. Either $3d\le a$ and $a+d+2f\le2a$, or $3(a+d+2f)/2\le a+3d+3f\le9$.
* Otherwise $b+c\le4$ since $b\le3$ and $2b+3c\le9$. Put them in the middle. Adding both failed tests gives $e<1$, and subtraction from the fifth bound gives $a+d+2e<5$. Thus $a+d+f+2e<6$, so the two-bin rule works outside in order $a,d,f,e$.

Execute in original order with the same switch test. Subsequent slots are at most 1 by the seventh odd bound, exactly the excess. Put the short divisor in the last bin in either construction. Write $s,d,f$ for the actual three length exponents and $\beta=\nu-\theta+d+f$. Then

```math
s\le\nu-\theta-.000001,\quad d\le d_0+.000001,\quad
 \beta\le b_0+.000007,\quad f+\nu-\theta\le f_0+.000007.             \tag{7}
```

Here the auxiliary length has already been deducted in the first capacity.

## Why the coefficients separate

Make one Fourier expansion per factor box, with all original restrictions retained. For each product cutoff on integers replace the threshold by the half-integer giving exactly the same accepted integers, dealing first with empty or full tests. Code each slot by $\lfloor x^{10}\log p\rfloor$, and do the same for a short divisor or a dyadic interval test. On boxes meeting the support the products in all prefix tests are at most $x^3$, including outside the accepted portion by doubling. Hence the log of the half-integer boundary is separated from each tested log by at least $1/(4x^3)$. The rounding cost below $10^{14}/x^{10}$ is smaller. For strict order of two integers, equality has identical codes and distinct integers have different codes. Thus each test is an interval on a sum of signed integer codes, with integer multiplicities. Take a cyclic group of size $\lceil x^{16}\rceil$, larger than twice the absolute ranges. The sum of absolute Fourier coefficients of any interval is at most $3+2\log\lceil x^{16}\rceil$, by the geometric sum and the harmonic series. Each character is a product of slot factors of modulus one. This includes any test on a product of bins. Dyadically partition the products in each bin as well. There are fewer than $10^{15}$ tests or slots. The product of these Fourier costs and the total number of dyadic boxes fit $(100v)^{10^{17}}<E_{.002}$.

Assign each prime independently and uniformly one of four colors. In Type II the three bins and $q$ each use a different color. Use three of the four colors in Type I. Require each bin product squarefree and in its own color, with multiplier $4^{\omega}$ per bin including $q$. Averaging restores exactly the pairwise disjoint terms. This imposes no independence between labels on the same $q$. First fix the prime counts of each bin and $q$ with total at most $v^{.03}$, at cost at most $(1+v)^4$. Thus the prime count cutoff survives as separate restrictions. In a separated bin the number of preimages of a squarefree product is at most $(10^{13}+1)^{\omega}$ by assigning every prime to its slot. The short divisor has one slot, the long coefficient sign is fixed by the number of its slots. The separated weights, including the sum over auxiliary labels at fixed $q$, cost less than $E_{.034}$. Every separating choice is made outside the estimates on a single box. No multiplier depending on either free variable remains attached to the spectral coefficients without a further separation.

Continue with the [smooth case](Smooth.md) and [two-column case](Columns.md).
