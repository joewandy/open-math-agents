# First test of the weights

The question fixes the maximum before any hits. The exponents $2^{2^{8200}},2^{2^{434}}$ put the two maxima at third natural logarithms 5683.44 and 300.46 respectively, rounded to two places. The exact comparisons use $2^j\log2<\log\log M<2^j\log2+3$. In the old scale formula the size $k=11\cdot 2^{4050}$ fits the first maximum. This is a trial size. We have no transfer theorem for arbitrary weights there.

For the [G35](../g35/Theorem.md) price 3.4141, grant even the mixed projection replacing 3 by 2.52 without requiring its construction. The eleven-group test would need a total single-hit rate

```math
T>2.52/(1-3\cdot3.4141/11)=277200/7577>36.5.
```

The existing half-length comparison at the trial size is below 27. A relative gain above 35 percent would be required at that reference price. For other weights the joint rate must be checked as well.

## Full products on a small set of primes

In the first program, each prime $p$ has outcome 0 with probability $1-k/p$, and each of $k$ labels with probability $1/p$. Different primes have independent outcomes. A label is available if no prime chose it. Let $C$ count available labels. For support $D$ use the indicator functions of all prescribed nonzero outcomes at subsets of primes of product at most $D$. Take every linear combination $W$ nonnegative on the complete table, with $\mathbb E W=1$. Maximizing $\mathbb E WC$ permits averaging over permutations of labels. The program retains all resulting orbits, including outcomes at which different primes take the same label. It reports $\mathbb E WC(C-1)$ under that very weight. The ratio in the last column divides the relative increase of this factorial moment by the square of the relative increase of the mean. The control square uses all unsymmetrized roots of length through $\sqrt D$. For their products incompatible labels at the same prime give zero. Compatible choices use the probability for the union. The best ratio among these squares is the largest generalized eigenvalue against their mass matrix.

Among the 20 screens the largest relative increase in the mean was about 30.68 percent, at two labels, primes 3 through 13 and $D=105$. Excluding every root at 3, 5 and 7 already gives mean $2(10/11)(12/13)$ there. The joint ratio at the optimum returned was about 1.463. Gains on these primes do not demonstrate a benefit with the many very large primes used by the arithmetic argument.

## Rare individual factors

The second screen tests independent Poisson counts of small factors in one length band, one count per label with common mean $\lambda$. This models many individually rare primes. It is an ideal test. A full weight is a symmetric polynomial of total degree at most $d$, nonnegative on the integer orthant. The rate is the expectation after setting one count to zero, divided by the ordinary expectation. The joint ratio uses two zero counts and divides the resulting rate by the square of the first rate. Products of falling factorials divided by the corresponding powers of $\lambda$ have expectation 1. Symmetrize each such product. A monomial using $l$ distinct labels gives one- and two-label evaluations $(k-l)/k$ and $(k-l)(k-l-1)/(k(k-1))$.

One linear program requires only nonnegativity through a finite grid. A second uses sufficient tail conditions. At each subset of coordinates beyond the grid, expand around its top endpoints by forward differences. Require the mixed differences nonnegative for every choice of the other grid coordinates. The binomial expansion then gives nonnegativity on the whole orthant. The shorter-square control uses the orthonormal Poisson polynomials through degree $d/2$. Their evaluations at zero have magnitude $\sqrt{\lambda^a/a!}$ in degree $a$, found by comparing coefficients in $e^{-\lambda t}(1+t)^X$ and the expectation of the product of two such series, $e^{\lambda st}$. We can choose all the signs positive at zero.

Of the 64 settings, two finite-grid relaxations at $k=5,\lambda=4$ were unbounded with cutoff 9. They were rerun with cutoff 14, giving finite values. The largest reported ratio to the square in the relaxed maximizations was about 1.0533. These are floating point diagnostics. A change in the optimal first rate need not improve the comparison of joint rates.

A genuine small advantage is easy to verify. With two counts $X,Y$ of mean 1, the degree-two weight

```math
W=(X+Y-3)(X+Y-4)/4
```

is nonnegative on integers. Its expectation is 1, after one count is set to zero it is $7/4$, and at two zero counts it is 3. Its pair ratio is $48/49$. For every symmetric quadratic $F$ the identity

```math
(7/4)\mathbb EF-\mathbb E F(0,Y)=F(1,2)/2+F(1,3)/4
```

proves optimality. This can be checked on the four basis terms in the rational check. For an affine square use $1,(2-X-Y)/\sqrt2,(X-Y)/\sqrt2$ as orthonormal basis. The symmetric block of the evaluation average has diagonal 1 and off-diagonal $1/\sqrt2$, with the remaining diagonal 1. Thus the best square gives $1+1/\sqrt2<7/4$.

## Can these blocks be repeated?

For the proposed replication take independent label blocks in the ideal product model and multiply their weights. Use at most seven labels per block as in the screens. Charge the sum of block lengths $v$ against .019. Even granting exact transfer and arbitrary nonnegative weights of that support in a block, this falls far short.

Indeed, take independent uniform residues at each prime above the wheel for the block, with distinct roots at a prime. For one label simulate its root events by divisibility of an integer $n$. Independently at each prime without such divisibility sample the other outcomes conditional on this root being absent. The average weight given $n$ is a nonnegative divisor sum supported through $X^v$, by expanding the tests. On primes $n>X^v$ it equals the block's mean with that label evaluated at a prime. For the asymptotic test fix the wheel and block, let $V=\log X,\ w=\varphi(W_{\rm wheel})/W_{\rm wheel}$, and assume subpower coefficients relative to the normalized block mass. Averaging over $n$ coprime to the wheel through $X^{v+\epsilon}$ gives the reference mean up to $o(1)$, by rounding each divisor sum at most a wheel-dependent constant. By the prime number theorem the proportion of those inputs that are primes above $X^v$ is asymptotic to $1/(w(v+\epsilon)V)$. Positivity bounds the single rate, normalized by $wV$, by $v+\epsilon+o(1)$. Let $\epsilon$ tend to zero after the limit. Thus even the sum of the limiting block rates is at most $7(.019)=.133$. This asymptotic control concerns the independent replication and the regular coefficient normalization stated here. It is not a uniform bound on arbitrary coupled weights at a finite maximum.

A second independent issue affects the joint comparison. In a symmetric trial with $C$ available labels, $\mathbb E WC(C-1)\ge(\mathbb E WC)^2-\mathbb E WC$. Relative to independent availability the pair ratio is therefore at least $(1-1/\mathbb E WC)k/(k-1)$. The negative correlation in the two-label example cannot simply be kept as a fixed discount at very large mean availability.

Stop replication. Test [one coupled alternative](Shared.md) which allows the whole collection of labels to share prime factors and spends only their actual union.
