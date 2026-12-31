# Prime hits in different groups on one sample

**Claim.** On the [seven-group sample](Forms.md), some integer has a prime value in each of two different groups. Together with the last section of that construction this proves an adjacent pair of compulsory omissions in $(.16M,M]$ whenever $\log\log\log M\ge300$.

This proof uses the centered divisor sums and local comparisons of [G22](../g22/local/count.md), with new support sizes and a single Selberg square against the tilted distribution. We supply the estimates here. The [prime distribution input (D)](Distribution.md) is at ordinary level below one half. No asymptotic equivalence for a pair of primes is used.

## 1. Weights and target

Retain $k,X,V,W,w,N_0$ from [Forms](Forms.md) and $W'$ from (D). Call a prime usable if it does not divide $W'$. All such primes exceed $Z=k^3$. Set

```math
h=.0005V/k,\quad Y=10^{-5}V,\quad \delta=.048,\quad
 y(m)=\frac{1_{\log m\le Y}}{1+\log(m)/h}.
```

For a tuple $\mathbf m=(m_1,\ldots,m_k)$ of positive squarefree, pairwise coprime integers, all coprime to $W'$, use

```math
b(\mathbf m)=1_{\prod m_i\le X^\delta}\prod_i y(m_i),\qquad
 P(n)=\sum_{\mathbf m} b(\mathbf m)
        \prod_{i=1}^k\prod_{p\mid m_i}\left(\frac1p-1_{p\mid T_i(n)}\right).
```

A prime dividing the product in a tuple belongs to just one label. For a marked set $E$ of $d=0,1,2$ labels let $P_E$ mean that every factor on a marked label has been replaced by $1/p$. On samples where those forms are prime, $P_E=P$ since the forms exceed $e^Y$.

Use all positive integers coprime to $W'$, including nonsquarefree ones, in the comparison sums

```math
I=\sum_m y(m)^2/m,\quad J=\sum_m y(m)/m,\qquad
 B_d=I^{k-d}J^{2d},\quad T=\frac{kJ^2}{w V I}.
```

For a function of the sample write

```math
[f]=\frac1{N_0 B_0}\sum_{\substack{.98X<n\le.99X\\n\equiv n_0\bmod W}} P(n)^2 f(n).
```

Let $C_g$ count the labels in group $g$ taking a prime value, $C=\sum_g C_g$. We prove

```math
\boxed{\ [1]\le1.002,\quad [C]\ge.997T,\quad
          [\sum_g C_g^2]\le1.002T+5.03T^2/7,\quad T\ge3.94.\ }    \tag{1}
```

If no two groups hit together, $C^2=\sum_g C_g^2$ at every sample point. Nonnegative weights and Cauchy–Schwarz give

```math
.997^2\le 1.002(1.002/T+5.03/7).
```

This fails by more than .019 at 3.94 and the right side decreases. The same-sample condition is essential.

## 2. Size, truncation and local expectations

Write $w'=\varphi(W')/W'$, so $w(1-1/Z)\le w'\le w$. Uniformly in $s\ge0$,

```math
\left|\sum_{m\le e^s,\ (m,W')=1}1/m-w's\right|\le V^{.02}.
```

For $W$ use inclusion and exclusion on divisors of $W$, bounding the error in the harmonic series at $e^s/a$ relative to $s$ by $1+\log a$ before division by $a$, even for $a>e^s$. This gives at most $W(1+\log W)$. To exclude $p_*$ subtract $1/p_*$ times the same sum with upper argument $s-\log p_*$, interpreting it as zero for a negative argument. This costs at most the previous error plus $(\log p_*)/p_*$ in addition. Use $W<V^{.001}$.

For either decreasing weight $(1+s/h)^{-a},\ a=1,2$, up to $Y$, summation by parts gives error at most $2V^{.02}$ from using density $w'\,ds$. The two integrals without $w'$ are $h\log(1+Y/h)$ and $h(1-(1+Y/h)^{-1})$. Here $Y/h=.02k$, $89.52<\log(1+.02k)<89.54,\ w\ge V^{-.001}$, so

```math
.999999wh\le I\le1.000001wh,\qquad 89.4wh\le J\le89.6wh .
```

This gives $3.94<T<4.04$. Rational enclosures are in the checker.

For the reference quadratic form, use two copies of the tuple defining $P_E$. At each usable prime allow either two blank or marked assignments, contributing 1 for each blank and $1/p$ per marked assignment, or the same unmarked label on both copies, contributing $1/p$ in total. All other local pairs contribute zero. Include the two coefficients $b$. Let the resulting nonnegative sum be $R_E$. It is at most $B_d$. Indeed dropping restrictions gives one shared coordinate with law $y^2/(m I)$ for each ordinary label and two independent coordinates of law $y/(mJ)$ per marked label, together of total unnormalized mass $B_d$.

In those independent laws the probability of divisibility by $p^j$ is at most $p^{-j}$ by monotonicity. The probability of any repeated prime in the $k+d$ coordinates, including squares, is at most $2(k+4)^2/Z<10^{-25}$. For a shared ordinary coordinate the mean of $\log m$ is at most $hJ/I$ and its second moment at most $h^2(wY+V^{.02})/I$. Therefore the ordinary total has mean below $.04481 V$ and variance at most $5.01\cdot10^{-9}V^2$. The marked terms add at most $2Y$ in either copy. Chebyshev's inequality at $\delta V-2Y$ costs less than .0006 for the common ordinary total. Avoiding the two bad events suffices for a valid reference pair. Thus $R_E\ge.99939 B_d$.

In the actual independent-residue model, for each usable prime up to $e^Y$ take $n$ uniform modulo $p$ excluding the $d$ marked roots, independently **between primes**. Denote expectation by $\mathbb E_E$. At one prime the ordinary hits are mutually exclusive and have probability $1/(p-d)$. A blank has factor 1, a marked assignment has $1/p$. An ordinary factor has mean $1/p-1/(p-d)$. Two ordinary factors on the same label have product mean $1/p^2+(1-2/p)/(p-d)$, on distinct labels $1/p^2-2/(p(p-d))$. Thus every local entry differs from its reference by at most $10/p^2$.

To sum the errors expand each local matrix as reference plus error. At a nonempty set of error primes delete those primes in both tuples. The remaining reference entries are nonnegative, and the coefficients $b$ can only increase under deletion. For fixed remaining tuples there are at most $(k+1)^2$ possible local assignments at each deleted prime. The absolute error is at most

```math
R_E\left\{\prod_{p>Z}(1+10(k+1)^2/p^2)-1\right\}<10^{-20} B_d .
```

This comparison retains both product restrictions. We have proved

```math
.9993 B_d\ \le\ \mathbb E_E P_E^2\ \le\ 1.000001 B_d.        \tag{2}
```

## 3. One marked prime and one upper sieve

For two different labels $i,j$ mark **both** in $P_{\{i,j\}}$. Test primality of $T_i$ directly. To majorize primality of $T_j$ put $R=X^{.2}$. On usable primes $p\le R$ consider the model excluding only the root of $i$, with inclusion probability $g_p=1/(p-1)$ for a hit on $j$. We use a nonnegative square in those hits:

```math
U_j=\left(\sum_{\substack{d\le R,\ d\mid T_j(n)\\(d,W')=1\\d\ {\rm squarefree}}}\lambda_d\right)^2,
 \qquad\lambda_1=1 .
```

At a prime $T_j>R$ this equals 1. Write $\mathbb E_i$ for the one-root model extended through $R$.

Condition on the set of primes hitting $j$. At a nonhit we have the two-root model. At a hit every ordinary indicator at that prime vanishes. Under the two-root model that ordinary outcome has probability $1/t_p$, where $t_p=(p-2)/(p-k)$. The marked factors are already constants, so conditioning the two-root model on this outcome at each hit reproduces the law needed by the polynomial. Including primes above $e^Y$ is harmless. Nonnegativity of $P_{\{i,j\}}^2$ gives

```math
\mathbb E_i[P_{\{i,j\}}^2U_j]\le
 \mathbb E_{\{i,j\}}[P_{\{i,j\}}^2]\,
 \prod_p (1-g_p+g_pt_p)\ \mathbb E_{g'} U_j,\qquad
 g'_p=\frac{g_pt_p}{1-g_p+g_pt_p}=\frac1{p-k+1}.               \tag{3}
```

Here $\mathbb E_{g'}$ concerns independent $j$-hits through $R$ on usable primes at the displayed probabilities. The product over the same primes is at most $\exp(4k/Z)<1.000001$ by summing $g_p(t_p-1)$. The tilt is essential when ordinary and sieve moduli overlap.

On the squarefree support of the sieve write $g'(d)=\prod_{p\mid d}g'_p,\ b_d=\prod_{p\mid d}1/(p-k),\ G=\sum_d b_d$. Then

```math
\mathbb E_{g'} U_j
   =\sum_r\frac1{b_r}\left(\sum_{r\mid d}\lambda_d g'(d)\right)^2 .
```

This follows from the expansion of $1/g'((d_1,d_2))$ as $\sum_{r\mid(d_1,d_2)}1/b_r$. Choose the inner sums to equal $\mu(r)b_r/G$ by Möbius inversion. Thus $\lambda_1=1,\ \mathbb E_{g'} U_j=1/G$, and

```math
|\lambda_d|\le b_d/g'(d)=\prod_{p\mid d}(1-g'_p)^{-1}\le 2^{\omega(d)}.
```

In fact the remaining sum over multiples after taking out $b_d$ is bounded by $G$. To lower-bound $G$, use $b_d\ge1/d$. The sum over all integers through $R$ prime to $W'$ is at least $.2w' V-V^{.02}$. The fraction lost to nonsquarefree terms is at most $\sum_{p>Z}p^{-2}\le1/Z$, by dividing those terms by $p^2$. Hence

```math
G\ge.199999wV,\qquad
 \mathbb E_i[P_{\{i,j\}}^2U_j]\le\frac{5.01 B_2}{wV}             \tag{4}
```

by (2) and (3). This is the price for a pair in the same group, before transferring from ideal residues to integers.

## 4. Transferring the moments

We record the coefficient bound for all three expansions. Expand the two copies of $P_E$ in ordinary hit indicators. Products of different hits at one prime vanish. Equal hits reduce to one. In the two-label case also expand $U_j$. A prime in the sieve hitting $j$ cannot simultaneously hit an ordinary label. The result is a linear combination of congruence tests, each specifying one root at every prime of a squarefree $q$ coprime to $W'$. The total absolute coefficient at each $q$ is at most

```math
(1+V)^{2k}(4k)^{\omega(q)}.                    \tag{5}
```

Indeed a root hit can come from either row or both on one of at most $k$ labels. A sieve hit can come from the first, second or both sieve divisors at cost at most $2+2+4=8$ by the bound on $\lambda_d$. All tuple assignments using the constant part, including any such assignments at primes dividing $q$, contribute reciprocal products. Once hit assignments are fixed, sum the remaining reciprocal products independently in each of the $2k$ coordinates up to $X^\delta$, dropping all restrictions except the individual bounds. This gives $(1+V)^{2k}$ and overcounts harmlessly. Finally $3k+8\le4k$. In the absence of $U_j$ the modulus is $\le X^{.096}$, and even with it the modulus is $\le X^{.096}R^2=X^{.496}$.

For the unmarked mass, count the congruences together with $n_0\bmod W$. Each count differs from $N_0/q$ by at most one. The total error is at most

```math
X^{.096}(1+V)^{2k}\prod_{p\le X}(1+4k/p)<X^{.1}
```

by the prime reciprocal bound used in (D). Thus $\sum_n P^2$ differs from $N_0\mathbb E_\varnothing P^2$ by less than $10^{-6}N_0 B_0$.

For a prime test at $i$, use either $B(n)=P_{\{i\}}^2$ or $B(n)=P_{\{i,j\}}^2 U_j$. Each root tested at $p\mid q$ gives one nonzero class for $T_i\bmod p$ by the determinant property. Together with the fixed reduced class at $F_i$ this gives one reduced class modulo $F_i q$. The endpoint difference is $.01 A_i X$, so the main term of the prime logarithm sum for this test is

```math
\frac{.01 A_i X}{\varphi(F_i q)}=\frac{N_0}{w\,\varphi(q)}.
```

The factor $1/\varphi(q)$ is exactly the probability of this test in the model avoiding root $i$. Apply [estimate (D)](Distribution.md) to (5) at both endpoints. This gives

```math
\left|\sum_{n:\ T_i(n)\ {\rm prime}}\log(T_i(n)) B(n)
              -\frac{N_0}w\mathbb E_i B\right|
 \le4DX\exp(-.2 V^{.1})<10^{-6}N_0 .                            \tag{6}
```

The latter inequality uses $DW<V^{.001}$. All weights in each original $B$ are nonnegative after the squares are formed. Also $V<\log T_i(n)\le V+\log(2D)<1.000001V$.

For the first choice in (6), we have $P=P_{\{i\}}$ at a prime hit. Using (2) gives

```math
.997\,T/k\le[1_{T_i\ {\rm prime}}]\le1.002\,T/k.
```

For a simultaneous hit use $P=P_{\{i,j\}},\ U_j=1$. All other contributions with $T_i$ prime and $T_j$ composite in (6) are nonnegative. Using (4) gives

```math
[1_{T_i,T_j\ {\rm prime}}]\le 5.03\,B_2/(w^2 V^2 B_0)
                              = 5.03(T/k)^2 .
```

The additive error is covered here since $I,J>V^{.9}$ and $B_2>wV$. Summing the diagonal once and at most $k^2/7$ ordered off-diagonal pairs within groups proves (1). It follows that a crossing occurs. This returns to the [pair at the same maximum](Forms.md#a-crossing-gives-a-pair-forbidden-for-every-list).
