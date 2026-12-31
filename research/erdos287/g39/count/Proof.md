# Many pairs with two fixed multipliers

Here is a stronger conclusion using the same samples. The one-pair proofs stand separately. The extra work is to keep the positive **size** of a signed score, use all the allowed residues, then control the concentration of the short square. For eleven groups we need no fourth moment involving the long polynomial.

Use natural logarithms. For any of the following parameters and any **fixed** integer
$M\ge 2^{2^{10000Jk^2}}$, put $L=\log M$ and $R=k^k$.

| Sample | Parameters | Lower fraction $b_0'$ |
|---|---|---|
| Four groups | $k=2^j,\ J=j+1$, any integer $j\ge2402$ | $(1-5/R)/3>.332$ |
| Eleven groups | $k=11\cdot2^{5665},\ J=5669$ | $2.997/8.0001>.37$ |

There exist positive coprime integers $a,b\le L^{1/8}$ and a set of more than

```math
M/L^{250k}>M^{.999}
```

**disjoint** pairs $(z,z+1)$ with $b_0'M<z<z+1\le M$. For all the pairs at this cap,
$z=ap_z,\ z+1=bq_z$, with every one of the primes across **all** sites different and larger than $M^{.99}$. All subsets of $[1,M]$ with reciprocal sum one omit all these sites. More generally, using any $t$ sites forces the reduced denominator of the reciprocal sum to have at least $t$ distinct prime divisors above $M^{.99}$.

At four groups this recovers [the G38 target](../../g38/Theorem.md) on the analytic inputs proved for [the common pair](../Theorem.md). At eleven groups the theorem uses [the marked estimates](../marks/Return.md) and their additional inputs. Each exact list ending at that higher cap misses all these pairs inside its span, **whatever its start**. Many pairs can be skipped in one jump.

## 1. Uniformity and the choice of class

Use the forms, $V=\log X$, $W,W'$ and the one possible exceptional prime of [Setup](../Setup.md), making the indicated substitutions in [Return](../marks/Return.md) for eleven groups. Choose that prime first and the tuple of forms second. There is **one** tuple, one pair of real endpoints per label and one polynomial $P$ for the whole argument. Write $d_0=1/R$ for the length fraction of the four-group sample and $d_0=.002$ for eleven groups.

For clarity the four-group argument remains valid as $j$ increases.

* The position construction and the margins in $\log D,\log c_i,\log W$ use $2^J=2k,\ \log k= j\log 2$ and $\log L\ge10000J k^2\log 2-1$. In particular $\log v>5000J k^2$ at the endpoints, $\log F<2^{k^{1.6}}$ and $c_i<V^{1/8}$. The bounds on the smooth and dispersion terms use those margins and fixed exponents. In [Characters](../Characters.md) both overhead inequalities hold throughout. After taking logs, the terms $100\log k$ and $k^{1.8}\log 2$ divided by $Jk^2$ decrease, and $\log(1+\log v)/\log v$ decreases. Also $2\cdot10^{20}k+1<k^{1.8}$, which covers the divisor powers. The loss to $R$ in dividing by the class length is absorbed as $\log R=k\log k<V^{.001}$.
* In [Price](../Price.md) replace the initial range by $\ell=\log k\ge1664$. For $h=.00943V/(k\ell)$, $Y_0=10^{-13}V$ we still have $\ell-19<\log(1+Y_0/h)<\ell+\log\ell<1.005\ell$, since $10^{-13}e^{19}1664>.00943$ and $\log\ell/\ell$ decreases. The two errors $h/Y_0$ and $k^4/(w'h)$ remain below $10^{-20}$, using $1/w'\le5\log Z$ and $V>2^{9000J k^2}$. The lower bound for $T$ increases with $(\ell-19.001)^2/\ell$. The upper bound for the truncated mean and the variance tail estimate only improve. The local error product decreases since $Z=2^{k^{3/2}}$. The [sieve inequalities](../Sieve.md) have the same $s$ and permissible product error. No upper bound on $T$ is needed for these three sample inequalities.

Changing the admissible class $n_0\bmod W$ changes the fixed reduced residue $a_0=A_i n_0+b_i\bmod F$ at label $i$. It changes neither the partner root nor the other roots, moduli, coefficients, support, endpoints, or main term. The complete-modulus estimates are uniform in reduced classes. In the short convolution the restriction is to an arbitrary unit class, and the smooth and off-diagonal bounds allow any such residue including its phase. The same applies to the fixed class in [the marked distribution argument](../marks/Distribution.md). These are individual bounds at the required fixed modulus, so averaging them costs no factor $W$. No joint distribution of classes is used.

Let $A_0$ be the number of admissible classes. Primes in $D$ exclude none. At the other primes $p\mid W$ we have $p>2k$ and at most $k$ forbidden residues. Thus

```math
\frac{A_0}{W}\ge \exp\Big(-2k\sum_{p\le Z}1/p\Big)
     \ge (1+\log Z)^{-6k}\ge k^{-12k}.
```

Indeed for $y>1$ take $s=1+1/\log y$, then
$\sum_{p\le y}1/p\le e\log\zeta(s)\le e\log(1+\log y)$.
Sum all the moments over the disjoint union of the classes and normalize by

```math
N_* I^k,\qquad N_*=\frac{A_0d_0 X}{W}>\frac M{L^k}.
```

The inequality follows from $X=SM/D,\ d_0\ge 1/R$ and
$\log D+13k\log k<(1000k^3+13k)\log k<k\log L$.
All the per-class inequalities survive since $N_*=A_0N_0$. In particular the normalization uses the actual $I^k$ throughout.

## 2. Count arguments with a positive score

Use $C=\sum C_g,\ H=\sum C_g^2$, where $C_g$ counts hits in the group. Write $[U]=\sum_n U(n)/(N_* I^k)$ over this union. Set

```math
w_n=P(n)^2/(N_* I^k),\quad F_n=C(n)^2-dH(n),
       \qquad d=1\text{ or }3
```

for four or eleven groups respectively. Then

```math
\sum_n w_n F_n\ge 1/20.                 \tag{1}
```

For four, (1) of Setup and the square of $C-T$ give at least
$.067T^2-1.001T\ge.06$ for $T\ge15$. For eleven, use the six moments in Return and the square of $PC-TP-Q$, with $\epsilon=10^{-5}$. Explicitly

```math
[P^2 F]\ \ge\ 2T[P^2 C]+2[PQC]-T^2[P^2]-2T[PQ]-[Q^2]-3[P^2 H]
 \ \ge\ (1-8\epsilon-3\cdot3.4141/11)T^2-(2.52+6\epsilon)T>1/20
```

for $T\ge36.7$. Thus $Q$ is used to prove a lower bound for an expression whose only weight is the **short** square. This point allows the same concentration bound in both samples.

Let $Y$ consist of arguments with $F_n>0$. At each, more than $d$ groups have a hit, by Cauchy applied on the occupied groups. For four choose any two occupied groups. For eleven two have indices at distance 3 through 8. Otherwise for smallest occupied index $u$ and largest occupied index $v\le u+2$, all later occupied indices must be at least $u+9$, hence at least $v+9$. This permits at most $(v-u+1)+\max(0,2-v)\le3$ occupied indices in $[0,10]$.

## 3. Concentration without marked fourth moments

We give the calculation from [G38 §4](../../g38/Count.md#4-control-concentration-and-remove-coincidences) to specify exactly where the polynomial matters. Expand $P^4$ and **first** take absolute values. Four rows have squarefree joint period $q\le X^{.038}<N_0=d_0 X/W$, coprime to $W$, since $\log(RW)<V/2$. Each resulting nonnegative term sums over a single class to at most $2N_0$ times its uniform average over this period. This follows by counting at most $N_0/q+1$ arguments per residue. Now enlarge the sum of averages by removing the size constraints, keeping only primes $p\le X$ outside $W'$ with at most one label per row per prime, and bounding all coordinate weights by one.

By the Chinese remainder theorem the new sum factors. For each such prime set
$Y_p=\sum_i |1/p-1_{p\mid T_i(n)}|$.
Distinct roots give $0\le Y_p<2$ and the uniform mean is at most $2k/p$. The local factor is the mean of $(1+Y_p)^4\le1+40Y_p$. Hence by the same zeta bound

```math
\sum_n P(n)^4 \le 2N_*\prod_{Z<p\le X}(1+80k/p)
                 \le 2N_*(1+V)^{240k},\qquad
 \sum_n w_n^2 \le L^{243k}/M.
```

We used $I>1,\ V\le L,\ 2^{240k+1}\le L^{2k}$. No size constraint on $Q^4$ has been asserted.

Since $F_n\le k^2$, deleting nonpositive scores and applying Cauchy to (1) now gives

```math
1/20\le k^2\sum_{n\in Y}w_n\le k^2\sqrt{|Y|L^{243k}/M}.
```

At each argument in $Y$ choose hit labels in the two required groups, ordered by increasing group. Among at most $k^2$ choices some **one** pair of labels occurs on at least $M/(400 k^6 L^{243k})$ arguments. Selection takes place after pooling all classes.

## 4. Transfer to denominators

For the fixed labels $i,j'$, put

```math
\Delta=h_{j'}-h_i,\quad a=c_i/\Delta,\quad b=c_{j'}/\Delta,\qquad
 z=(Dn+u+h_i)/\Delta=aT_i(n),\quad z+1=bT_{j'}(n).
```

Both multipliers are positive integers and coprime by adjacency. In the four-group case
$(1-1/R)S\le\Delta\le(3+1/R)S$, so $z>(1-4/R)M/(3+1/R)>(1-5/R)M/3$ and $z+1\le M$. For eleven,
$2.9999S\le\Delta\le8.0001S$ and $2.997X<n\le2.999X$, which gives the stated bounds using $u+h_{j'}<.0001 SM$. In either sample $D>2\Delta$, since $\log D>k^2$ and $U<k^{902k}$, giving disjoint pairs. Each prime exceeds $M/c_i$ or $M/c_{j'}$ respectively, hence $M^{.99}$.

The two primes at one argument differ. For each label the prime values increase strictly with the argument. Keeping a pair and discarding all other pairs using either of its primes therefore consumes at most three pairs. Greedily this leaves at least $M/(1200 k^6 L^{243k})> M/L^{250k}$ since $1200 k^6<L^{7k}$. The power comparison follows from $\log L<\sqrt L$ and $\sqrt L>250000 k$.

For every retained prime $p$, $m=\lfloor M/p\rfloor<L^{1/8}$ satisfies $m!\,m<p$ since $(m+1)\log m<.99L$. If a subset uses a multiple of $p$, multiply its reciprocal sum by $p\,m!$ and reduce modulo $p$. The surviving terms are $m!/i$ for its selected multiples $ip$, giving an integer strictly between zero and $p$. Thus the reduced denominator has a factor $p$. Distinctness gives the claimed count even when both sites of one pair are used. This also proves omission for every exact subset.

## 5. Which lists does this settle?

* An exact list with last denominator $M$ and first denominator at most $b_0'M$ has all these pairs in its span. The endpoint itself cannot be omitted. In the eleven-group case a list starting above $b_0'M$ cannot have unit sum, since the sum over all integers from $\lfloor b_0'M\rfloor+1$ through $M$ is at most $\log(M/\lfloor b_0'M\rfloor)<1$ here.
* The [G38 top-row proof](../../g38/Theorem.md#a-maximum-fixed-in-advance) gives attainment and the start bound for $M=10\cdot3181^r$ above the first cutoff at $j=2402$, including the prescribed $r=2^{2^{8200}}$. More generally at this maximum any subset ending there with successive differences at most two has reduced denominator divisible by $3181^r$ or by more than $M^{.999}$ different primes above $M^{.99}$. Indeed unless $3181^r$ divides the denominator, multiplication by $3181^r$ and reduction at 3181 forces an entry through $.3M$, since the whole top row from 4 through 10 contributes just $2761<3181$ after multiplication by 2520. Such a set must touch every pair.
* The [general top-row criterion](../../g38/Theorem.md#consequences-for-the-same-list) likewise follows. For $M=Kp^e,\ e\ge1,\ p>K$ prime, a legal row is a subset of $[1,K]$ containing $K$ whose reciprocal sum vanishes modulo $p$. If absent then the cap is unattainable. If the largest possible minimum of a legal row is $f<K/3$ and $K\le R/10$, then $3f/K\le 1-1/K<1-5/R$. Any exact list ending there has such a row by reducing after multiplying by $p^e$, hence starts below the pairs. One can choose $j$ large enough for each fixed $K$ subject to the onset condition. This comparison does not include equality $3f=K$.
* The [two G37 maxima](../Assigned.md) are still open for unrestricted starts. Increasing the number of pairs using these same bounds leaves the guaranteed positions unchanged.

## Verification boundary

[Surplus](Surplus.lean) checks the two score inequalities and selection of sufficiently separated groups. [Repeated](Repeated.lean) checks the local chord, finite concentration and selection of a common label pair. See replay and [the earlier formal thinning](../../g38/lean/G38Primes.lean) and [denominator lemmas](../../g38/lean/G38Defect.lean). These finite deductions assume their moment, support and arithmetic hypotheses. The analytic and uniformity arguments are on paper.
