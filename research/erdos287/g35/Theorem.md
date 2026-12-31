# G35 · Every start at an assigned maximum

> In the G41 argument, use [the direct sieve estimate](../g39/Sieve.md) for the expectation bounds and [the marked corrections](../g39/marks/Review.md). The historical constants in this note apply to their own parameters.

**Written result, conditional on the analytic estimates specified below.** Set

```math
k=11\cdot2^{5665},\qquad J=5669,\qquad M_0^*=2^{\,2^{\,10000Jk^2}}.
```

For **every** integer $M\ge M_0^*$, two consecutive integers $z,z+1$ with

```math
\frac{2.997}{8.0001}M<z<z+1\le M
```

are omitted by every exact sum of distinct reciprocals supported on $[2,M]$. In particular every strictly increasing list of at least two integers greater than one ending at this $M$ with reciprocal sum one has a successive gap at least three. There is no restriction on its first entry.

All logarithms are natural. The threshold has third logarithm between 7875.63994 and 7875.63995. The earlier [G23 weighted argument](../g23/weighted/README.md) gives 8340.1059 to 8340.1060. This extends the upper range of this argument. It gives no continuous result from the lower endpoint to this range, and it does not establish that any particular maximum failed all other possible tests. The open range includes the general late-start problem at third logarithm 300.

## An assigned case with a late start

For a specific example take

```math
r_*=\left\lceil\frac{\exp(\exp(7876))}{\log 30}\right\rceil,
       \qquad M_*=42\cdot30^{r_*}.
```

The third logarithm of $M_*$ lies in $[7876,7877)$, since $\log M_*$ is between $\exp(\exp(7876))$ and that number plus $\log(42\cdot30)$. This maximum is fixed without any choice after a prime search. The same claim applies at **every** $42\cdot30^r$ in the extended range.

For these maxima the prime powers $2^{r+1},3^{r+1},5^r,7$ are below the square root, as $25<30$. Hence the sole seed $\{M\}$ lies on the square-root grid in [G28, (1)](../g28/Optimal.md). With the extra paper inputs there an exact list exists with first term **strictly above** $.36M$. Indeed use $a=\lceil .3601M\rceil$ in its proof. Then $\log(M/a)>1.02$ since $.3601e^{1.02}<1$ with room for rounding. The reserves are above $.5M$, and the terminal inequality there still holds since $.988\cdot1.02>1.007$ and all other losses and the grid reserve together are less than .001 at this scale. This use of G28 is solely to exhibit late attainability. Safety at an arbitrary maximum uses no assumption on attaining it.

## Analytic inputs and what changes

The argument uses the [G22 geometry](../g22/triple/README.md#geometry), the [moment calculation](../g22/adversarial/shared.md), and the [G23 signed count](../g23/weighted/count.md), with changes detailed here and in [Packing](Packing.md) and [Prices](Prices.md).

1. For distribution we use the proof of [G23 distribution](../g23/weighted/distribution.md), including its adaptations of [Peng v1, §5 and Appendices A–B](https://hexagonmath.org/pdf/2612.00039v1#page=10), specifically (6), (22), and [G22 shared distribution](../g22/adversarial/shared-distribution.md). The implication needed is that the estimates there follow for the given root and coefficient classes from the displayed Type I and Type II length conditions and scale controls. We use the proof with verified placements of slots, **not** an assertion that Peng's printed theorem already has the new parameters. The specific inequalities and the scope of the two alternatives are stated below.
2. For linear sieve expectations and ordinary reference transfers we use the [G22 calculation](../g22/adversarial/switch.md#estimating-the-expectations), including [Bordignon, Johnston and Starichkova, Proposition 13](https://arxiv.org/pdf/2207.09452v6#page=14), and the [G23 error bounds](../g23/weighted/count.md). We retain all ordinary indicators on the other labels, both signs of the score and the full factorial multiplicities. The sharper numerical bounds on the integrals are separately reproducible.
3. The first route retains the strong zero-free input underlying Peng (6) and its character argument for (15). A second route in [Classical](Classical.md) and [Ratios](Ratios.md) replaces that part by an exceptional-prime construction and explicit restricted character estimates. Neither route verifies (22) or the subsequent use of the dispersion argument from first principles. This qualification matters in comparing with the much more restricted [G34 theorem](../g34/Theorem.md), which uses only estimates below the square-root level.

## 1. Common progression and scale

Use eleven groups indexed by $0,\ldots,10$, each with $k/11$ labels. Take the positions in [G22](../g22/local/geometry.md), with $S_0=k^{900k}$, $S=10^6 k S_0$ and the group index and in-group positions as in the eleven-group construction. This gives positive integers $D,u,h_i,c_i$, the forms
$c_iT_i(n)=Dn+u+h_i$, and

```math
g_i S\le h_i<g_i S+.0001 S,\quad
 c_i< k^{1000k^2},\quad D<k^{1000k^3},\quad
 |h_j-h_i|\mid c_i\ \ (i\ne j).
```

Each prime of $D$ divides each slope $A_i=D/c_i$ and no intercept. A determinant of two distinct forms has no prime divisor outside $D$. At label $l$ the other roots are $(h_l-h_i)/c_l$, of absolute value strictly between zero and one. Their heights, units and determinant factors meet the root requirements of the distribution proof.

Write $X=SM/D,\ V=\log X,\ Z=2^{k^{3/2}},\ W=\prod_{p\le Z}p,\ w=\varphi(W)/W$. Use the variant of $W$ in Classical only on the second route. In both versions choose one residue modulo $W$ avoiding all roots. Take $2.997X<n\le2.999X$ in that residue, with $N=.002 X/W$. Here $W$ denotes the fixed modulus, not the first capacity in Packing.

The [scale check](scale.py) gives $3929<\log k<3930$ and $\log_2 k<J$. The geometry estimates give $.99\log M<V<\log M,\ V>2^{9000J k^2},\ 10000(u+h_i)<SM,\ C_*=\max c_i<V^{1/8}$. In particular $C_*^2 C_* !<M$. Every hit $p=T_i(n)$ has $p>M/C_*$, $p^2>M$, and $m!\,m<p$ for $m=\lfloor M/p\rfloor$. For all the endpoints $X\le x\le10DX$, $v=\log x\ge2^{8000J k^2}$ and $\log F\le2^{k^{1.6}}$, $F=A_lW$. The [G22 scale estimates (D1) and (D2)](../g22/local/distribution.md#2-accounting-for-the-starting-scale) hold with $x^{10^{-26}}$ in (D2). Specifically, for $H=100(10^{18}+20+J)$ and $b'<2\cdot10^{12}$ there,

```math
10^6b'(k+3)H<k^{1.1},\qquad 10^6(k+3)H k^{-1.2}<10^{-100},
 \qquad k^{1.8}/(Jk^2)<10^{-100}.
```

These are checked against powers of two without building $M$. After two logs in (D1) the comparison is again $2k^{1.8}<4Jk^2$. Thus the use of a smaller $k$ does not presume the old lower bound 4160 on its logarithm.

## 2. Distribution with the new assignments

Use the normalization, short level .000004, auxiliary range $0\le\theta\le.019$, subintervals, small-complete-modulus threshold $\xi+\theta<.5-5\cdot10^{-11}$, reduced fixed class and signed linear combinations of [G23](../g23/weighted/distribution.md). Here $\xi$ is the main modulus exponent. In its notation (D) has error $x\exp(-v^{1/100}/4)$ on dividing the main coefficient by $(100V)^{4\cdot10^{18}}$. In the prime version take the level rule in Packing. In the product version take the distinguished prime in the selected bin, with every remaining prime exceeding $x^{.055}$, coefficient bounded by $\tau(m)^2$, and the single upper Rosser level .553 or .560 as specified. The main count in this version is the unrestricted product count, divided by the totients as in Prices.

For the large blocks each prime convolution either has a smooth factor of exponent at least .465, or a subproduct of exponent $\nu\in[.065,1/3]$, with a factor of length at least $x^{1/128}$, as in G23 grouping. Products always have the latter type with $\nu\in[.05,.24]$. In Type I the ideal two capacities .185 and .406 still suffice, including the short sieve divisor. For Type II use first capacity $\nu-\theta-.000002$. Place the prime slots by (1) of Packing. Add the short sieve divisor to the last factor. With the actual ideal lengths $s,d,f,\ \rho=d+f,\ \xi=s+\rho,\ \beta=\nu-\theta+\rho$ the G23 enlargement of .000001, and .000004 for the short divisor, gives

```math
s\le\nu-\theta-.000001,\quad
 \xi\le.591,\quad\beta\le.59031,\quad d\le.342,\quad
 2\beta-d\le.92362,\quad 2\beta+3d\le1.92362,\quad
 (624\beta+551d)/256\le1.91531 .
```

These are precisely the inputs to **budgets** and **typeII** of that calculation. In particular the zero-determinant exponent $2\beta-d+4\theta-1$ is at most $-.00038$ and the ordinary and exceptional spectrum exponents are below $-.00018$. We do not remove either loss for the auxiliary class.

The choice of bin and level is made for the whole labelled profile or cell. For each dyadic slot box intersecting the support pick one support witness, as in G23. The partition can then depend on that box and the short length. No partition depends on the free variables inside a separated sum. Subsequent upper endpoints are at most double the witness values, paid for in the enlargement above. The new interval tests choose a partition for the proof. They add **no tests** to the separated coefficients. The original coloring, ordering, squarefree and interval Fourier arguments therefore apply without increasing their slot or box counts. The short-variable ratio and fixed-class estimates use the character input of the route chosen. The rest of the large-block estimates are precisely the analytic dependency in item 1.

## 3. Comparison at the very same score

Use the short polynomial $P$ and the long correction $Q$ from [G23](../g23/weighted/README.md#sample-and-moments). Keep even their tuning fixed,

```math
h=.00943V/(k\log k),\quad Y=10^{-13}V,\qquad
 \delta=.0095,\quad\lambda=.48 .
```

Write $I,J_1$ for the harmonic sums of the squared and unsquared one-coordinate weights, $M_d=I^{k-d}J_1^{2d}$, $T=kJ_1^2/(wVI)$, and $[H]=\sum_n H(n)/(NM_0)$. The subscript zero here is distinct from the threshold $M_0^*$. Let $C_g(n)$ count the primes in group $g$, $C=\sum_g C_g$, and $\epsilon=.00001$.

The [directed bounds](result.txt) give $36.7124<T<36.7501$. In detail $k^4/(wh),h/Y<10^{-20}$ and

```math
\log k-18<\log(1+Y/h)<\log k-16 .
```

Use the [elementary harmonic bounds](../g22/local/count.md#size-and-concentration) with .001 extra in each direction and relative error $10^{-10}$ on $I$, covering also the possible omitted prime. The total mean log of the ordinary coordinates is below $.009433V$ and their variance sum at most $1.01khY$. Even after $4Y$ there is $.000066V$ to spare. The Chebyshev tail is below $10^{-10}$, and the repetition, matrix and reference bounds are unchanged. The two-support sizes are still .979 for the mass and .499 for a mixed one-prime term. On the first route use (6) for the short prime term and the mean estimate of Peng for the mixed one. On the second use the mean estimate of Classical for both.

Thus the five mass and single-prime comparisons of G23 give

```math
[P^2]\le1+\epsilon,\quad [P^2 C]\ge(1-\epsilon)T,\quad
 [P Q]\le\epsilon T,\quad [Q^2]\le(\lambda+\epsilon)T+\epsilon T^2,
 \qquad [P Q C]\ge(\lambda-\epsilon)T-\epsilon T^2 .
```

By [Prices](Prices.md) and the same diagonal one-prime upper estimate,

```math
[P^2\sum_g C_g^2]\le(1+\epsilon)T+3.4141T^2/11 .
```

If no occupied groups have distance 3 through 8, there are at most three occupied groups at every $n$. Apply $C^2\le3\sum_g C_g^2$ and $[(PC-TP-Q)^2]\ge0$. This is impossible since

```math
1-8\epsilon-3(3.4141)/11-(2.52+6\epsilon)/T > .00015 .
```

The actual [Lean implication](lean/G35Score.lean) uses just $T\ge36.7$.

For a control keep **the same $k,h,Y,\delta,\lambda$**. Even with no transfer or rounding errors the old direct and reversed prices from [G23 μ](../g23/weightedmu/README.md) and [G23 ν](../g23/weightednu/README.md) give

```math
R_{\rm old}\ge 3.263488723836966526+(2/.553)(.04239734322212397543)>3.4168.
```

Here we compare the ideal separate scores at total one. Even allowing $43\cdot10^{-10}$ in the density estimate would leave the strict lower bound. Thus $1-3 R_{\rm old}/11-2.52/T<0$ even with $T$ increased to 36.9. This is an ablation of the earlier pricing rule, not an impossibility result for other scores or other proofs.

## 4. Return to the actual list

Choose one hit from each of two occupied groups at distance 3 through 8 at the **same** $n$. If their shifts are $h_i<h_j$, then $2.9999S\le d=h_j-h_i\le8.0001S$. Dividing their two hit equations by $d$ gives consecutive integers

```math
z=(c_i/d)T_i(n),\qquad z+1=(c_j/d)T_j(n).
```

The interval for $Dn$ and the shift bound give the locations claimed. Clearing at either prime $p$ after multiplying by $p$ forces a nonempty set of cofactors through $m=\lfloor M/p\rfloor$ to have $\sum m!/j\equiv0\bmod p$ if any multiple is selected. This is impossible by $0<\sum m!/j\le m!\,m<p$. The pair is absent for every exact set through $M$.

Since $1000M\le2718z$, the whole tail from $z+2$ through $M$ has reciprocal mass at most $\log(M/(z+1))<1$. A list ending at $M$ has an entry on each side of the omitted pair and a successive gap of at least three. [G35Main](lean/G35Main.lean) joins the sample, counts, geometry and this ordered-list implication. See the verification boundary.
