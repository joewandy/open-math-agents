# A weighted prime estimate with many simultaneous progressions

This is part of the [G23 paper argument](README.md). It uses the proofs of [Peng, §§5, A and B, version 1](https://hexagonmath.org/pdf/2612.00039v1#page=10), the [initial adaptation](../../g22/local/distribution.md) and the [shared auxiliary modulus](../../g22/adversarial/shared-distribution.md). The estimates (6) and (22) of the paper are inputs. In particular the [zero-free result used for (6)](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/003.md) concerns all Dirichlet characters. We have not checked these analytic arguments in Lean. The numerical parameters differ from the printed Theorem 5.1 and from G22. We explain the changes to their proofs here.

## Distribution needed

Use [estimate (D)](../../g22/local/distribution.md#estimate-used), with

```math
k=11\cdot2^{6000},\qquad J=6004,\qquad
 v_x=\log x\ge 2^{8000J k^2},\qquad \log F\le 2^{k^{1.6}}.
```

Keep its reduced fixed class, rational roots, squarefree auxiliary modulus $q\in[Q,2Q)$, weights $\gamma(q,u)$ and disjointness requirements. Put $Q=x^\theta,\ 0\le\theta\le.019,\ q\le x^{.019}$. The main weights in (D) will be specified below instead of using arbitrary weights with (7). As in the earlier argument the right side is
$x\exp(-v_x^{1/100}/4)$ after normalization of the main weight.
Here $X\le x\le 10DX$ with $D$ and $X$ from [the construction](README.md). Use the [upper and lower Rosser weights](../../g22/adversarial/switch.md#direct-and-reversed-sieves). The short factor in every case is either of these on $Z<p<X^{10^{-12}}$ with level $X^{.000004}$.

* For primes take any one marked subcell from [the count](count.md), including the empty one. Multiply the short factor by the marked slots and the specified long Rosser factor of level $X^b$ divided by the product of the marks. A vanishing lower term can be left out. Use each mark as a prime factor restricted to its designated interval. Each slot has weight one before any outside scalar. The product must be squarefree.
* In the [product variant](../../g22/adversarial/switch-distribution.md#a-product-with-one-prime-variable) replace $\Lambda$ in (D) by $b_h$ there, and $x$ in the main term by $\sum b_h$. Here the distinguished prime is in an arbitrary interval in $[x^{.055},x^{.24}]$, every prime of the other factor exceeds $x^{.055}$, and every prime of $F$ is smaller than $x^{.055}$. Keep the bound $|a_m|\le\tau(m)^2$. The long factor in this case is a single upper Rosser weight on $X^{10^{-12}}\le p<X^{1/4}$ of level $X^{.553}$.
* The normalization in both cases is division by $(100\log X)^{4\cdot10^{18}}$. The short factor can be included as a single coefficient bounded by one. No conditional count of primes at a pair of distinct forms is being used in (D).

## Assigning prime factors to the three lengths

Here is the change in the factorization argument. Measure slot sizes as logarithms to base $X$ first. Set

```math
A=.9236,\quad B=1.9236,\quad E=1.9152875,\quad z=4/68,
 \qquad u(b)=\min\left(\frac{B-2b}3,\frac{256E-624b}{551}\right).
```

For $0\le W\le 1/3$ we want to put the prime slots **other than the short divisor** in bins of sizes $s,d,f$ with

```math
s\le W,\quad d\le u(b),\quad f\le A-b-W,\quad d+f\le b-W .       \tag{1}
```

The fourth bound matters. The room in the last two individual bounds comes from their overlap
$u(b)+A-2b$. The first three constants account separately for the diagonal, ordinary spectrum and exceptional spectrum. For example $A=1-4(.019)-.0004$ and $E=B-(7/16)(.019)$. Scaling a single exponent for the unweighted problem would lose some of this room. Our use of the sizes of marked prime factors is motivated by [Pascadi, §5.2](https://arxiv.org/pdf/2505.00653v2#page=28).

Write a list as *admissible at* $b$ if all entries are nonnegative and at every position the sum of the earlier entries plus twice the current entry is at most $b$. Two nonnegative capacities of sum at least $b$ then suffice, since when we reach any entry one has at least that much space left.

In a marked subcell there are $r$ mark intervals with lower and upper endpoints, ordered from the largest separately. These bound the corresponding order statistics pointwise. For a subset $S$ of positions let $l,h$ be the sums of the lower and upper endpoints in $S$. Let $R$ be the required two-bin sum on the list of **remaining upper endpoints** in order, zero for an empty list. The rule in [levels.cpp](levels.cpp) requires admissibility of the full marked upper list at $b$, along with

```math
.45\le b\le\min(A-1/3,.662-3.2(.019)),\qquad
 h\le u(b),\qquad R+h\le b .
```

It suffices for one of the following further conditions to hold at that subset.

1. $2b-A\le l$.
2. $R\le A-b$ and $z\le u(b)+A-2b$.

The code tries all subsets. Its integer maximum is in units $1/N_*=1/(10^5\cdot68\cdot20)$. Every candidate is rounded down in these units. In the second test, for example, the upper bounds involving $z$ are $(B+3(A-z))/8$ and $(256E+551(A-z))/1726$. The C++ integers use truncation toward zero. Negative candidates cannot contribute, even when a small negative quotient is truncated to zero. A zero return forbids a positive coefficient on the whole marked tuple. For a negative coefficient it means that the lower contribution on that subcell is set to zero.

To verify (1), append the long sieve slots to the marks in their decreasing order after sorting the marks themselves. If the sum of the marks is $t$, the tail is admissible at $b-t$ and has all entries at most $z$. Indeed a tested position in the Rosser support has coefficient three in its prefix test. An untested position follows a tested position except for the very first slot of a lower sieve, where we explicitly require $2z\le b-t$. Thus the concatenation is admissible at $b$.

For test 1 let $D_0$ be the actual sum in $S$. If $D_0>b-W$, use just the first two bins of sizes $W,b-W$ on the whole list. Otherwise assign $S$ to the middle bin. The remaining list is admissible at $b-D_0$, by $R\le b-h$ on its marks and the original tail test. Use the other bins with capacities $W,b-D_0-W$. The latter fits since $D_0\ge2b-A$.

For test 2 first plan the marks with only the individual capacities. Use the middle bin for $S$, and the two-bin argument with total $A-b$ for its complement. Execute this assignment in **original order** subject also to the fourth bound. Write $s',d',f',g'$ for the remaining capacities in (1). Whenever $g'\le\max(d',f')$, complete the packing with $s',g'$ using admissibility of the remaining list at $s'+g'$. Until then the individual plan fits the fourth constraint. After the marks each further slot fits the middle bin if we have not stopped, because $d'+f'-g'=u(b)+A-2b$ and $g'>f'$. This proves (1), including for zero marks.

In the product estimate $b=.553$. Use the [six initial placements](../../g22/triple/packing.md) with all lengths multiplied by $.553/.5661$ and arbitrary first capacity $0\le W\le 2b/3$. The only inequalities involving the first capacity in that proof are its nonnegativity and nonnegativity of $2b/3-W$. Thus $u=4b/9$ and capacities $W,u,2b/3-W,b-W$ suffice, since the tail after the first six slots has entries at most $b/9$. These capacities imply (1) by unmarked.

## From a packing to a distribution bound

Use the scale estimates (D1) and (D2) of [the original adaptation](../../g22/local/distribution.md#2-accounting-for-the-starting-scale), the latter with $x^{10^{-26}}$ in place of $x^{10^{-23}}$. In fact $\log k>4160$ still gives $10^6b'(k+3)H<k^{1.1}$ and $10^6(k+3)H k^{-1.2}<10^{-100}$ with $H=100(10^{18}+20+J)$ and $b'<2\cdot10^{12}$ as there. The double-log comparison for (D1) uses $k^{1.8}\ll Jk^2$ with ratio below $10^{-100}$. The same estimates pay for a fixed $10^{100}$ extra terms and for multiplying the short or long product coefficient by any fixed factor below $10^{50}$.

Partition the main modulus into dyadic lengths $x^\xi$. The prime estimate uses the same Heath–Brown expansion and retained boxes as in [Peng, p. 12](https://hexagonmath.org/pdf/2612.00039v1#page=12), with the roughness condition separated on each variable. For the product estimate use the two variables in its definition. Retain $\tau_*=5\cdot10^{-11}$.

* For $\xi+\theta<.5-\tau_*$ use the same mean over complete moduli as in [the prime proof](../../g22/local/distribution.md#3-dependence-on-the-classes-and-conclusion) or [the product proof](../../g22/adversarial/switch-distribution.md#small-complete-moduli). The short prime in the latter proof has length at least $x^{.054}$, even allowing endpoint displacements, and the other variable has upper length $x^{.946}$. Replace $x^{.93}$ in the large-sieve comparison by $x^{.974}$, since $\sqrt{x}\sqrt{x^{.946}}=x^{.973}$. The conductors $r\le x^{.0001}$ with the bound $10^{13}(1+v_x)^2 rN^{31/32}+2v_x$ cost less than $x^{.999}$, since $.054/32-.0002>.0014$. The fixed class comparison costs less than $x^{.999}$ by the same prime estimate. Restoring coprimality with the moving moduli costs less than $x^{.95}$, as every product has fewer than 20 prime factors all above $x^{.055}$ up to inclusion of the endpoints. The products are prime to $F$. Thus the same box estimates and the discards on the two boundaries apply.
* For the remaining prime boxes normalize the logarithms of the lengths to sum to one. There is either a single length of exponent $m\ge.465$, or a subproduct of exponent $.065\le\nu\le1/3$. If the latter is impossible, the sum of all terms below .065 is itself below .065 by taking a minimal crossing. At most two more terms can exceed $1/3$. This proves the assertion, also checked by grouping. The long single length must be smooth in the sense of the Type I argument. In the subproduct case the longest of at most eight factors has length at least $x^{.065/8}/2>x^{1/128}$ allowing the short-box errors. Hence the ratio estimate [Peng Lemma 5.6](https://hexagonmath.org/pdf/2612.00039v1#page=16) applies.
* In large product boxes take the distinguished prime as the short variable, also allowing $.05\le\nu\le1/3$. The ratio estimate is as in [the switched proof](../../g22/adversarial/switch-distribution.md#large-complete-moduli), since the short variable itself is a prime of exponent $>.05$. The small changes in box and normalization exponents fit the earlier cutoff allowances. The long variable is still above $x^{.66}$.

For the main coefficient expand in prime slots and use dyadic boxes meeting the specified support. The number of long slots including marks is below $10^{13}$, since every prime has exponent at least $10^{-12}$. In each such box use **one witness** to the support when applying (1). Every upper endpoint in the box is within a factor two of its assigned witness. Converting to exponents relative to $x$ can only reduce the witness lengths. The cumulative enlargement even over $10^{18}$ places costs less than .000001. The entire short divisor is independent of these slots and costs at most .000004.

Use the [Fourier expansion and coloring](../../g22/triple/distribution.md#keeping-the-factors-disjoint) after each assignment. The additional tests are one-variable intervals, the ordering, and log product tests. In particular $2z\le b-t$ is a test on the product of the marks and the shortened upper endpoint in [the count](count.md) is imposed by testing the square of the largest long prime times that product. The number of Fourier interval tests is below $10^{15}$. Labels in the same bin are kept distinct, and no ordering of their numerical values is required by the weight. The slot count, the number of dyadic boxes and Fourier costs thus fit the normalization above by [Peng, pp. 7–8](https://hexagonmath.org/pdf/2612.00039v1#page=7). The bound for any individual bin coefficient is at most $\tau^{10^{18}+8}$ by counting decompositions of the squarefree product. This argument needs no factorization uniform in the Heath–Brown length.

**Type I.** Use capacities .185 and .406 for the two factors of the main modulus, including the short divisor. Their sum .591 suffices by admissibility and the enlargement bound. If the actual dyadic exponent of the first bin is $\rho$ then $\xi-.406\le\rho\le.185$ with $s=\xi-\rho$, before the small length perturbations already allowed in the Type I argument. Equivalently use the nominal last capacity .406, reserving the short divisor there, and take the two ideal lengths up to constant factors from the nonempty dyadic restrictions on their product. Use the fixed form of [Peng (22)](https://hexagonmath.org/pdf/2612.00039v1#page=26), as in [the earlier calculation](../../g22/triple/distribution.md#two-types-of-box). For $.465\le m\le\xi+\theta$ the diagonal and Poisson zero are below $-.0009,-.13$. The ordinary and exceptional fourth powers are below $-.22,-.05$. The natural dual length has exponent $2\rho+s+m-1>.02$, and $2\theta+s<m$, $2\theta+2\rho+s<1$. These length tests, the extra coefficient tests and the exponents are checked in typeI. As before a larger $m$ is covered by the endpoint or the discarded tail.

**Type II.** In (1) take $W=\nu-\theta-.000002$, positive and at most $1/3$. Put the short divisor in the last bin. Write $s,d,f$ for the ideal dyadic sizes of the three bins, $\rho=d+f$, $\xi=s+\rho$, $\beta=\nu-\theta+\rho$. Allow .000001 for each individual or joint enlargement and add .000004 where the short divisor occurs. By budgets

```math
s\le\nu-\theta-.000001,\quad
 2\beta-d\le .92362,\quad 2\beta+3d\le1.92362,\qquad
                 (624\beta+551d)/256\le1.91531.
```

These are the precise requirements that replace (2) of [the shared-modulus proof](../../g22/adversarial/shared-distribution.md). Use that proof with the auxiliary modulus and its label on the **outside** of the first Cauchy inequality. The fixed class and moving roots satisfy the same reduced-residue conditions. Compatibility at the shared prime factors is equality of the short residues in the two columns. The progression and ratio lengths have room by the first inequality and $1-\nu>.66$. In the mixed term the modulus including the retained small divisor now has length below $x^{.612}$, still shorter than the long variable with a power margin. All the discarded cases bound the number of progressions by the same divisor powers and use (D1)–(D2).

In more detail, let $H_0=2\rho+s+\theta+\nu-1$ be the logarithmic frequency length. It is below .22, so dropping the real phase still leaves the stated power saving. In the projection onto the two free variables freeze $h\bar a\bmod q\Delta$ as in [equations (3)–(5)](../../g22/adversarial/shared-distribution.md), with $a$ the middle divisor, $\Delta$ the stripped column intersection. The zero determinant pays for all $q$, giving exponent $2\beta-d+4\theta-1\le-.00038$. At nonzero determinant, $q$ divides the determinant. The line multiplicity bound on the coefficient norm still applies since $H_0-d<-.038$. The five logarithmic lengths in the averaged estimate (22), in order $U,V',T',C,D'$, are

```math
2d,\quad 0,\quad \nu-\theta-s+d+H_0,
                  \quad \nu+\rho,\quad \nu+f .
```

In particular $T'/U<x^{-.038}$, $C/\sqrt U>x^{.157}$, and $P_0=x^d$. If a frequency survives the cutoff, $d>.037$ and the full dual range fits $P\le U^{375/512}$, including the cutoff losses as in the earlier calculation. The spectral argument $C\sqrt U/\sqrt{P T'}$ exceeds $10^7$, even after perturbations.

The remaining exponent in the second square is

```math
2\theta+\tfrac32d+\tfrac{\xi+\beta}2-1+
     \tfrac7{64}\big(2\beta+2\theta-(31/8)d\big)_+ .
```

Both branches are below $-.00018$. Here the coefficient 551 in the test for $u$ is $256(3-(7/32)(31/8))$, and $624=256(2+7/16)$. These inequalities, including the lengths in the preceding paragraph, are checked in typeII. The separation, cutoff and inversion losses in [the shared calculation](../../g22/adversarial/shared-distribution.md#spectral-evaluation) use at most $x^{200\cdot10^{-18}}$ of the power savings. The ordinary power margin still exceeds $\tau_*/4$ after the roots. Thus the same sum of box errors, boundary strips and Fourier weights proves the two distribution estimates at the start of this note, subject to the paper inputs there.

The arithmetic in this note covers the changes of scale, the two types and the length conditions. The correctness of the analytic proofs being adapted, including the use of the spectral estimate, is a separate review question.
