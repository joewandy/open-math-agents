# Eleven groups using a third factor in the prime count

**G22 paper argument for review, 26 December 2026.** Define

```math
k=11\cdot 2^{25\,000},\qquad J=25\,004,\qquad
 B_\dagger=2^{\,2^{\,10000 J k^2}} .
```

For each integer $B\ge B_\dagger$ the argument below, subject to the analytic estimates specified in [the distribution proof](distribution.md), gives two consecutive integers $z,z+1\in (B/e,B]$ that every set of distinct integers in $[2,B]$ with reciprocal sum one must omit. The same pair works when the two relevant prime rows choose their multiples independently. It therefore supplies the H4 conclusion at every such $B$ and every eligible lower endpoint. The estimate of prime counts is a paper proof under review. It depends in particular on the explicit dispersion and spectral estimates of [Peng, version 1](https://hexagonmath.org/pdf/2612.00039v1).

## How far this reaches

We use the natural logarithm three times because the numbers are so large. The table compares lower thresholds for the upper-range arguments. The first row marks the **start of the unsolved interval**.

| Boundary | $\log\log\log B$, rounded |
|---|---:|
| Lower edge of H4, $1.116544\cdot 2^{13475}$ | 2.21 |
| This paper argument, $B_\dagger$ | 34,681 |
| Previous G22 paper argument | 5,545,208 |
| [Peng, Theorem 1.1](https://hexagonmath.org/pdf/2612.00039v1#page=1) | 88,722,872 |
| G21 Lean theorem | 2,772,588,722,297 |

The new value on this scale is about 160 times smaller than in the preceding G22 argument. A ratio on this scale does not give the fraction of cases settled. The range $1.116544\cdot 2^{13475}<B<B_\dagger$ is still open here, even at the level of a paper proof. The G21 theorem and its submission files are unchanged.

## Why eleven groups can work

The goal is to find two primes whose multiples differ by one. A prearranged list of positions makes that automatic for a useful pair of prime values. The difficulty is that many primes could be bunched together in a short part of the list. We need an upper bound on prime pairs **within each group**, along with the total number of primes counted with a common weight.

A useful upper bound tests one prime by counting primes in progressions, and tests its partner by removing small prime factors. A second part of the weight gives credit to samples with many promising positions. Each use of this extra weight normally takes room away from the progressions for the first test. The main change here is how we estimate the error when the two parts occur together.

1. [Packing](packing.md) splits a sieve divisor into **three** factors with sizes chosen for each box, adapting [Pascadi's placements](https://arxiv.org/pdf/2505.00653v2#page=24). One factor is reserved for an extra averaging step along the lines of [Maynard's triple factorization](https://arxiv.org/pdf/2006.07088v1#page=5).
2. [Distribution](distribution.md) handles two different sets of auxiliary residues in the resulting square. Fixing a single modular quotient retains both sets. On taking a second square and summing that quotient, a nonzero determinant forces both auxiliary moduli to divide it. This controls repetitions even for very short frequency intervals. The remaining sum uses Peng's averaged spectral estimate. The new main and auxiliary exponents are .566 and .0104, up from .542 and .00092.
3. Counting now needs just four occupied groups out of eleven. At the new parameters the weighted first moment exceeds 86 before rounding losses. The upper bound on pairs in each group rules out having all the weight on samples occupying at most three groups. The smaller label count lowers the size needed for the construction and the explicit analytic estimates.

## Geometry

Use the [construction with separate divisors](../local/geometry.md#positions) at the new $k,J$ and threshold, in **eleven** groups. More precisely write $i-1=g_i k/11+j_i$ with $0\le j_i< k/11$, use $S_0=k^{900k},\ S=10^6 k S_0$ and keep the generous upper bound $U_0=26 S+S_0$. Place $h_i$ in the same intervals $[Sg_i+S_0 j_i,Sg_i+S_0 j_i+S_0/100]$. The argument there uses the number of groups only for this indexing and the bound on $U_0$. In particular its estimates for small valuations, distinct large prime factors on edges, and exact division after choosing $u$ all apply. We obtain

```math
c_i T_i(n)=Dn+u+h_i,\qquad 1\le u\le D,\qquad
 C_*=\max_i c_i<k^{1000k^2},\qquad D<k^{1000k^3}.
```

Every difference $d=|h_j-h_i|$ divides both endpoint divisors, and the residues and units are as in the earlier construction. With $X=SB/D$ we still have $\sqrt B<X<B,\ V=\log X>2^{9000J k^2}$, since $\log_2 k<J$. Thus $C_*<V^{1/8},\ C_*^2 C_*!<B$ and $10000(u+h_i)<B$.

Use $2.997X<n\le 2.999X$. Four occupied groups contain a pair with difference 3 through 8. Indeed in the absence of such a pair rotate the group indices modulo 11 to put an occupied group at zero. This preserves the restriction since $11-[3,8]=[3,8]$. The remaining groups lift into $[-2,2]$, where a span of 3 or more is forbidden. At most three groups can occur.

For the selected $i<j$, we have $2.9999S\le d=h_j-h_i\le 8.0001S$. Hence

```math
z=\frac{Dn+u+h_i}{d}=\frac{c_i}{d}T_i(n),\qquad
 z+1=\frac{Dn+u+h_j}{d}=\frac{c_j}{d}T_j(n)
```

are consecutive integers in $(B/e,B]$ since $2.997 e>8.0001$ and $2.999SB+B/10000<2.9999SB$. Both primes exceed $B/C_*$. The [factorial argument](../local/geometry.md#the-common-interval-and-the-exclusion) excludes both rows. In brief, a selected nonempty set of their multiples would give a positive sum of terms $C_*!/m$, divisible by the row prime and smaller than it. The harmonic sum condition puts $z$ in the span for every eligible lower endpoint.
