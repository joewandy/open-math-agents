# Seven groups whose every crossing works

All variables in this argument are finite. All logarithms are natural. Let $M$ be an integer with $\ell=\log\log M\ge e^{300}$. Set

```math
k=7\cdot 2^{132},\quad S_0=k^{900k},\quad S=10^6kS_0,\quad U=7S.
```

We build $k$ affine forms $T_i(n)=A_i n+b_i$ in seven groups of $k/7$ labels each. If two different groups have prime values at the **same** sampled integer, then there are consecutive integers $z,z+1$ in $(.16M,M]$ excluded from every exact unit sum through $M$. The [count](Moments.md) will put positive weight on such an integer.

The geometry uses [Peng's grouped forms](https://hexagonmath.org/pdf/2612.00039v1#page=3) with [G22's separate divisors](../g22/local/geometry.md). Here are the construction and size checks for the new parameters. In particular we do not require the earlier huge choice of $k$.

## Integral positions

Number the labels from 1. Write $i-1=g_i(k/7)+j_i,\ 0\le j_i<k/7$. Take $h_i$ in the closed interval from $g_i S+j_i S_0$ to $g_i S+j_i S_0+S_0/100$. We require these properties.

1. For $p\le2k$ prime, $v_p(h_i)=b_{ip}<k$ and $v_p(h_i-h_j)=\min(b_{ip},b_{jp})$ when $i\ne j$.
2. No prime $2k<p\le k^5$ divides a difference.
3. Each prime $p>k^5$ divides at most one unordered difference.

For the first write $i-1=(p-1)b_{ip}+r$ with $0\le r<p-1$. Prescribe $h_i\equiv (r+1)p^{b_{ip}}$ modulo $p^{\lceil k/(p-1)\rceil}$. Equal valuations give distinct units modulo $p$. At 2 the valuations are all distinct. In particular every $h_i$ is positive. The product $C$ of the small moduli has $\log C<8k\log k$. Indeed $\sum_{p\le 2k}\log p/p\le2\log(2k)$ by counting multiples in $(2k)!$, and $1/(p-1)\le2/p$. Each progression in its interval therefore has length $H_i\ge k^{891k}$ in number of terms.

With up to $k-1$ other coordinates fixed, the second condition forbids $a_p\le k-1$ classes at each medium prime. Put $a=\prod(1-a_p/p)$ over these primes. We have $\sum a_p/p<10k$ by partial summation of the prime upper bound of [Rosser and Schoenfeld (3.2)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6) from $2k$ to $k^5$ (even $\pi(x)\le2x/\log x$ gives a reciprocal sum below 4). Thus $a\ge e^{-20k}$.

Optionally impose one class modulo a prime $P>k^5$, or use $P=1$ for no condition. The number available differs from $aH_i/P$ by at most

```math
2^{-60k}H_i/P+k^{420k}.
```

Truncate inclusion and exclusion at $60k-1$ and $60k$. The density difference is at most $(10k)^{60k}/(60k)!<2^{-60k}$, using $e<3$. Each intersection has rounding error at most one by the Chinese remainder theorem. There are at most $(1+k^6)^{60k}<k^{420k}$ intersections in either sum. In particular the first two conditions admit a sequential choice.

Take a uniform tuple subject to those two conditions. Given all other positions, the conditional probability of a specified class at $P$ is at most $2/P+k^{-460k}$, by dividing the upper count by the lower unconditioned count at $P=1$. For two different edges condition first on all but one endpoint unique to the first edge. Then bound the probability for the second edge in the original law. The unconditional chance of both divisibilities is at most $(2/P+k^{-460k})^2$. By summing over primes up to $U$ and pairs of edges, the probability of any collision is at most

```math
(k^4/8)(8/k^5+2U k^{-920k})<1.
```

Fix a tuple satisfying all three. No independence between edges was used.

## Division and the sample

For each large prime on a difference let $a_p$ be its valuation and $e_p$ its edge. Put

```math
D=\prod_{p\le2k}p^k\prod_{p>k^5,\ e_p\ {\rm defined}}p^{a_p+1},
 \qquad c_i=\prod_{p\le2k}p^{b_{ip}}\prod_{e_p\ni i}p^{a_p}.
```

Take $1\le u\le D$ zero modulo the small $p^k$. At a large prime on $\{i,j\}$ take $u=-h_i\bmod p^{a_p}$, choosing a lift modulo $p^{a_p+1}$ avoiding both $-h_i,-h_j$. No other $h_l$ has this residue modulo $p$. Thus at each prime in $D$ the valuation of $u+h_i$ is exactly that in $c_i$, strictly below that in $D$. We have

```math
A_i=D/c_i,\quad b_i=(u+h_i)/c_i,\quad c_i T_i(n)=Dn+u+h_i .
```

Every prime in $D$ divides every $A_i$ and no $b_i$. For $i<j$ the difference $d=h_j-h_i$ is $\gcd(c_i,c_j)$. The determinant $A_i b_j-A_j b_i=Dd/(c_i c_j)$ has all prime factors in $D$. Outside the primes of $D$ the forms have distinct simple roots.

We have $U<D$ because the small primes alone give $\log D\ge k\pi(2k)\log2>902k\log k$, by $\pi(2k)\ge2k/\log(2k)$. Also

```math
\log D\le 2k^2\log(2k)+2\binom k2\log U<1000k^3\log k .
```

Let $Z=k^3$ and $W$ be the product, without repetition, of the primes through $Z$ and the prime divisors of $D$. Use

```math
X=SM/D,\quad V=\log X,\quad H=\log V,\quad w=\varphi(W)/W.
```

Here $93.43<\log k<93.45$. Consequently

```math
\log(DW)\le (2000k^3+3Z)\log k<e^{293},\qquad
 .99\log M<V<\log M,\qquad H\ge e^{300}-1,\qquad DW<V^{.001}.
```

The first upper bound uses only $W\le D Z^Z$. It gives the comparison of $V$ with $\log M$ before using $H$. See rational checks.

At each prime of $W$ outside $D$, there are more than $k$ residues, so fix a single $n_0\bmod W$ avoiding every root. Sample

```math
n\equiv n_0\bmod W,\qquad .98 X<n\le .99 X,\qquad N_0=.01 X/W .
```

In coordinate $T_i$ this is a reduced class modulo $F_i=A_i W$ with $\varphi(F_i)=A_i\varphi(W)$ since every prime of $A_i$ belongs to $W$. Its two endpoints $x_\pm$ are in $[X,2DX]$ since $A_i\ge2,\ b_i<2D$. In particular $T_i(n)>M/V^{.002}>\sqrt M$ by $X=SM/D$.

## A crossing gives a pair forbidden for every list

For $g_i<g_j$ the ratio $d/S$ lies between .9999 and 6.0001, and $0<u+h_j<.0001SM$. Thus

```math
z=\frac{Dn+u+h_i}{d}=\frac{c_i}{d} T_i(n),\qquad
 z+1=\frac{Dn+u+h_j}{d}=\frac{c_j}{d}T_j(n)
```

are integers with $z>.98M/6.0001>.16M,\ z+1<.9901M/.9999<M$.

For either prime value $p$ let $K_p=\lfloor M/p\rfloor<V^{.002}$. We have $K_p K_p!<p$, since $(V^{.002}+1)\log(V^{.002})<V/2$. At a prime above $\sqrt M$, clearing denominators and reducing modulo $p$ any exact sum through $M$ forces its selected cofactors $j$ to satisfy $p\mid\sum K_p!/j$. Every nonempty sum is positive and at most $K_p K_p!$. The row must be empty. The two prime values cannot be equal, as that prime would divide consecutive integers. Both positions are therefore absent in every such exact sum.
