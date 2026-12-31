# Placing six groups for a prescribed test

Fix an integer $N$ with $\log\log\log N\ge300$, two sample options $a\in\{.965,.98\}$, and centres $0\le t_0<\cdots<t_5\le10005$ of successive spacings at least one. Use **one** option and one configuration at a time. In this proof and the [moment proof](Signed.md) the variable $X$ is the sampling scale, distinct from the lower endpoint in the [theorem](Theorem.md).

## Integral shifts

Set

```math
k=6\cdot2^{132},\quad S_0=k^{900k},\quad S=10^6 k S_0,\quad H_0=10006 S.
```

Index the labels by $i-1=g_i(k/6)+j_i,\ 0\le j_i<k/6$, starting at $i=1$. Seek an integer $h_i$ in the real interval

```math
[t_{g_i}S+j_i S_0,\ t_{g_i}S+j_i S_0+S_0/100].
```

Then $0\le h_i-t_{g_i}S<10^{-4}S$ and $h_i<H_0$. All intervals are disjoint and ordered, even for nonintegral centres.

Here is the adaptation of [G32 Forms](../g32/Forms.md). For $p\le2k$ prime write $i-1=(p-1)b_{ip}+r_{ip}$ with $0\le r_{ip}<p-1$, and require
$h_i=(1+r_{ip})p^{b_{ip}}\bmod p^{\lceil k/(p-1)\rceil}$.
Thus the valuation of $h_i$ is $b_{ip}<k$, and that of each difference is the lesser valuation, even at 2. The common modulus $C$ has $\log C<8k\log k$ by the factorial bound in G32. Each interval has at least $k^{891k}$ candidates in its class. Also $\log H_0<901k\log k$.

For $2k<p\le k^5$ require distinct residues. With all other positions fixed, or with an initial segment fixed, avoid at most $k-1$ residues at each such prime. Let $H$ be the number of candidates before this step, let $r_p$ count the forbidden residues, and let $v=\prod(1-r_p/p)$. The [Rosser and Schoenfeld bound](../g32/Inputs.md) $\pi(x)<2x/\log x$ gives $\sum r_p/p<10k$ by partial summation and hence $v\ge e^{-20k}$. With an optional single residue added modulo $P>k^5$ prime, or $P=1$ for no extra condition, the admissible count differs from $vH/P$ by at most

```math
2^{-60k}H/P+k^{420k}.
```

Indeed use inclusion and exclusion through $60k-1$ and $60k$. The density spread is at most $(10k)^{60k}/(60k)!$, and the rounding errors at most $(1+k^6)^{60k}$. Sequential choice is possible.

Choose a tuple uniformly subject to these conditions. Conditional on all other positions, the probability of any given class at $P$ is at most $2/P+k^{-460k}$ by division using $P=1$. For any two different edges, condition on all but one endpoint unique to the first. Apply the bound to the first, then separately to the probability for the second under the original law. The chance of a prime above $k^5$ on two edges is at most

```math
\frac{k^4}{8}\left(\frac8{k^5}+2H_0 k^{-920k}\right)<1.
```

This uses $P<H_0$ and the bound for $\sum_{n>k^5}n^{-2}$. Fix a tuple where every larger prime on a difference belongs to a unique edge.

## Divisors and scale

For a large prime on an edge let $r_p$ now denote the valuation of that edge and let $e_p$ be the edge. Define

```math
D=\prod_{p\le2k}p^k\prod_{p>k^5\text{ on an edge}}p^{r_p+1},
 \qquad b_i=\prod_{p\le2k}p^{b_{ip}}\prod_{e_p\ni i}p^{r_p}.
```

Choose $1\le u\le D$ zero at the small prime powers $p^k$. At a large prime on edge $\{i,j\}$, choose $-h_i\equiv-h_j\bmod p^{r_p}$ and a lift avoiding both negatives at the next power. No third label has the same residue modulo $p$. The Chinese remainder theorem gives

```math
\gcd(D,u+h_i)=b_i,\qquad
 A_i=D/b_i,\quad T_i(n)=A_i n+(u+h_i)/b_i .
```

Every prime of $D$ divides each slope and no intercept. For $i<j$ the positive difference $\Delta=h_j-h_i$ equals $\gcd(b_i,b_j)$. The determinant $D\Delta/(b_i b_j)$ has no prime factor outside $D$, so the forms have distinct simple roots at every prime not dividing $D$.

Let $Z=k^3$, and let $W$ be the squarefree product of the primes up to $Z$ and the prime divisors of $D$, counted once. From the small primes alone $\log D\ge k\pi(2k)\log 2>902k\log k$ by the cited lower bound, so $D>H_0$. Also

```math
\log D\le2k^2\log(2k)+2\binom k2\log H_0<1000 k^3\log k.
```

Here $93.28<\log k<93.30$, so $\log(DW)\le(2000k^3+3Z)\log k<e^{293}$, using $W\le DZ^Z$. Set

```math
X=SN/D,\quad V=\log X,\quad w=\varphi(W)/W .
```

Thus $.99\log N<V<\log N$, $\log V\ge e^{300}-1$, and $DW<V^{.001}$. The rational checks use an upper series tail for the needed log comparisons.

## The actual sample and prime arithmetic

At primes of $W$ outside $D$ there are more than $k$ residues, so choose a single $n_0\bmod W$ avoiding all roots. Sample

```math
n\equiv n_0\bmod W,\qquad aX<n\le(a+.01)X,\qquad N_0=.01X/W.
```

In coordinate $T_i$ this is a reduced progression of modulus $F_i=A_i W$ and $\varphi(F_i)=A_i\varphi(W)$. Its two real endpoints belong to $[X,2DX]$ by $A_i\ge2,\ 0<(u+h_i)/b_i<2D$. All values exceed $X>N/V^{.002}>\sqrt N$. The interval used for prime distribution has length $.01 A_i X$.

The [signed estimate](Signed.md) supplies a single $n$ and labels $i<j$ in distinct groups with both values prime. Put $d=t_{g_j}-t_{g_i}$. Then

```math
z=\frac{Dn+u+h_i}{\Delta}=\frac{b_i}{\Delta}T_i(n),\qquad
 z+1=\frac{Dn+u+h_j}{\Delta}=\frac{b_j}{\Delta}T_j(n)
```

are integers. As $|\Delta/S-d|<.0001$ and $u+h_j<.0001SN$, they satisfy (3) in [the theorem](Theorem.md). In particular $z+1<N$ for either option.

For either prime $p$ put $K=\lfloor N/p\rfloor<V^{.002}$. Then $K!\,K<p$ because $(V^{.002}+1)\log(V^{.002})<V/2$. Multiplying any exact sum through $N$ by $p$ and reducing after cancellation modulo $p$ gives $\sum 1/j=0\bmod p$ over selected multiples $jp$ with $j\le K<p$. A nonempty set of these gives a positive numerator at most $K!\,K$ after clearing by $K!$. This is impossible. The two prime values are distinct since they divide consecutive integers. Both sites are omitted through $N$. This proves the required transfer for one sample without making a joint assumption across different samples.
