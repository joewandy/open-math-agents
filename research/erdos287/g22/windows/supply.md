# A 63-point prime estimate with freely chosen distances

Throughout, logs without a subscript are natural. We prove the supply statement used in [the main result](README.md). The construction works for every prescribed point set in the stated range. It allows the point set to depend on a putative collection of failing maxima.

## Statement

Fix a real $U$ with $\ell=\log\log U\ge10^{14}$. Put
$$
L=\log U,\quad D=L^{1/20000000},\quad S=L^{1/6000000}.
$$
For an integer $B$ and natural number $z$, write $E(B,z)$ if there are primes $p\mid z$ and $q\mid z+1$ and a positive integer $R$ for which
$$
B<Rp,\quad B<Rq,\qquad R^2 R!<B .
$$

**Supply.** Let $T$ be any finite set of at least 63 real points whose positive distances are all in $[1,64D]$. There is a positive distance $d$ between two points of $T$ and a natural number $z$ such that
$$
0.9999U\le dz,\quad d(z+1)\le1.0003U,\quad
E(B,z)\quad\text{for every integer }U/D\le B\le U.                 \tag{1}
$$
Only one distance must work. No distributional assertion about which pair succeeds is used.

The external input is [Wankang Chen, aiXiv 2612.03514v2, Proposition 4.7](https://aixiv.online/html/2612.03514v2), an unconditional sieve result stated in a preprint. See [the source review](sieve.md) for its precise hypotheses, analytic details and an independent evaluation of its finite certificate. We give all geometric and size estimates here. In particular the use of Proposition 4.7 requires no new estimate for primes in progressions or correlations of primes.

## 1. Place the points on integer progressions

Pick any 63 of the points, sort them and subtract the first. Denote the resulting coordinates by $0=x_0<\cdots<x_{62}\le64D$. Choose an integer $h_i$ in each interval
$$
[Sx_i,Sx_i+10^{-6}S].
$$
All the resulting choices are increasing and lie in $[0,H]$, where $H=65DS$.

Set $P=2^{21}$. For every prime $p\le63$, put $n_p=\lceil63/(p-1)\rceil$. On writing $i=(p-1)t+r$ with $0\le r<p-1$, prescribe
$$
h_i\equiv(r+1)p^t\pmod {p^{n_p}}.
$$
Two entries with distinct valuations have difference of valuation the smaller one. Two different entries of equal valuation have different unit parts modulo $p$, with the same conclusion. In particular the difference has valuation less than $n_p$ and its $p$-part divides both entries. At primes $63<p\le P$ prescribe $h_i\equiv i\pmod p$, so no difference is divisible by any of them.

Let $C$ be the product of all these pairwise coprime moduli. To bound the primorial through $2^j$, note that the primes in $(2^{i-1},2^i]$ divide the central binomial coefficient at $2^i$, whose logarithm is at most $2^i\log2$. Summing gives a bound of $2^{j+1}\log 2$ on the logarithm of the primorial. Thus
$$
\log C\le2P\log 2+63^2\log63<3\,000\,000.
$$
By the Chinese remainder theorem we get one progression of step $C$ per coordinate. Each interval has at least $m=S/(2\cdot10^6 C)$ members of its progression, since its length divided by $C$ exceeds 2. Useful bounds are
$$
\log m\ge \ell/10^7,\quad
\log H\le(1/20000000+1/6000000)\ell+5,\quad
\log(H/m^2)\le-\ell/20000000.
$$
These follow by substituting $\log m\ge\ell/6000000-3\,000\,016$ and $\ell\ge10^{14}$.

## 2. Control all common prime divisors of differences

Independently choose each $h_i$ uniformly from its allowed integers. Consider two distinct edges, each an unordered pair of indices. For $p>P$ the probability that both differences are divisible by $p$ is at most $(1/p+1/m)^2$. Indeed each edge has an endpoint absent from the other edge. Condition on every position except one such endpoint per edge. Each remaining variable must take one residue modulo $p$, and its progression has step coprime to $p$. This reasoning also covers the case in which the two edges share a vertex.

There are 1,953 edges and 1,906,128 unordered pairs of different edges. Sum over integers $P<j\le H$ as an upper bound for the sum over primes. The union bound for any collision is
$$
1\,906\,128\left(\frac1P+\frac{2(1+\log H)}m+\frac H{m^2}\right)<0.92 .
$$
The second and third terms inside parentheses are each below $10^{-15}$ by the preceding bounds. No nonzero difference is larger than $H$. Thus we can and do fix a choice with each prime above $P$ occurring on at most one edge.

## 3. Translate all differences into divisors

Choose a positive integer $u$ divisible by $C$. Also for every prime $p>P$ occurring on an edge $i<j$ prescribe
$$
u\equiv-h_i\pmod{p^{v_p(h_j-h_i)}}.
$$
Each such prime has just one assignment. The Chinese remainder theorem gives a positive representative at most $CH^{1953}$, since the product of these extra prime powers divides the product of all differences. Write $c_i=u+h_i$. For each $i<j$, its positive difference $\Delta=c_j-c_i$ divides both $c_i$ and $c_j$ by the small and large prime constructions. We also have
$$
c_i\le2CH^{1953},\qquad K=\operatorname{lcm}_i c_i,\qquad
\log K\le63(\log2+\log C+1953\log H)<0.027\ell .                 \tag{2}
$$
The last coefficient after division by $\ell$ is at most $1333017307629/50000000000000$. For the distance $d=x_j-x_i$,
$$
|\Delta/S-d|\le10^{-6},\qquad
0.999999 S d\le\Delta\le1.000001 S d.                           \tag{3}
$$
This is where the minimum distance of one is used.

## 4. Verify the actual sieve window

Apply Proposition 4.7 at the real scale
$$
X=SU/K,\quad V=\log X,\quad H_0=\prod_{p\le10^{12}}p,\quad
W=\operatorname{lcm}(\operatorname{rad}K,H_0),\quad N_0=8(\operatorname{rad}K)H_0.
$$
Here $\operatorname{rad}K$ is the product of distinct prime divisors of $K$. By (2),
$V=L+\log S-\log K\ge L/2$, so $\log V>\ell-1\ge10^{12}$.
The dyadic bound above at $2^{40}$ gives $\log H_0<2\cdot10^{12}$. Therefore
$$
\log\max(8K,KW,W^2,N_0)
\le2\log K+4\cdot10^{12}+\log8
<0.095\ell<0.1\log V .
$$
These are both inequalities of Chen's (4.5). The tuple is positive and strictly increasing and has every required divisibility. The proposition consequently gives an integer $X<n\le1.0001X$ with
$$
p=(K/c_i)n+1,\qquad q=(K/c_j)n+1
$$
both prime for some $i<j$.

## 5. Locate the two multiples and bound the row lengths

Put $\Delta=c_j-c_i$, $d=x_j-x_i$ and
$$
z=(c_i/\Delta)p=(Kn+c_i)/\Delta,\qquad
z+1=(c_j/\Delta)q=(Kn+c_j)/\Delta .
$$
As $K/(SU)=1/X<10^{-6}$ and $c_j\le K$, (3) gives
$$
dz>\frac{U}{1.000001}>0.9999U,\qquad
d(z+1)\le\frac{1.0001+0.000001}{0.999999}U<1.0003U .
$$
Use $R=K$ in (1). Both $Kp$ and $Kq$ exceed $Kn>SU\ge U$. Also
$$
\log(K^2K!)\le4K\log(2K)<e^{0.027\ell}\ell<L/2<\log(U/D).
$$
For the middle steps use $4(1+0.027\ell)<\ell$ and
$e^{0.973\ell}>(0.9\ell)^2/2>2\ell$. Thus the same pair of primes suffices for every integer $B$ in the window, proving (1).

The rational bounds and valuation cases can be replayed in costs.py. In Lean, TwoPrimes.lean proves the passage from the placed tuple and prime estimate to Supply. For its predicate $C(K)$ take the two inequalities (4.5) with $X=SU/K$. The placements and analytic theorem used in that interface are paper inputs. The Lean names for the real points may retain the original, untranslated values since only their differences occur.
