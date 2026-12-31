# The fixed maximum and the arithmetic sample

The proposed conclusion is that for every

```math
k=2^{2402},\quad J=2403,\qquad
 M\ge 2^{2^{10000J k^2}},
```

there are two consecutive sites above $.332M$ and at most $M$ omitted by **every** exact sum of distinct reciprocals through $M$. The integer $M$ is fixed before finding the sites. This is a paper argument whose verification status is given separately. The Lean certificate proves the implication from a finite sample with stated bounds. It does not construct the sample of primes.

## What suffices

Use a finite set of arguments $n$, $k$ tests divided equally among four groups, and a nonnegative weight $\omega_n$ independent of the label tested. Let $C_g$ count hits in group $g$ at $n$, and $C=\sum C_g$. It suffices to have $T\ge15$ with

```math
\sum\omega_n\le1.001,\quad
 \sum\omega_n C\ge.999T,\quad
 \sum\omega_n\sum_g C_g^2\le 1.001T+.930 T^2.                       \tag{1}
```

Indeed $C^2\ge2TC-T^2$. Hence the weighted count of ordered cross-group hits is at least
$.067T^2-1.001T\ge.06$. Only one nonzero contribution is needed. This removes the fourth moment, the union of progressions and the thinning of prime identities in the many-pair question. It changes none of the coefficient support for the remaining estimates.

## Choose the forms

Use natural logarithms. Put $B=\log M$, $R=k^k,\ \eta=1/R,\ S_0=k^{900k},\ S=kRS_0,\ U=4S<k^{902k}$. Before any choice of positions, [the character argument](Characters.md) reserves at most one prime $p_*>2k$, at most $\exp(B^{.4})$. An instruction to exclude this prime is void when there is no exception.

Index by $1\le i\le k$, with group $g_i=0,1,2,3$ and index $0\le l_i<k/4$ within the group. In each integer interval

```math
[g_i S+l_i S_0,\ g_i S+l_i S_0+ S_0/100]
```

choose $h_i$ as follows. For each prime $p\le 2k$ write $i-1=(p-1)b_{ip}+r_{ip}$, $0\le r_{ip}<p-1$, and impose
$h_i\equiv(1+r_{ip})p^{b_{ip}}\bmod p^{\lceil k/(p-1)\rceil}$.
This gives the stated valuation, and every difference has the lesser of the two valuations even if they are equal. The product of these moduli has log below $8k\log k$ by the factorial bound on $\sum_{p\le 2k}\log p/p$. Each interval has at least $k^{891k}$ candidates.

For $2k<p\le k^5$ and the reserved prime require distinct residues. Given other positions there are at most $k-1$ forbidden classes per prime, with total forbidden fractions below $10k$ by partial summation using $\pi(t)\le2t/\log t$ here. The product of allowed fractions $a$ is at least $\exp(-20k)$. For an extra specified residue at $P>k^5$ outside these primes, or $P=1$ without it, a progression of $H$ candidates retains

```math
aH/P\ \pm\ \big(2^{-60k}H/P+k^{420k}\big).
```

Use the inclusion-exclusion bounds at $60k-1,60k$. The next elementary symmetric term is at most $(10k)^{60k}/(60k)!<2^{-60k}$, with fewer than $(2+k^6)^{60k}$ CRT roundings. This works sequentially for existence. Under uniform sampling of satisfying tuples it also applies conditionally on every other coordinate. Thus the probability of a specified extra class is at most $2/P+k^{-460k}$. For two distinct edges, condition first at a vertex unique to one of them. The second edge condition is then measurable on the other coordinates and has the same marginal bound. The probability of a prime dividing two differences is at most

```math
(k^4/8)(8/k^5+2U k^{-920k})<1
```

for the remaining primes. Fix a tuple with none. Every difference has a prime factor above $k^5$, since its size exceeds $S_0/2$ and its small part divides the initial product.

Take $D$ to be the product of $p^k$ over $p\le2k$ and $p^{a+1}$ for each remaining prime with $p^a$ exactly dividing an edge. At vertex $i$ take $c_i$ to be the product of its small powers $p^{b_{ip}}$ and the large powers $p^a$ on incident edges. By CRT choose $1\le u\le D$ equal to 0 on the small prime powers of $D$ and to $-h_i$ modulo $p^a$ at a large edge, avoiding the two negatives modulo $p^{a+1}$. Then

```math
c_i T_i(n)=Dn+u+h_i,\qquad T_i(n)=A_i n+b_i,\quad A_i=D/c_i .
```

Every prime of $D$ divides every slope and no intercept. Every difference divides both incident $c_i$ strictly because of the other edges. In the coordinate $T_i$ the other roots are
$(h_i-h_j)/c_i$, all distinct, nonzero and of absolute value below 1. Every prime in a numerator, denominator or pair determinant divides $D$. In particular at other primes all roots are distinct units.

## One progression

The bounds $\log D\ge k\vartheta(2k)>k^2$ (Rosser–Schoenfeld, Theorem 4), $D< k^{1000k^3}$ and $c_i\le k^{8k}U^{k-1}<k^{1000 k^2}$ follow by counting all edges or just the incident edges. Put

```math
X=SM/D,\quad V=\log X,\quad Z=2^{k^{3/2}},\quad
 W=\prod_{p\le Z,\ p\ne p_*}p,\quad W'=\operatorname{lcm}(W,p_*).
```

In the absence of a reservation $W'=W$. Write $w=\varphi(W)/W,\ w'=\varphi(W')/W'$. Every prime of $D$ divides $W$. Choose one class $n_0\bmod W$ avoiding all the roots. At primes outside $D$ there are more than $k$ available residues before exclusions. Use

```math
(1-4\eta)X<n\le(1-3\eta)X,\quad n\equiv n_0\bmod W,\quad
        N_0=\eta X/W.
```

Count a hit when $T_i(n)$ is prime. For $m=T_i(n)$, the fixed class is $a_0=A_i n_0+b_i\bmod F$, $F=A_i W$, reduced with $\varphi(F)=A_i\varphi(W)$. Both real endpoints $x=A_i(1-c\eta)X+b_i,\ c=4,3$ are between $X$ and $2DX$, since $A_i\ge2$ and $b_i\le2D$. For $v=\log x$

```math
.99B<V\le v\le 1.01B,\quad V>2^{9000J k^2},\quad
 \log F\le\log D+ Z\log Z <2^{k^{1.6}},\quad c_i<V^{1/8}.
```

For example $\log B\ge10000J k^2\log2-1$, and $\log c_i<1000J k^2\log2$. Also $D>8S,\ R<V,\ R(u+h_i)<SM$.

## Return to a single list

For hit labels from increasing groups put $\Delta=h_j-h_i$, $z=(Dn+u+h_i)/\Delta$. Both $z,z+1$ are integers divisible by the corresponding hit primes, since $\Delta$ divides both $c_i,c_j$. We have

```math
(1-\eta)S\le\Delta\le(3+\eta)S,\qquad
 .332M<(1-4\eta)M/(3+\eta)<z<z+1\le M.
```

Every hit prime $p>M/c_i$ exceeds $\sqrt M$ and $d=\lfloor M/p\rfloor<V^{1/8}$ gives $d!\,d<p$. If an exact list selected a multiple, multiply its identity by $p$ and reduce at $p$. The sum of inverses of the selected cofactors must vanish. Multiplication by $d!$ makes that sum a strictly positive integer below $p$. Thus neither site is selected.

For $M=10\cdot3181^r,\ r\ge1$, the initial packet $\{2,3,7,45,840\}$, packets $3181^i\{1,4,84\}$ for $1\le i<r$, and $3181^r\{3,4,5,7,8,9,10\}$ telescope to mass one. The unscaled numerators over 2520 are $2519,3180,3181$. In any exact list containing this maximum, reduction after multiplication by $3181^r$ forces a positive multiple of 3181 among the selected numerators $2520/j$ at the highest row. Even taking all of $4,\ldots,10$ gives just 2761. There is a term at most $.3M$, below the missing pair, and the selected endpoint is above it. This proves a successive gap of at least three. The assigned exponent $r=2^{2^{8200}}$ clears the cutoff since $10000J k^2 < 2^{4830}<2^{8200}$. This last comparison uses $3181>2$.
