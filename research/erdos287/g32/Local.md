# Screening the original certificate

Keep $K,L,\ell,X,V$ as in [Graph](Graph.md). A fractional cover by cliques can prove an upper bound by adding the inequalities "at most one". Each triangle also yields a positive semidefinite certificate at cost one on its three vertices. At this scale the triangle approach fails an arithmetic test. Here is the check used to stop that route.

**Fewer than $.001|V|$ vertices are in triangles.** Orient a triangle on $h,k,l$ and take witnesses

```math
ah-bk=\sigma,\qquad ch-dl=\tau,\qquad ek-fl=\nu,\qquad
 \sigma,\tau,\nu\in\{-1,1\}.
```

All six multipliers are between 1 and $K$. Substitution gives
$(ead-fcb)h=\nu bd+ed\sigma-fb\tau$.
Since $h>X>3K^2$, both sides vanish. Write $a=gu,c=gv,\ (u,v)=1$. Then $t=|u\tau-v\sigma|>0$ and $e/b=v/t,\ f/d=u/t$. In particular $t\mid b,d$. For fixed data $h$ lies in at most one class modulo $m=[b,d]$, since $a,b$ and $c,d$ are coprime pairs. In that class $h,k,l$ are integral affine functions of the class parameter, excluding three distinct residues at each prime $q>10K^2$. Indeed in the $h$ coordinate these zeros are $0,\sigma/a,\tau/c$, all distinct modulo such $q$.

The number per class is at most $10^{18} X\ell^3/(m L^3)$. Here are details to make this uniform. Use only primes $10K^2<q\le M^{1/1000}<y$, $y=M^{1/5}$, and squarefree products through $R=M^{.01}$. The quadratic majorant with densities $3/q$ gives

```math
\frac{X}{mG}+R^6,\qquad G=\sum_{s\le R}\prod_{q\mid s}\frac3{q-3}
```

on these products, including 1. To check it, majorize the indicator by the square of the divisor sum with coefficient 1 at 1, testing divisibility of $hkl$. Set $g(s)=\prod_{q\mid s}3/q,\ b(s)=\prod_{q\mid s}3/(q-3)$. The main quadratic form is $\sum_r b(r)^{-1}(\sum_{r\mid s}\lambda_s g(s))^2$, by expanding $1/g((s,s'))$. Set the inner sums to $\mu(r)b(r)/G$ by inversion. Then $\lambda_1=1,\ |\lambda_s|\le1/g(s)$, and the rounding cost is at most $(\sum_{s\le R}|\lambda_s|3^{\omega(s)})^2\le R^6$. This is the three-root version of G22's two-root estimate.

Under the normalized unrestricted product the mean of $\log s$ is at most $6L/1000$ by $\sum_{q\le x}\log(q)/q\le2\log x$ from counting multiples in $\lfloor x\rfloor!$. Thus at least .4 of the weight remains. Since $1-3/q\le(1-1/q)^3$, the harmonic series and the upper Mertens bound of Rosser–Schoenfeld at $10K^2$ give $G\ge .4(L/(1000\cdot3\log(10K^2)))^3$. This gives the claimed loose bound including the rounding, since $m\le K^2,\ K<L^2,\ \log(10K^2)<5\ell$.

For fixed $t$, sum $1/[b,d]$ over multiples of $t$ up to $K$. Extract $t$, then the gcd of the two remaining factors. This gives at most $(1+\log K)^3/t$. At each $s=\max(u,v)$, sum $1/t$ over $(u,v)$ by the two possible positions of $s$. The remaining denominators are positive sums or nonzero absolute differences, giving at most $4(1+\log K)$. There are at most $K/s$ choices of $g$. Thus even counting all eight sign triples the number of ordered triangles is at most

```math
32\cdot10^{18} X\ell^3 K(1+\log K)^5/L^3
 <10^{-3}|V|
```

using $K\le L\ell,\ 1+\log K\le3\ell,\ L=e^\ell,\ \ell\ge e^{300}$ and [the prime lower bound](Graph.md). Every participating vertex occurs first in an ordered triangle.

Consequently even fractional clique covers cost at least $.999|V|/2$, since any clique touching a vertex outside those triangles has size at most two. This kills the one-third clique benchmark. To compare also with the prime threshold, Buchstab's function is at least $1/2$ for $t\ge1$ by its initial values and the integral recurrence. The same Fan calculation gives $|V|\ge2.499X/L$, while Rosser–Schoenfeld gives $|P|<1.001X/L$ by subtracting the lower estimate at $X$. Thus the cost exceeds even $|P|$.

A regular bipartite graph already defeats a degree-only upper bound of this size. The calculation does not prohibit a global signed certificate, prove the true independence number large, or settle the expansion question. The missing global estimate in G22 does not follow from this control. Stop the original route and test the merged construction.
