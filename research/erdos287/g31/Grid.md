# An exact grid with protected neighbours

We prove ingredient 2 of [Precision](Precision.md) for the screen in [Positions](Positions.md). Vocabulary and parameters are as there. This is a modification of the [G23 square-root grid](../g23/defect/reserve.md). Doubling makes every switch even. The extra estimate is needed for each grid prime power separately. A global bound on damaged sites would not suffice.

## Many positions for a coarse adjustment

Use the even divisors of $Q$ in $(.40N,.42N]$, avoiding marks and their neighbours. Their total reciprocal mass $h$ satisfies

```math
h\longrightarrow \frac{1-\log2}{2}\log(.42/.40)
                              \in(0,.008).
```

In fact write the sites as $2r$. On any fixed proportional interval in $[1,M]$, divisibility of $r$ into $\operatorname{lcm}(1,\ldots,\lfloor\sqrt M\rfloor)$ fails first through a prime greater than $\sqrt M$ or a proper prime power above that bound. The first kind occurs at most once per integer as a prime factor above this cutoff. Its count on an interval of length $H'$ is $H'(\log2+o(1))+O(\pi(M))$ by summing prime reciprocals from $\sqrt M$ to $M$. For the second kind, sum $M/d^i$ over integers $d\ge2,\ i\ge2,\ d^i>\sqrt M,\ i\le\log_2 M$. Bounding each tail by its first term and an integral gives $O(M^{3/4}\log M)$ overall. Thus the first proportion applies on every such interval. Partial summation or subdivision gives the claimed mass after halving, with $o(N)$ exclusions costing $o(1)$. Here $M=\lfloor N/2\rfloor$.

## A finer reserve that cannot lose a grid prime

Work on the halved scale with $C=Q/2,\ H=64\log M$. For each highest power $q=p^{v_p(C)}$ at $p\le\sqrt M$ put $V=\sqrt{.5M/(qH)}$. Form blocks $d=quv$ using distinct primes $u<v$ in $(V,1.05V]$ other than $p$. In each block try the columns $r$ prime in $(H,1.5H]$, excluding $p$. The positions $x=dr$ divide $C$, are in $(.5M,.83M]$ and give actual slots $2x$ in $I$, disjoint from the bulk. Here $M^{.24}<V<1.05V<\sqrt M$ eventually and $V$ exceeds the largest column prime. Thus even the **unfiltered** blocks use only positions dividing $Q$, unmarked for large $N$.

Drop each column where $2x$ is adjacent to a mark. For each fixed $q,v,r$, vary $u$. By (9) with multiplier $2qvr$, only $o(V/\log V)$ primes are lost to ordinary marks. A first power outside $Q$ for a base in $S$ costs $O(1+V/\sqrt M)$ integers per sign by solving a linear congruence, and $|S|\le N^{.01}$. Thus the losses are $o(1)$ as a fraction **for each $q$**, after summing over $v,r$. We may count losses among all ordered pairs and compare with the number with $u<v$, at most doubling this fraction.

Drop blocks losing more than a tenth of their columns. For each $q$ at least $\gg\sqrt M/(\log M)^3$ blocks remain by prime counting and $V^2\ge\sqrt M/(2H)$. Fix $\lceil M^{.4}\rceil$ of them per $q$, keeping the surviving columns. Any two retained blocks have at least $(.8-o(1))$ times the original number of column primes in common, so the product of the common primes exceeds $M$ by the prime number theorem. This common product will identify an integer close to a frequency.

Let $C_0$ be the union of the retained $x$ on the halved scale. A given position has at most $O((\log M)^2)$ labels, since its prime divisors identify the choices of $p$ and $r$, which determine $q$ and the remaining factor pair. We have

```math
M^{.88}\le |C_0|\le M^{.905},\qquad
            w_0=\sum_{x\in C_0}1/x=o(1).
```

Indeed the number of $q$'s is $\asymp\sqrt M/\log M$, there are $O(\log M)$ columns per block, and at least one survives in each. In particular $w_0\gg M^{-.12}$.

## Checking grid coverage after these deletions

For each target $s$ in $[w_0/3,2w_0/3]$ with $Cs$ integral use independent Bernoulli bits of common mean $\rho=s/w_0$ on the **distinct sites** of $C_0$. The mean mass is $s$. By finite Fourier inversion the probability of hitting it modulo one is

```math
C^{-1}\sum_{-C/2<z\le C/2}\operatorname{Re}
                         \prod_{x\in C_0}f(z/x),\qquad
      f(t)=\mathbb E e^{2\pi i t(\xi-\rho)}
```

with integer frequencies $z$ and a Bernoulli variable $\xi$. Since the whole mass is less than one, matching modulo one is equality. Squaring gives $|f(t)|\le e^{-\|t\|^2}$, with distance to the nearest integer.

* At zero the contribution before division is one. For $|z|\le M^{.6}$, each real part is at least $1/2$ eventually. The imaginary part is $O(|z/x|^3)$ by centering and Taylor's formula. The sum of absolute arguments is $O(M^{.905-1.2})=o(1)$, so all these products have positive real part.
* For $M^{.6}<|z|\le .18M$, every distance exceeds $M^{-.4}$ and is below .36. The sum of absolute values here is $O(M e^{-M^{.08}})$.
* For larger $|z|$ put $V_0=M/(4H)$. Call a site bad if it has no multiple in the open interval of length $V_0$ centred at $z$. A power $q$ is good if it has a retained block with no bad site. In such a block all the multiples are the same integer because all are divisible by $d>V_0$. Those integers agree between good blocks by divisibility by the common column product. Hence the interval contains a multiple of the product $D_0$ of good powers, taking $D_0=1$ if there are none. At least one power fails, since the distance of this centred $z$ from $C\mathbb Z$ exceeds $.18M$.

If $s'\ge1$ powers fail, at least $\gg s'M^{.4}/(\log M)^2$ different sites are bad, by the multiplicity estimate. At each, $\|z/x\|\ge1/(8H)$. The product is therefore at most $M^{-10s'}$ eventually. For a fixed set of failures the number of possible $z$ is at most $(V_0+1)C/D_0\le2M^{1+s'}$, counting the integer displacement and the multiple modulo $C$. Fewer than $M^{s'}$ choices of the failed powers give a total $o(1)$. Fourier inversion is positive. This proves the interval on the halved scale.

Return to the actual sites $2C_0=\{2x:x\in C_0\}$, of mass $w=w_0/2$. The terminal guarantee is now $[w/3,2w/3]$ on the $1/Q$ grid, with $w=o(1)$ and $Nw\to\infty$. For any point of that grid in $[.4h,.6h]$, subtract terms of the bulk in any order until the remainder first becomes at most $2w/3$. This is possible because the full bulk has mass $h$. Since each term is at most $7/N<w/3$, the remainder is at least $w/3$, still on the grid. Apply the terminal guarantee. All used sites are even and avoid the marks and their neighbours, as required.
