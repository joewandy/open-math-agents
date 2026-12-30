# D · What happens at the edge of a prescription?

The [return theorem](Return.md) includes both exterior neighbours in the prescribed pattern. Two checks explain the cost of making them explicit. All interval comparisons and modular enumerations below have a [reproducible exact check](challenge.py) and [record](checked.txt). The large existence arguments use the paper theorem. [The Lean proof](../proof/G28Boundary.lean) verifies both separate modular witnesses in the second construction and proves that every real unit sum in its stated interval omits at least one of the two required inner neighbours. [The fresh import](../proof/G28Audit.lean) checks that this prevents simultaneous coverage.

## One forced omission can face a second one

Use $p=6632231,\ t=p^{750},\ q=16t+1$. The [integer checker](challenge.py) includes the first G27 primality certificate and the top-row test. It checks that the order of 2 raised to the power 16 modulo each prime divisor of $q$ is $t$, forcing every such divisor above the square root of $q$. Set

$$
       D=2^{5600}3^{3500}5^{2350},\quad
       a=\lfloor61t/(2D)\rfloor,\quad N=aD,\quad m=N/4 .
$$

We have $2^{17000}\le N,\ 30t<N<31t,\ m<16t<q<N<2q$. Both ends divide the least common multiple $Q$ through $\lfloor\sqrt N\rfloor$, because $a\max(2^{5600},3^{3500},5^{2350})<\sqrt N$. The logarithmic span is $\log 4$.

The only multiple of $q$ is $q$, so omission there is compulsory. With just this prescription and the endpoints the tests in [Return](Return.md) pass, using empty masks. However covering the pair $16t,q$ requires $16t$. Among the 369 unrestricted masks on $1,\ldots,30$, 75 select 16. **None** has all its sites at least $m$ while selecting 16. This is an example at the same endpoints where the prescribed row is feasible at exact mass, but its touching pair cannot be protected.

## A family where separate boundary checks give the wrong answer

Let $p=1129,\ e$ a positive multiple of six, $u=p^{e/2},\ t=u^2$, and

$$
       N=(3u+1)(6u+3)=18t+15u+3,\qquad m=N/3 .
$$

Assume $N\ge2^{17000}$. At the fixed endpoints $m,N$ require **both** zeros
$8t-1,\ 18t-1$.
There is an exact sum respecting both zeros and covering both edges at the first zero. There is another exact sum respecting the very same zeros and covering both edges at the second. No exact sum can do both jobs together.

Indeed $6t<m<7t<18t<N<19t$ and $N<pt$. Thus the row at $t$ consists of the cofactors 7 through 18. Clearing denominators and testing all $2^{12}$ subsets gives the empty mask and exactly

$$
 \{7,9,10,11,13,16\},\
 \{8,9,11,13,14,15,16,17\},\
 \{9,10,11,12,15,16,17,18\}.
$$

The second and third nonempty masks select 8 and 18 respectively. No mask selects both. Covering the four edges would require both.

For the converse first check the other neighbours. Since $u\equiv1\bmod 8,9$, the endpoints divide $Q$. In detail, $3u+1$ and $2u+1$ are coprime and at most $\sqrt N$, and the additional factor 3 in $N$ gives precisely a factor 9 there. Also

$$
       jt-2=2(ru-1)(ru+1),\qquad (j,r)=(8,2),(18,3).
$$

The two factors in parentheses have coprime odd parts and both are at most $\sqrt N$. The total powers of 2 are $2,16$ respectively. Thus **both** exterior neighbours divide $Q$, so require both of them selected in each construction.

Choose one of the two serving masks at $t$. At the same base there can be many **lower short powers**. Extend down through every $d=p^i>\sqrt N$ below $t$. Writing $k=\lfloor N/d\rfloor\ge18p$, the $p$ consecutive indices $k-p,\ldots,k-1$ are inside $[m/d,N/d]$. At each level one unit cofactor supplies any required nonzero inverse residue. If zero is needed choose none. This kills the digit left by the higher terms, since multiplying their sum by $d$ is integral at $p$. None of these multiples meets the two fixed zeros, the two exterior neighbours or the endpoints, all coprime to $p$ (for the endpoints reduce their factors modulo $p$). The other prime bases above the square root are disjoint. Leave the other short rows empty.

These choices give a whole compatible mask at the smallest specified power of the base, including its higher levels. Specify the zeros and exterior neighbours as four individual sites, and use the prescribed short rows with $\log(N/m)=\log3$. The tests of [Return](Return.md) pass. The exact sum it gives therefore retains both zeros and both outside ones as well as the chosen serving mask. This proves the positive directions, for the *same* $m,N$ in each case.

The checks at $e=1680$ and $1728$ lie respectively in G27's first remaining interval and the tested part of its second one. The two demands concern marked **sites**. In the first example the marked object is a whole row. Neither example asserts impossibility of an arbitrary local rule with additional information.
