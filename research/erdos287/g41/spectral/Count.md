# A count at the actual spectral level

The two integers in the determinant are factors of the level. Preserve both of them when estimating the column containing that determinant. This section is a divisor count. [Application](Transfer.md) gives its intended use in the sum with prime and auxiliary divisibility tests.

## Finite statement

Use real lengths $A,J,Q,F,B\ge1$, $J\le A$, and integers $q,q'\in[Q,2Q]$, $0<|t|,|t'|\le 2F$. Fix a nonzero integer $\alpha$ and an integer $b\in[B,2B]$. Signs below may be included in $t,t'$. Sum over integers $a,a'\in[A,2A]$ prime to $q q'$, with $g=(a,a')\le A/J$. Put $c=aa'b$ and $a_1=a,a_2=a'$. For a unit $z\bmod c$ write $z^*$ for its inverse. Count all choices of

```math
z,\ i\bmod q,\ i'\bmod q',\ r_1,r_2,s_1,s_2\in\mathbb Z
```

such that

```math
\begin{split}
 r_l&\equiv q\alpha t z+i c\bmod q a_l b,\\
 s_l&\equiv q'\alpha t' z^*+i' c\bmod q'a_l b \qquad(l=1,2).
\end{split}                                                        \tag{1}
```

For arbitrary $D\ge1,\ R\ge1$ require

```math
\max_l(|r_l|,|s_l|)\le DBQ(A/J)R,\qquad
\max(|r_1-r_2|,|s_1-s_2|)\le DBQ(A/J).
```

Assume $4QF|\alpha|<AB$, so all four representatives are nonzero. Let $\mathcal D$ bound the divisor counts of all nonzero integers of magnitude at most
$100(D B Q A R F|\alpha|)^2$. With $m=A/J$, the count, including the sum on $a,a'$, is at most

```math
10^7(1+\log(2A))\mathcal D^4 D^4|\alpha| F(q,b)
 \left[BQ^2 m^4 R^2+A m^2+A^2\right].                         \tag{2}
```

Here $F(q,b)$ means the length $F$ times $\gcd(q,b)$. No coprimality of $a,a'$, of the two auxiliary moduli, or of $t$ with the level is assumed.

## Proof

Write $E=qq'\alpha^2 tt'$. From (1),

```math
a_l b\mid r_ls_l-E,\qquad
 qbg\mid r_1-r_2,\qquad q'bg\mid s_1-s_2.                       \tag{3}
```

These second and third conditions use the *same* rotation on the two terms of each determinant. For fixed factors and representatives, $q\alpha t z$ is known modulo $[ab,a'b]=c/g$, if compatible. Thus there are at most $g(q\alpha t,c/g)\le2g|\alpha|F(q,b)$ possibilities for $z\bmod c$. Its value determines $i,i'$, since $c/(a b)=a'$ is prime to both auxiliary moduli. These counts include nonunit values in the upper bound only. The inverse in (1) is always evaluated on units.

First suppose both products differ from $E$. The first product is nonzero, congruent to $E\bmod b$, and has absolute value at most $(DBQ m R)^2$. There are at most $6\mathcal D D^2 BQ^2m^2 R^2$ ordered signed pairs with this property, by counting product values and then divisors. Use $g\in[G,2G)$, $G$ a power of two at most $m$. Even before fixing $g$, the offsets

```math
(r_2-r_1)/(qb),\quad (s_2-s_1)/(q'b)
```

are integers of absolute value at most $Dm$. To use the stronger bound $O(D^2m^2/G^2)$ one must know $g$ first. Indeed $a$ already divides the nonzero $r_1s_1-E$, so choose it in at most $\mathcal D$ ways, then its divisor $g$ in at most $\mathcal D$ ways. The two offsets now have at most $9D^2m^2/G^2$ choices together. Finally $a'$ divides the nonzero $r_2s_2-E$ and costs at most $\mathcal D$ choices. Include the bound on $z$ and sum over $G$. This proves the first term. Counting the $a$'s individually is essential here.

If just one product equals $E$, take its at most $2\mathcal D$ signed factorizations first. Either order of the two coordinates is possible. For a fixed value of $g$, the offsets give at most $9D^2m^2/g^2$ choices, the factor at the other coordinate is a divisor of the nonzero difference, and the free factor is a multiple of $g$, with at most $2A/g$ choices. Multiplication by the bound on $z$ and $\sum_{g\ge1}g^{-2}<2$ give the middle term. If both products equal $E$, use their two factorizations and

```math
\sum_{a,a'\le2A}(a,a')\le\sum_{j\le2A}j\lfloor2A/j\rfloor^2
 \le4A^2(1+\log(2A)).
```

This proves (2), including the cases of zero offsets and repeated factors.

For a multiplicative range of auxiliary moduli one may sum the extra factor by
$\sum_{Q\le q\le2Q}(q,b)\le2Q\tau(b)$, by counting divisors first. Thus this gcd need not be replaced by $Q$.
