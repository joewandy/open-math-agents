# A different estimate for the determinant column

Working paper. The objective is to avoid paying the entire exceptional-spectrum factor on the second column in [G39, marked distribution](../../g39/marks/Distribution.md#averaged-spectral-payment). I use the trace formula and spectral estimates specified below as inputs. The calculation applies to the actual difference of two frequencies with a prescribed auxiliary divisor. An arbitrary array with the same support need not have the property used here.

## The required arithmetic structure

Use the one-inner-factor separation of [G39, (13)–(14)](../../g39/OffDiagonal.md). Use $A$ for the length previously called $A_1$, and $H$ for the full first Poisson length. Put $K=N/S$ as there, $Q=x^\theta$, and fix the small common divisor $\Delta$. Before the second Cauchy inequality split $0<|t|\le K$ into signed dyadic windows of scale $F\le K$, and the first Poisson frequency into smooth signed windows of scale $J\le H$. Throughout this note the stated lengths permit the small endpoint enlargements described at the end. In a bound with explicit powers use the actual lengths, including for a window below the nominal maximum. The exponents without subscript denote nominal logarithmic lengths, in base $x$.

Write $\alpha=\mathfrak a\ne0$ for the fixed small numerator of the main congruence. At determinant zero keep the [old bound](../../g39/OffDiagonal.md#project-only-after-cauchy). At nonzero determinant put

```math
l=\Delta a a',\quad \delta=h a'-h'a,\quad n=\alpha t\delta,\qquad
 a,a'\asymp A,\quad h,h'\asymp J,\quad q\asymp Q,\quad q\mid\delta,\quad (aa',q)=1.     \tag{4}
```

The level $l$ will be kept *equal* to this product. The coefficient $B_{l,n}$ is a sum over these representations. After separating the transform on the first Poisson frequency, the weight on each term is a bounded coefficient depending on $a,a',t,q$, times smooth functions of $h/J,h'/J$. Indeed the other slot separations are independent of $h$. The outer additive phase cancels on forming the norm with the frozen class $j=h\bar a\bmod q$. The sum on $j$ is exactly the displayed divisibility restriction. This uses (13) with all $j$, before opening. No twist depending on $j$ is retained. All the other restrictions on $a,a'$ may be imposed, including truncation and colors. No assumption of uniform distribution of auxiliary targets is made.

Dyadically separate $|n|\asymp T$ smoothly and keep either sign. Put $U=\Delta A^2$, and $R=\max(1,|\alpha|F A J/T)$. In nonempty windows $T\le 16|\alpha|F A J$. For this note $B$ without subscripts is a length of complementary factors in a trace formula, unrelated to the largest denominator.

## Norm and the large common divisor

The ordinary squared norm of (4) is bounded up to small factors by $F A^2J^2$. In the range $(a,a')>A/J$ it is bounded by $F A^2 J^2(J/A)$. For each entry use Cauchy on the factorizations of $l/\Delta$, signed divisors $t$ and $q\mid\delta$. For fixed $a,a',t,q,n$ there are at most $1+4J(a,a')/A$ solutions on the line. In summing the bound, count first representations and pay the divisor bound once more for $q$. The number of pairs with gcd beyond $A/J$ is at most $16A J$, and the sum of all gcds at most $4A^2(1+\log(2A))$. This proves both bounds. Use the old estimate (22) on the large gcd range with this reduced norm.

## Exceptional forms at the second cusp

On the remaining range $g=(a,a')\le A/J$ let $B^*_{l,n}$ include the smooth window, and allow a log twist $(|n|/T)^{iv}$. Separate each factorization $l=\Delta a a'$ **inside the nonnegative spectral sum** by Cauchy at a cost of at most $\tau(l)$. In particular the same $a,a'$ occur on the two sides of the next trace formula. Use the normalization of [Pascadi v2, Lemma B](https://arxiv.org/pdf/2404.04239v2#page=13) at level $l$, with $r=l,s=1$. The complete sum $S(m,n\bar l;c_0)$ for $(c_0,l)=1$ equals $S(m\bar l,n;c_0)$ by a unit substitution. In these scaling matrices it is the mixed cusp sum at modulus $c_0\sqrt l$, without an extra twist. At the second cusp paired with itself the geometric sums are ordinary $S(m,n;c)$, $l\mid c$. Equivalently conjugate the cusp zero by the Fricke involution. Simultaneous negation permits one sign of $n$ at a time. A change of cusp origin must also change the coefficients. One cannot append the horizontal twist of the other convention to this calculation.

Let $Y_2\ge1$, and put $B_*=T Y_2/U$. In the normalization of [Peng v1, Appendix A](https://hexagonmath.org/pdf/2612.00039v1#page=24) the second spectral sum to bound is

```math
\sum_l\sum_{\text{exceptional }f}Y_2^{2r_f}
       \left|\sum_{n>0} B^*_{l,\pm n}\rho_{f,\mathfrak b}(n)\right|^2 .
```

Use the positive test of the proof of Lemma A.1, with $Y_2$ in place of $Y$. Its exceptional transform has one sign and magnitude at least $Y_2^{2r_f}/16$. For a negative frequency one may use reflection and an orthonormal basis of both parities. The same-sign identity at the same cusp therefore bounds this expression by the ordinary squared norm times the regular-spectrum cost, plus an absolute bound for

```math
\sum_{a,a'}\sum_{l\mid c}\frac1c
 \sum_{m,n>0} B^*_{l,\pm m}\overline{B^*_{l,\pm n}}\,
 S(m,n;c)\ \phi_{Y_2}(4\pi\sqrt{mn}/c).                        \tag{5}
```

Here the notation after Cauchy refers to the component for the fixed factorization. The regular spectrum costs at most $e^{10^7}(1+\log(2Y_2))^2(1+T/U)$ up to fixed changes of windows, by the regular and holomorphic bounds and transforms of that appendix. This step uses the estimate on the regular spectra only. It does not assume the improved exceptional bound being sought.

The support in (5) gives $c=aa'b,\ \Delta\mid b$, with $1\le b\le 10^6\Delta B_*$. Split $b\asymp B$ dyadically. For a first and second representation keep $q,q',t,t'$ separate and expand the ordinary Kloosterman sum on a unit $z\bmod c$ and its inverse. Detect each divisibility in (4) additively with residues $i\bmod q,\ i'\bmod q'$. The normalization is $1/(q q')$. Signs may be absorbed into $i,t,i',t'$. In the first representation the two frequencies before summing $h,h'$ are

```math
a'(\alpha t z/c+i/q),\quad -a(\alpha t z/c+i/q).
```

The second has the same form with $z^*,q',i',t'$. Apply ordinary four-dimensional Poisson summation to the two pairs of frequency indices. After subtracting integers the first two frequencies are $r_1/(qab),-r_2/(qa'b)$ with exactly [conditions (1)](Count.md). The other two use $s_1,s_2$.

**The narrow determinant window matters.** In the first pair put $h=J u,\ h'=J(a'/a)u-Jv_1/R$. Then the determinant is $Ja v_1/R$. The $u$ frequency is $J(r_1-r_2)/(qab)$, while the $v_1$ frequency is $Jr_2/(q a' b R)$. The support and derivatives are bounded in these variables with the twist costs in [Costs](Costs.md), even at small $T$. Use analogous variables for the second pair. Thus the integral costs $O(J^4/R^2)$ before the additive normalization. Apart from tails its representatives meet precisely the size bounds of the count with $D$ the Fourier guard. In particular the *difference* bound has **no** factor $R$. This argument permits the coupled trace test in (5). It does not estimate the sharp ends of an interval by a smooth upper bound on a signed sum.

Apply [the divisor count](Count.md), assuming $4QF|\alpha|<AB$. The $q,q'$ sums cancel the additive normalization including the gcd in (2) up to divisor factors. The $t,t'$ sums cost $O(F^2)$ and the sum of $1/c$ over one $b$-scale costs $O(A^{-2})$ after counting the $a,a'$ in (2). Hence, with the losses below suppressed, the three terms from a scale of (5) are at most

```math
\frac{F^3 J^4}{A^2R^2}
 \left[BQ^2(A/J)^4R^2+A(A/J)^2+A^2\right]
 \le F^3\left[B Q^2 A^2 + AJ^2+J^4\right].                     \tag{6}
```

In particular the exceptional sum fits the ordinary norm budget $FA^2 J^2$ whenever

```math
F^2\le A,\qquad FJ\le A,\qquad
                 B_*\le J^2/(F^2 Q^2),                             \tag{7}
```

with the stated allowance for changes of scale. The $B_*$ condition is a gain over the ordinary large sieve when its right side exceeds one. At $B_*\le1$ the elementary spectral bound (20) also suffices, up to constants.

## Return to the complete sum

Keep the first, level-independent, spectral column as in Peng Lemma A.2, at $Y_1=(A^2)^{2-1/16}/P$ up to small factors. Write $C_*=NR,\ D_*=NE$ in the notation of G39, where the old $R$ is the unshared modulus length and $E$ the outside length. The dual Poisson length is $C_*/D_*=A$. Set $Y=C_*\sqrt U/\sqrt{PT}$. In the new range $T<U$, take $Y_2=(U/T)\max(1,J^2/(F^2 Q^2))$. Cauchy on the two spectral columns leaves

```math
\max(1,(Y^2/(Y_1Y_2))^{7/64})
 \le \max\left(1,\left(\frac{C_*^2}{U^{2-1/16}}\frac{F^2 Q^2}{J^2}\right)^{7/64}\right)
```

up to the small change in $U$. All other factors are those of (22) at $V'=1$, with the upper norm $F^{1/2}AJ$. For the large gcd use its smaller norm instead. [Costs](Costs.md) gives the domains, separation losses, and resulting exponents.
