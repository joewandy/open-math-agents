# Two occupied groups on one sample

Use the family, notation and sampling scale $X$ of [Placement](Placement.md), and the unconditional external estimates identified in [G32 Inputs](../g32/Inputs.md). This proof combines the centered divisor sums in [G32 Moments](../g32/Moments.md) with the signed auxiliary of G22 weighted moments. We verify the bounds at this dimension, including the terms without a definite sign.

## 1. Prime distribution in the required form

Let $E(m,x)$ be the largest absolute error over reduced classes modulo $m$ for the sum of $\log p$ over primes up to $x$, compared with $x/\varphi(m)$. We need one $W'$, either $W$ or $W$ times a single additional prime $p_*>Z$ outside $W$, such that for each $F=A_iW$ and $X\le x\le 2DX$,

```math
(1+V)^{2k}\sum_{\substack{q\le X^{.496}\\q\ \mathrm{squarefree}\\(q,W')=1}}
               (4k)^{\omega(q)} E(Fq,x)
                   \ \le\ x\exp(-.2V^{.1}).                    \tag{D}
```

Here $V=\log X$ and $\omega$ counts distinct prime divisors.

For clarity, apply the **proof** of [G32 Distribution](../g32/Distribution.md). The introductory range $93.43<\log k<93.45$ there is specific to seven groups. Check the bounds actually used.

* Sections 1 and 2 there use $DW<V^{.001},\ W>10^5,\ \log V\ge e^{300}-1$ and the displayed endpoint range. These hold here. For $Y_0=\exp(V^{.4})$ the [Thorner–Zaman zero estimates](https://arxiv.org/pdf/2208.11123v4#page=4) give at most one exceptional primitive conductor in the indicated region. If all its primes divided $W$, it would be at most $8W$, contradicting the stated separation from 1. Remove one of its prime factors outside $W$, the same for all slopes and sample endpoints. No bound $W'<V^{.001}$ is assumed.
* The small-conductor step there uses [Bennett, Martin, O'Bryant and Rechnitzer, Proposition 6.2](https://arxiv.org/pdf/1802.00085v3#page=62) at moduli $Wr$, $r\le\exp(V^{.1})$ avoiding the omitted prime, with smoothing order four and height $Y_0$. The larger conductors use [Akbary and Hambrook, Theorem 1.2](https://www.cs.uleth.ca/~akbary/EBVT-Final.pdf#page=2) up to twice each dyadic lower limit. Thus the same displayed calculation gives (3) of G32 Distribution through $X^{.497}$. Neither part depends on a group count.
* At fixed $F$, the moduli $Fq$ are distinct and at most $V^{.001}X^{.496}\le X^{.497}$. The final Cauchy bound needs $30k^2\log(1+V)<.2V^{.1}$, valid since $\log k<94$. This proves (D) with no stronger level assumption.

## 2. Polynomials and six targets

Use $w=\varphi(W)/W,\ h=.0005 V/k,\ Y=.00001V,\ \delta=.048,\ b=.4$. Define

```math
y(m)=\frac{1_{\log m\le Y}}{1+\log(m)/h},\quad
 I=\sum_m y(m)^2/m,\quad J=\sum_m y(m)/m,\quad
 L_b=\sum_{m\le X^b}1/m ,
```

where all three sums include all positive integers coprime to $W'$. Set

```math
\kappa=J/(wV),\qquad T=kJ^2/(wVI),\qquad
                   [f]=\sum_{n} f(n)/(N_0 I^k).
```

Unlike G32's bracket, this bracket includes no square unless displayed. The sum is over the integers of the chosen progression and interval in Placement.

For a tuple of $k$ positive integers with **squarefree product** coprime to $W'$, use the factor

```math
\prod_{i=1}^k\prod_{p\mid m_i}
                           (1/p-1_{p\mid T_i(n)}).
```

The short sum $P$ is the sum of these factors weighted by $\prod_i y(m_i)$, with $\prod m_i\le X^\delta$. In $Q_j$, retain the short weights and product cap on all coordinates **except** $j$. At $j$ use weight one on $e^Y<m_j\le X^b$. The squarefree product and coprimality conditions still concern every coordinate together. Let $Q=\kappa\sum_j Q_j$.

Write $C_g$ for the number of labels of group $g$ taking a prime value, and $C=\sum_g C_g$. Our targets are $3.94<T<4.04$ and

```math
\begin{array}{ll}
 [P^2]\le1.002,& |[PQ]|\le .00001T,\\
 [P^2C]\ge .997T,&[Q^2]\le .4001T,\\
 [P^2\sum_g C_g^2]\le1.002T+5.03T^2/6,&[PQC]\ge .399T .
\end{array}                                                     \tag{1}
```

## 3. Harmonic comparisons

Put $w'=\varphi(W')/W'$. Then $w(1-1/Z)\le w'\le w,\ w\ge V^{-.001}$. Uniformly for $s\ge0$ the sum of $1/m$ up to $e^s$, coprime to $W'$, differs from $w's$ by at most $V^{.02}$. Indeed for $W$ use inclusion and exclusion with error at most $W(1+\log W)$. For the possible extra prime subtract $1/p_*$ times the old sum at $s-\log p_*$, treated as zero below zero. The additional main-term error is at most $(\log p_*)/p_*$, even when $s<\log p_*$.

Summation by parts with either decreasing short weight costs at most $2V^{.02}$. The integrals for $I,J$, before multiplying by $w'$, are respectively $h(1-(1+.02k)^{-1})$ and $h\log(1+.02k)$. Now $89.36<\log(1+.02k)<89.39$. Hence

```math
.999999wh\le I\le1.000001wh,\quad 89.3wh\le J\le89.6wh,\quad
             .399999\le L_b/(wV)\le.400001.                      \tag{2}
```

This proves the stated range of $T$ and gives $I,J>V^{.9}$, $0<\kappa<1$. The old lower bound $89.4wh$ is deliberately not used.

On the independent coordinate laws proportional to $y^2/m,\ y/m$, or $1/m$ through $X^b$, divisibility by $p^j$ costs at most $1/p^j$ by monotonicity. In up to $k+2$ independent coordinates a repeated prime, even within a single coordinate, costs at most $2(k+4)^2/Z<10^{-25}$. A short coordinate with the first law has mean log at most $hJ/I$ and second moment of its log at most $h^2(wY+V^{.02})/I$. For at most $k$ such independent coordinates the log total has mean below $.04481V$ and variance at most $5.01\cdot10^{-9} V^2$. By Chebyshev, exceeding $\delta V-2Y$ costs less than .0006 using the exact bounds from (2). This leaves room for two extra marked short logs per copy. For one long coordinate on the full $1/m$ law the excluded lower part has probability at most $(wY+V^{.02})/L_b<.000026$. See rational checks and output.
## 4. Model at the primes

Use independent uniform residues for the primes outside $W'$ through $X^b$. In model $E$ omit the roots of the $d=0,1,2$ marked labels in $E$ at every prime. In the two polynomials under comparison replace the factors on each marked label by the constant $1/p$. This is exact when the marked forms are prime, since they exceed $X$. Write $\mathbb E_E$ for this model expectation and use a subscript $E$ on the polynomials for those replacements. Independence is used here for this reference calculation only.

Expand a product of two rows. At a prime, assign to each row a blank, a marked label or an ordinary label. The reference matrix gives blanks weight one and marked labels $1/p$ each when neither assignment is ordinary. A matched ordinary label on both sides gets $1/p$ in total. The remaining entries are zero. In the actual model an ordinary root has probability $1/(p-d)$, and different roots cannot occur together. The one-factor mean is $1/p-1/(p-d)$. The matched and distinct ordinary products have means $1/p^2+(1-2/p)/(p-d)$ and $1/p^2-2/(p(p-d))$, respectively. Every entry differs from the reference by at most $10/p^2$.

Here are the unnormalized comparisons. In the second column the empty set means no marked label. Include the row weights but no $\kappa$ yet. Put $B_d=J^{2d}I^{k-d}$. The last column is relative to the enlarged comparison.

| Product | Marks | Enlarged comparison | Reference fraction before enlargement |
|---|---|---|---|
| $P^2$ | $E$ | $B_d$ | $[.99939,1]$ |
| $P Q_j$ | none | $J I^{k-1}$ | 0 |
| $Q_j^2$ | none | $L_b I^{k-1}$ | at most 1 |
| $Q_j Q_r,\ j\ne r$ | none | $J^2 I^{k-2}$ | 0 |
| $P Q_i$ | $i$ | $J L_b I^{k-1}$ | $[.99937,1]$ |
| $P Q_j,\ i\ne j$ | $i$ | $J^3 I^{k-2}$ | 0 |

Indeed every ordinary coordinate must coincide in the two rows for a nonzero reference entry. A long and a short argument at that coordinate cannot coincide. This gives all three zeros. For the enlarged comparison first drop the long **lower** cutoff. Remove the short product caps, squarefreeness and disjointness restrictions. Each ordinary short match now gives $I$, a short against long gives $J$, and a long match gives $L_b$. Marked coordinates are independent between the rows, giving $J$ or $L_b$ apiece. The first and fifth rows have the lower bounds by removing repeated primes and imposing the cutoffs in the independent laws of §3. The ordinary short total is shared, so we pay the .0006 loss just once. The fifth row also costs at most .000026 for the lower long cutoff.

For the local errors expand the matrix as reference plus difference, and take absolute values of terms with a nonempty set of difference primes. **Drop the lower long cutoff before deleting those primes** from both rows. Otherwise the deletion need not increase the weights. All remaining weights are monotone under deletion, and reference entries are nonnegative. Per deleted prime there are at most $(k+1)^2$ choices. Relative to the enlarged comparison in each row the absolute error is bounded by

```math
\prod_{p>Z}(1+10(k+1)^2/p^2)-1
     \le \exp(10(k+1)^2/Z)-1<10^{-20}.                         \tag{4}
```

These are absolute errors even when the reference is zero. In particular

```math
.9993 B_d\le\mathbb E_E P_E^2\le1.000001 B_d.             \tag{5}
```

## 5. The price of two labels in one group

For different labels $i,j$, keep the prime test at $i$ and mark **both** for $P_E$. Majorize the second prime in this test with a nonnegative divisor square $U_j=(\sum_{d\mid T_j}\lambda_d)^2$, on squarefree $d\le R=X^{.2}$ coprime to $W'$, $\lambda_1=1$. This equals 1 at a prime value. We recall the relevant calculation of [G32 Moments §3](../g32/Moments.md).

In the one-root model avoiding $i$, a root at $j$ has chance $g_p=1/(p-1)$. Conditional on no such root the law is the two-root model. A hit instead forces all $k-2$ ordinary roots absent. Under the two-root model that event has probability $(p-k)/(p-2)$, so conditioning the nonnegative short square costs a factor at most $t_p=(p-2)/(p-k)$. Only primes through $R$ matter here as $e^Y<R$. Tilting the hit law gives $g'_p=g_pt_p/(1-g_p+g_pt_p)=1/(p-k+1)$. Thus

```math
\mathbb E_{\{i\}}(P_E^2 U_j)
     \le \mathbb E_E P_E^2\prod_{p\le R,\ p\nmid W'}(1-g_p+g_pt_p)
                                   \mathbb E_{g'}U_j .
```

The product is at most $\exp(4k/Z)<1.000001$. This step handles shared primes in the sieve square and the other coordinates.

For $b_d=\prod_{p\mid d}1/(p-k),\ G=\sum_{d\le R} b_d$ on this support, diagonalization gives

```math
\mathbb E_{g'}U_j=\sum_r b_r^{-1}
                  \bigg(\sum_{r\mid d}\lambda_d g'(d)\bigg)^2 .
```

It follows by expanding $1/g'((d_1,d_2))=\sum_{r\mid(d_1,d_2)}1/b_r$ with $g'$ multiplicative. Set the inner sums equal to $\mu(r)b_r/G$ by inversion. Then $\lambda_1=1,\ |\lambda_d|\le b_d/g'(d)\le2^{\omega(d)}$, and the displayed expectation is $1/G$. Here $b_d\ge1/d$. In the harmonic sum up to $R$ coprime to $W'$, nonsquarefree terms cost at most a fraction $1/Z$ by division by $p^2$. Section 3 gives $G\ge.199999 w V$, so

```math
\mathbb E_{\{i\}}(P_E^2U_j)\le 5.01 B_2/(wV).      \tag{6}
```

## 6. Progressions and total errors

Expand each product into tests, one ordinary root per prime of a squarefree $q$ coprime to $W'$. Identical hits at a prime reduce to one hit, conflicting hits give zero. The square $U_j$, when present, also specifies roots. For fixed polynomial types and fixed labels for the long rows or prime tests, the **total absolute coefficient** at $q$, over all the root assignments, is at most

```math
(1+V)^{2k}(4k)^{\omega(q)}.                        \tag{7}
```

Indeed each root can be selected by the first row, the second or both on one of at most $k$ labels. In the upper square, even counting both divisor choices, a root costs at most $2+2+4=8$ by the coefficient bound in §5. It cannot be selected by an ordinary factor at the same prime, since $j$ is marked. Thus $3k+8\le4k$. Given the selected hits, the remaining constant assignments, including at overlapping primes, cost reciprocal products. Summing these separately in each of the $2k$ coordinates up to $X$ gives at most $(1+V)^{2k}$. All coordinate weights have modulus at most one.

* **Unmarked products.** Even for $Q_jQ_r$ the modulus is at most $X^{2(\delta+b)}=X^{.896}$. Each congruence count differs from $N_0/q$ by at most one. For $L\le X$,

```math
\sum_{q\le L\ {\rm squarefree}}(4k)^{\omega(q)}
   \le L\prod_{p\le X}(1+4k/p)\le L(1+V)^{12k}
```

by $\sum_{p\le X}1/p\le3\log(1+V)$ from G32 Distribution. Hence the rounding cost per product family, even for $k^2$ terms with factors $\kappa\le1$, is at most $k^2 X^{.896}(1+V)^{14k}<X^{.897}$. After division by $N_0 I^k$ this is below $V^{-100}$. The unmarked model gives precisely the main term after division by $I^k$.
* **One prime test.** For the products $P_{\{i\}}^2,\ P_{\{i,j\}}^2 U_j,\ P_{\{i\}}Q_{r,\{i\}}$ with a prime test at $i$, the modulus is at most $X^{2\delta+b}=X^{.496}$, including overlaps. At every prime of $q$ the tested root differs from that of $i$. The fixed class at $F_i$ and these roots give a single reduced class for $T_i$ modulo $F_i q$ by the determinant property. The interval length in this coordinate is $.01 A_i X$. Its contribution to the main term for $\log T_i$ at prime values is

```math
\frac{.01 A_i X}{\varphi(F_i q)}
                       = \frac{N_0}{w\varphi(q)} .
```

The factor $1/\varphi(q)$ is exactly the model probability with root $i$ avoided. For any such product $B$, use (7) and (D) at both endpoints:

```math
\left|\sum_{n:T_i(n)\ {\rm prime}}(\log T_i(n))B(n)
                 -\frac{N_0}{w}\mathbb E_{\{i\}}B\right|
                  \le4DX\exp(-.2V^{.1}) .
```

In this expectation the replacements already made in $B$ are retained. After dividing by $V N_0 I^k$, even $k^2$ such errors cost less than $V^{-100}$. For both error comparisons use $DW<V^{.001},\ I>V^{.9},\ \log k<94,\ \log V\ge e^{300}-1$.

The main term at each tested prime thus has normalization $1/(w V I^k)$ when prime logarithms are divided by $V$. On the sample

```math
1<\log T_i(n)/V\le1+\log(2D)/V<1+k^{-3}.      \tag{8}
```

The last inequality follows from $D<V^{.001}$. No pointwise positivity of a signed product is used to remove this weight.

## 7. Recovering the six bounds

First (5) for the unmarked and one-prime squares, with §6, gives $[P^2]\le1.002$ and

```math
.997T/k\le [P^2 1_{T_i\ \rm prime}]\le1.002T/k .
```

Here $B_1/(w V I^k)=T/k$, and (8) can be removed by nonnegativity. For a prime pair, $P=P_{\{i,j\}}$ on the event, and the second square majorizes its indicator after the first prime test. Equations (6) and (8) give

```math
[P^2 1_{T_i,T_j\ \rm prime}]\le 5.03(T/k)^2 ,
```

using $B_2/(w^2V^2 I^k)=(T/k)^2$. The rounding errors are much smaller than $(T/k)^2$. Summing the diagonal once and fewer than $k^2/6$ ordered distinct pairs in the same group proves the left side of (1).

For the other three estimates write $\lambda=L_b/(w V)$ and $C^*=\sum_i 1_{T_i\ \rm prime}\log T_i/V$. Including powers of $\kappa$ and the normalization, the enlarged comparisons of §4 sum as follows.

| Quantity | Diagonal comparison | Other comparison | Original references |
|---|---:|---:|---|
| $[PQ]$ | none | $T$ | zero |
| $[Q^2]$ | $T\lambda$ | $(1-1/k)T^2$ | at most $T\lambda$ on the diagonal, zero off it |
| $[PQC^*]$ | $T\lambda$ | $(1-1/k)T^2$ | at least $.99937T\lambda$ on the diagonal, zero off it |

For example the last diagonal is $k\kappa J L_b/(w V I)$; the off-diagonal is $k(k-1)\kappa J^3/(w V I^2)$. The errors in each line together are bounded in absolute value by $10^{-20}(T+T^2)+V^{-100}$. In particular (2) gives $|[PQ]|\le.00001T,\ [Q^2]\le.4001T$. For the last line use Cauchy–Schwarz only after summing the signed comparisons:

```math
|[PQ(C^*-C)]|\le k^{-3}[|PQ|C]\le k^{-2}\sqrt{[P^2][Q^2]}<10^{-8}T .
```

Thus $[PQC]\ge.399T$, since $.99937\cdot .399999>.39974$. This proves (1).

## 8. A crossing

If no sample point has prime values in two different groups, $C^2=\sum_g C_g^2$ pointwise. The six bounds then give

```math
\begin{split}
 0&\le [(PC-TP-Q)^2]/T\\
  &\le 1.002+.4001-2\cdot .399
       +(5.03/6+1.002-2\cdot .997+2\cdot .00001)T\\
  &\le -9509/7500000<0 .
\end{split}
```

This contradiction proves a crossing. It returns one pair to [Placement](Placement.md) at one actual integer parameter. The argument estimates no prescribed pair from below. [G33Moments](lean/G33Moments.lean) proves this last implication after absorbing the same normalizing square root into $P,Q$.
