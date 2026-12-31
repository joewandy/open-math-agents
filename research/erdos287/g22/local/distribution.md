# A change to the estimate for primes in simultaneous classes

This is a paper argument. Its analytic input is the proof in [X. Peng, version 1, §§5 and A–B](https://hexagonmath.org/pdf/2612.00039v1#page=10). We retain the estimates for the complete sums and the two dispersion calculations of that proof. We give the changes in detail because **the printed Theorem 5.1 cannot simply be applied** at this scale, to these classes, or at these levels. References to numbered results and pages below are to that version. We use the Dirichlet zero-free region for real part greater than $7/8$ away from the principal pole, as in [Peng (ZF) and (6)](https://hexagonmath.org/pdf/2612.00039v1#page=9). See also the [authors' description of the scope of that result](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/003.md). We have not checked the analytic inputs in Lean.

## Estimate used

Let $k,J$ be as in [the construction](geometry.md). Take

```math
v=\log x\ge 2^{8000J k^2},\quad
 2\le F,\quad \log F\le 2^{k^{1.6}},\quad
 b=.542,\quad 0\le\theta\le.00092,\quad Q=x^\theta .
```

All powers in these scale conditions are real. Write $c$ for any reduced residue modulo $F$. Take $k-1$ distinct rational numbers $r_l=a_l/d_l$ in lowest terms with

```math
0<|a_l|<d_l\le F.
```

Assume every prime of $a_l d_l$ or $a_l d_j-a_jd_l$ for $j\ne l$ divides $F$. Designate one root $a=A/B'$ for a main modulus $t$. Let $q$ run over squarefree integers prime to $F$ in any subinterval of $[Q,2Q)\cap[1,x^{.00092}]$. At each prime of $q$ independently choose one of the other $k-2$ roots. Denote the resulting class by $u$, including the unique class at $q=1$.

Use any weight $\gamma(q,u)$ of absolute value at most $\tau(q)^2$ with $\tau$ the divisor count. Independently take a weight $\lambda$ on squarefree moduli at level $x^b$ satisfying [Peng (7)](https://hexagonmath.org/pdf/2612.00039v1#page=10). This means that for each split of the level into two capacities at least one, the weight is a sum of convolutions on squarefree integers. Each factor is supported up to its capacity and bounded in absolute value by $\tau^{10^{18}+8}$. The sum of the absolute values of the outer scalars is at most one. We claim

```math
\left|
 \sum_{q,u}\gamma(q,u)
 \sum_{\substack{t\le x^b,\ (t,qF)=1\\ t\ \mathrm{squarefree}}}
 \lambda_t\left(\sum_{\substack{h\le x,\ h=c\ (F)\\
                  h=a\ (t),\ h=u\ (q)}}\Lambda(h)
       -\frac{x}{\varphi(F)\varphi(qt)}\right)
\right|
 \le x\exp(-v^{1/100}/4).                                      \tag{D}
```

Here $\Lambda$ is the von Mangoldt function. We always take absolute value **after** the summation over classes and moduli.

There are three changes to justify. We first give the exponent selection for the large moduli, then the accounting at the smaller starting value of $v$, then the substitutions in the proof including the small moduli.

## 1. Grouping the variables and splitting the main modulus

Keep $\tau_* = 5\cdot10^{-11}$ (Peng's $\tau_{26}$). In a block with $t$ on scale $x^\xi$ and $.5-\theta-\tau_*\le\xi\le b$, put

```math
d=b-\xi,\quad \sigma=.30003+3.501\theta-.36d,\quad
  \alpha=.0841+d+6\theta.
```

The following argument replaces the grouping lemma used on p. 12. It allows $\sigma$ below $7/24$ and separates the two endpoints that govern the choice of capacities.

Normalize the logarithms of the lower endpoints of a retained Heath–Brown box by their sum. These nonnegative numbers have sum one. Either a single number is at least $\sigma$, or a subset has sum in $[\alpha,1/4]$. Indeed, if neither holds, let $j$ count the numbers greater than $1/4$, so $j\le3$. Each remaining number is below $\alpha$. The four inequalities

```math
j\sigma+(7-2j)\alpha \le .9994,\qquad 0\le j\le3
```

hold by substitution at the four vertices for $\theta,\xi$. Thus the remaining numbers sum to at least $(7-2j)\alpha$. Accumulate them until reaching $\alpha$. This uses less than $2\alpha$ and must use more than $1/4$. Repeat on unused numbers. There is enough for $4-j$ such crossings. Together with the $j$ large terms they use more than one. Grouping.lean proves this for any finite number of variables.

In the first case the factor is smooth since $\sigma>.28$ whereas the Möbius variables have length parameters at most $x^{1/4}$ and the product scale is at least $x\exp(-2v^{1/50})$. A fixed smooth interval factor is what is needed here, before removing the common roughness restriction. In the second case use the indicated product as the short variable. With the ideal exponents of p. 12, use

```math
\begin{array}{c|c|c}
 &\text{exponent range}&\text{second capacity exponent }s_0\\ \hline
 \mathrm{I} & \sigma\le m\le \xi+\theta &\sigma-3\theta-\tau_*\\
 \mathrm{II}&\alpha\le \nu\le1/4&\nu-\tau_*
\end{array}
```

In type I the upper endpoint comes from discarding the Fourier tail as on p. 13. A factor beyond it within the cutoff loss is charged to the endpoint. Use the actual short length times $x^{-\tau_*}$ for the second capacity in type II. Expand (7) anew in each box, where its two factors are fixed independently of the labels. Write $\xi-s_0\le\rho\le b-s_0$ and $s=\xi-\rho$ for the ideal exponents of the two moduli. The dyadic projection and the scale of the box cost the factors on pp. 12 and 28.

Here is the replacement for [Table 4](https://hexagonmath.org/pdf/2612.00039v1#page=27). Write $l=\theta+2\rho,\ B_1=5\theta+4\rho+s-1-m,\ \kappa=\nu-s$.

| Expression | Upper bound |
|---|---:|
| $(3\theta+s-m)/2$ | $-\tau_*/2$ |
| $(5\theta+2\rho+s-3m)/4$ | $-.024$ |
| $B_1$ | $-.013$ |
| $B_1+(7/32)(2s+2\rho-(2-1/16)l)$ | $-.0001$ |
| $2\rho+s+m-1-375l/512$ | $-.028$ |
| $3\theta+\rho-s/2+\nu-1/2$ | $-.000049$ |
| $5\theta/2+\rho/2+5\nu/4-1/2+(7/64)(\rho-\theta/2)$ | $-.0073$ |
| $6\theta+2\kappa-\nu$ | $-.041$ |
| $5\theta+\kappa+\nu/2-\rho+(7/32)(\rho-\theta/2)$ | $-.055$ |
| $4\theta-s,\quad4\theta+2\rho+\nu-1$ | $-.08,\quad-.000099$ |

For type I we also get

```math
s-\theta/2>.24,\quad375l/512>.29,\quad\theta<\rho,\quad
 2\theta+2\rho+s<1,\quad 2\theta+s\le m-\tau_*,\quad
 \theta+1-\xi<2m .
```

For type II we get $s>1/26,\ \nu>1/15,\ \kappa\ge\tau_*,\ \rho-\theta/2>.20$. Each bound follows by testing both ends for $\theta$, then $\xi$, then $m$ or $\nu$, then $\rho$. They also follow directly by linear arithmetic in Exponents.lean. This keeps the hypotheses used in the norm estimates of pp. 13 and 19 and the conditions for the spectral bound (22). In particular the ideal ratio $C/\sqrt U$ in that estimate exceeds $x^{.24}$ and $x^{.20}$ respectively. The averaged exceptional estimate is used only in type I. The spectral length check applies for $P_0\ge1$, and $375l/512>.29$ suffices otherwise.

## 2. Accounting for the starting scale

The power $2^{k^8}$ in (10) and the divisor power $k^3$ in (11) are unnecessarily large for this application. We spell out the replacement. Throughout the proof put

```math
H=100(10^{18}+20+J),\qquad
 b'=\lceil 4/(\tau_*/20)\rceil+1<2\cdot10^{12}.
```

Even $10^6 b'(k+3)H<k^{1.1}$. At $v'\ge v/2$ we have

```math
(10^{100}Fk(2+v'))^{2^{k^{1.8}}}
               \le \exp((v')^{1/1000}/100).                    \tag{D1}
```

Indeed take two logarithms at the lower endpoint $2^{8000J k^2-1}$. The left side then gives less than $2k^{1.8}$ and the right side more than $4Jk^2$. The ratio of the first logarithms decreases there and thereafter. A useful pointwise version, with $b_0=x^{10^{-23}}$, is

```math
F^{100}e^{1000v^{7/12}}(2+v)^{1000}
 \max_{\substack{n\le x^{10k},\ 1\le h\le 10^4 H\\
             \mathrm{or}\ n\le x^{10},\ 1\le h\le10^4(k+3)H}}
                 \tau(n)^h\ \le b_0 .                          \tag{D2}
```

Use $\tau(n)^h\le n^{hz}(1-2^{-z})^{-h\,2^{1/z}}$ with $z=k^{-1.2}$. The power of $x$ is at most $10^6(k+3)H z<10^{-25}$. The logarithm of the remaining divisor constant is below $2^{k^{1.3}}$. In particular the whole product of $k-2$ linear factors may be used in the first case, including after the fixed rescaling below. Products of at most $k$ divisor counts on separate arguments of size $x^3$ raised to a common power at most $H$ also fit the second bound, by allocating the constant and power of $x$ separately via the same split.

Here is the moment check behind (D1). The progression estimate is [Lemma 5.5, pp. 15–16](https://hexagonmath.org/pdf/2612.00039v1#page=15), with parameter $\tau_*/20$. Denote the short length by $V_0$, the long length before rescaling by $M$, and the modulus length by $S'$. In the two-column base region $m n_i=A\bmod s_1$, $s_1\asymp S'$, fix the rescaled long index $m$ and $s_1$. Each $n_i$ is in a single class modulo $s_1$, since $(A,s_1)=1$. The other progressions we need are

```math
(m n_i-A)/s_1,\qquad d_l m n_i-B'a_l
```

of steps $m,\ d_l m s_1$ respectively. All arguments are positive in the retained region and at most $x^3$. Their intervals have size divided by step at least $x^{\tau_*/3}$ by $V_0/S'\ge x^{\tau_*}/2$ up to the box losses. One can always enlarge a short dyadic subinterval to the full dyadic length for these nonnegative moments.

Bound the two columns' squared multiplicities and bilinear coefficients as in Lemma 5.5, using at most $k+2$ factors to power $H$ in each column. Concretely the remaining main factor $r$ divides the first displayed quotient and the auxiliary divisor divides the product of the other displayed forms. The choices of a split of a divisor, the two factors of (7), $\tau(q)^2$, at most $k^{\omega(q)}$ labels, the at most eight interval convolutions and the extra powers used for the tails all fit this bound. One may use $\tau(\prod n_i)\le\prod\tau(n_i)$. A Hölder inequality with $k+2$ entries, padding with ones, costs order $j=(k+2)H$ in the progression estimate. Each factor leaves a power at most
$(b'j+1)/(k+2)$ on each of $\tau(m),\tau(s_1)$ and $\tau(d_l)$. Thus for either unfixed variable the exponent after both columns, even including the original weights, is at most $10b'(k+3)H$. All the fixed $d_l$ cost at most $F^{10b'(k+3)H}$. Ordinary moments of order $h$ cost at most $(1+\log X_1)^{2^h}$ times the length on $[1,X_1]$, by $\tau^h\le\tau_{2^h}$ and harmonic summation. The progression logarithmic exponent $2^{b'j}$, the ordinary ones, and the constants $2^{1+4j/(\tau_*/20)}$ all fit (D1), including their products over the columns. This gives the bound

```math
(M V_0^2/S')\exp(v^{1/1000})
```

used on p. 16, with $B'$ and all dyadic constants absorbed. The same calculation for a single product in a boundary interval uses steps $1,B',d_l$ before rescaling, splitting a signed linear form at zero if necessary. There is no zero for positive integral products since the roots are nonzero of absolute value below one. Intervals of length $x\exp(-v^{1/50})$ or the larger endpoint bands easily meet the length condition. For a strip cut out in the smooth variable hold the other variable fixed, and use steps at most its length scale times $2F$. This leaves a divisor power of order at most $10b'(k+3)H$ on that variable, again covered.

All other applications of (10) are smaller. For example, the label costs $3^{(k+1)^2}$ and $(2+v)^{(k+1)^2}$ in the discarded common-divisor count on pp. 16–17 are covered. With the present $J$, the exponent $h_0=2\cdot10^{18}+100+J$ on p. 12 is below $H$. The prime split for $d=\tau_*/2,\ z=d/(4h_0)$ there has constant with logarithm at most $2^{10^{31}}$, which also fits. In Appendix B the count of assignments on the stripped factors $\Delta,\ell$ is at most $(8k^2)^{\omega(\Delta\ell)}\Delta^2$. Use the same $4kv^{11/24}<v^{7/12}$ and (D2) on that count. Subsequent individual claims using (11) concern divisors, fixed rescalings or label counts on arguments of size at most $x^{10}$, or the product of the linear factors as above. Thus the losses $b_0$ and $a_0=x^{10^{-18}}$ of pp. 11 and 28 are retained.

## 3. Dependence on the classes and conclusion

We detail how to reuse [§5.1–§5.3](https://hexagonmath.org/pdf/2612.00039v1#page=11). Put $P(h)=\prod_l(d_l h-a_l)$, omitting the main label. At each $p\nmid F$ these are exactly $k-2$ unit roots different from the main one. Thus for a squarefree auxiliary modulus there are $(k-2)^{\omega(q)}$ possible classes and $q\mid P(h)$ on the union. The conditions $t\mid B'h-A,\ q\mid P(h)$ bound the multiplicity even at early products. Each main or auxiliary numerator is nonzero on positive integers and bounded by $2Fx$ up to $x$.

* For $\theta+\xi<.5-\tau_*$, $Fqt\le x^{.5-\tau_*/2}$. Use the mean over complete moduli on pp. 11–12 with the maximum over reduced classes and the divisor power $h_0$ above. This gives the error $x^{1-\tau_*/4}$. In particular neither the specific choice of $c$ nor any uniformity in the labels is needed in selecting the class. In the larger blocks the comparison sum first counts $h=c\bmod F,\ (h,qt)=1$, divided by $\varphi(qt)$. Equation (6) is uniform for the reduced class, and the deletion of prime powers at the primes of $qt$ costs at most $2v^2$ before the division. The large-block comparison error, removal of small prime powers, endpoint strips and box count now follow as on p. 12 with (D1), (D2) and the one-column estimate. The roughness condition is on the product and hence factors after the fourfold identity.
* In type I, the main condition on the original product is $B'mn=A\bmod rs_1$. Extending it to the product modulus in the Möbius expansion of $(r,s_1)=1$ gives the same large-square-divisor estimate since $\ell^2\mid B'mn-A$, $(\ell,B')=1$, and $|B'mn-A|\le 2Fx$. After rescaling the roughness divisor, the three Poisson phases of p. 12 at frequency $h'$ are, modulo one,

```math
h'\left(\frac{A\,\overline{B'F qn}}{rs_1}
        +\frac{u\,\overline{F rs_1 n}}q
        +\frac{c\,\overline{qrs_1 n}}F\right).
```

  Bars denote inverses for the displayed denominator. Only the last numerator differs from the corresponding fixed-class factor. Freeze the classes of the remaining $r'$ and $h'$ modulo $Fq$ before Cauchy. The last two phases are constant and disappear in the absolute square. The congruences upon opening that square are unchanged. The complete sum of p. 13 therefore has exactly the entries there, with $B'$ and $A$ here in place of the denominator and numerator there. In the off-diagonal norm calculation, division by a fixed nonzero $A$ in the determinant count is injective for either sign. The lengths and divisor costs for the fixed multipliers were included above. Apply the Poisson-zero and averaged bounds of [Appendix A, (22)](https://hexagonmath.org/pdf/2612.00039v1#page=26) as on pp. 13–14, giving the first five rows of our table.
* In type II, fix the short class $v_F$ modulo $F$. In the long coefficient on p. 15 take $m=B'm'$ and require $m'=c\overline{v_F}\bmod F$. The two column classes on $rs_1$ and $q$ are now $A$ and $B'u$. Both are units on their respective moduli. The fixed long class disappears under Cauchy. The base moments were checked in §2. The ratio estimate [Lemma 5.6](https://hexagonmath.org/pdf/2612.00039v1#page=16) is independent of the roots and $\nu>1/15$ still implies $V_0^{1/8}/2\ge x^{1/128}$ allowing for interval ratios. The common density (14) and the proof of [Lemma 5.7](https://hexagonmath.org/pdf/2612.00039v1#page=16) use one class per column per common divisor, at most $k+1$ possibilities per prime, and the same main class in both columns on $s_1$. On their overlap the short variables satisfy the prescribed ratio modulo $gs_1$ and ratio one modulo $F$, since both were fixed to $v_F$. The compatible classes are therefore counted by the same ratio estimate. The retained common modulus satisfies $Fgs_1\le V_0\exp(-3\sqrt v)$ by $g\le \exp(4v^{1/16})$ and the capacity $V_0 x^{-\tau_*}$.
* For the nonzero frequencies, [Lemma 5.8, pp. 17–20](https://hexagonmath.org/pdf/2612.00039v1#page=17) keeps both auxiliary classes. After the shared factors are stripped, set the main residue to $A$, the two auxiliary ones to $B'u_i$, and use the compatible long class on the stripped modulus. In the CRT decomposition the two corrections have numerators $B'u_i-A$ and the correction at $\Delta$ uses the fixed short class there. They freeze on the same residue records. In particular $n_2$ modulo $|t'|\ell\Delta q_1q_2$, where $t'=(n_1-n_2)/s_1\ne0$, determines $s_1\bmod\Delta q_1q_2$ at fixed outer data. There is no inversion of $t'$ modulo that product. The labels occur only in outer coefficients, so the compatible-class count of Lemma 5.3 and the squared prefactor (16) still hold. The complete sum now has frequency $At'(h'n'-h''n)$, with $A\ne0$. This preserves the proportional-pair count and the repeated-representation count on p. 19. In particular $Q^2H_*\le S'$ follows from the last row of the table for both choices of the cutoff. Apply the fixed-level estimate in (22). At ideal lengths these are the four type II norm bounds in the table.

These applications use the losses of [Appendix B](https://hexagonmath.org/pdf/2612.00039v1#page=28) for the 26-group calculation. In either type the unsquared relative bound loses at most $a_0^{30}$ on cutoffs and multipliers and $a_0^{120}$ on length changes. Since $150\cdot10^{-18}<\tau_*/4$, all retained powers save at least $x^{-\tau_*/4}$, including after taking the indicated roots. With the original smooth strips and discarded tails this gives the two interior box errors $x e^{-v^{1/30}/4}$ and $x e^{-v^{1/16}/40}$ of Lemmas 5.2 and 5.4. The absolute sum of convolution scalars is at most one in each box. Multiplication by the box and Fourier count $\exp(12v^{1/100})$ and addition of the initial errors as on [p. 20](https://hexagonmath.org/pdf/2612.00039v1#page=20) give (D). For example both $v^{1/30}/4$ and $v^{1/16}/40$ exceed $14v^{1/100}$, and (D1) covers the comparison prefactors.

This argument is a modification of a preprint proof. Its validity depends on the quoted estimates and their proofs, including the effective constants in the dispersion and spectral steps. The finite checks in this directory address the changed parameters and discrete arguments only.
