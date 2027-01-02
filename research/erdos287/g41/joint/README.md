# G41b · What would failure of prime separation require?

**We did not prove separation.** Under the paper estimates, failure would force more than a quarter of the original weighted sample to have at least 19 prime hits confined to three consecutive groups, with at least two hits in each and total composite score below 12.5. Two groups sufficiently far apart would also have to behave very differently from a single group. The bounds on individual pairs allow all these features at once in a constructed example. The unresolved step is to use the fact that the labels are values of specific linear forms at one integer.

This is the [alternative to G41](../G41b.md). The goal is an upper argument using neither spectral theory nor the generalized Riemann hypothesis. All arithmetic conclusions below are conditional on the referenced distribution, sieve and transfer estimates. No replacement independence hypothesis is used.

## Population

Keep exactly [the original cutoff](../Theorem.md), the [common reservation](../alternate/reserve/Removal.md), the progression in $(2.997X,2.999X]$, the [signed score with 150 marks](../direct/Coupled.md) and the [two and three factor score](../pair/README.md) $F=F_{23}$. Each label at an argument $n$ satisfies $c_iT_i(n)=D_{\rm slope}n+u+h_i$. Use $[v]=\sum_n v(n)/(N_0 I^k)$, $\langle v\rangle=[P^2 v]$ and $m=\langle1\rangle$. Let $C_g$ count primes and $f_g$ sum $F$ in group $g$ modulo 11. Write
\[
 H=\left\langle\sum C_g\right\rangle,\quad
 J=\left\langle\sum C_g^2\right\rangle,\quad
 M_F=\left\langle\sum f_g\right\rangle,\quad
 D_F=\left\langle\sum_i F(T_i)^2\right\rangle,\quad
 U=\left\langle\sum C_g f_g\right\rangle .
\]
The harmonic scale $T=kd$ is between 35.0834257 and 35.0834264. Use $.99999\le m,H/T\le1.00001$ where needed. The [signed test](formal/README.md) gives $J+U\le14.17254H$. [The pair estimates](../direct/Pairs.md) give $2.44073H\le M_F\le2.444032H$ and $D_F\le1.89512H$.

## 1. Three groups at the same argument

Failure means there is no pair of prime hits with group difference 3 through 8. Then all prime hits at every argument lie in a cyclic triple, including the possibility of empty groups. Take any containing triple $R_n$. Since both $C_g^2$ and $C_g f_g$ vanish outside it,
\[
 L(n)=\sum_{g\in R_n}((13-C_g)^2+C_g f_g),\qquad
 \langle L\rangle=507m-26H+J+U<92.06049m.
\]
[Lean](formal/README.md) checks this implication, the existence of a positive-weight argument satisfying the first row below and two sufficient lower bounds using only $f$. In particular it suffices to prove
\[
 \left\langle\min_{r\bmod 11}\sum_{j=0}^2\min(f_{r+j},6)\right\rangle\ge 8.00526m. \tag{1}
\]
The minimum uses all eleven possible starts at each argument. No unknown triple needs to be fixed globally. The arithmetic bound (1) is open.

The following frequency estimates go beyond the Lean witness. Each row describes an intersection of conditions at an argument. The fractions are lower bounds on its **weight divided by $m$**, conditional on failure. They are neither counts of unweighted integers nor additive percentages.

| Each count at least | Total at least | Sum of the three scores below | Cost if any condition fails, at least | Weight fraction above |
|---:|---:|---:|---:|---:|
| 4 | 23 | 8.5 | 92.4375 | .004 |
| 3 | 21 | 10.5 | 108.9375 | .154 |
| 2 | 19 | 12.5 | 123.4375 | .250 |
| 1 | 18 | 16 | 144 | .360 |

For the count conditions truncate counts to 13, which can only lower the squared cost and retains either count violation. Enumerate the resulting $14^3$ triples. For a score violation at $s$, use $(13-c)^2+cf\ge(13-s/4)\min(f,s)$ from [the clipping proof](formal/README.md) and sum. A cost of at least $b$ can occur on at most $92.06049/b$ of the weight. The [rational checker](tests/geometry.py) and [RW calculation](rw/README.md) verify these bounds.

## 2. What is known about simultaneous pairs?

For ordered distinct labels in the same group write $W_0=\langle\sum_g f_g^2\rangle-D_F$. For $r\ne0$ put $W_r=\langle\sum_g f_g f_{g+r}\rangle$. Write $\omega_r=11W_r/T^2$, $R_r=11W_r/M_F^2$, and use bars for the combination $(2W_3+W_5)/3$ or its normalized version. Reversing the order gives $W_{11-r}=W_r$. There are $k(k/11-1)$ terms at zero and $k^2/11$ at any nonzero shift.

* [Switching with a fixed prime or composite](shift/README.md) gives, under failure, $3.24040\le\omega_r\le6.83760$ for **every** distance 3 through 8. At each of these distances the prime against composite bracket per pair is at least $2.73956d^2$. A separate certificate places the ceiling of a specified family of 515 lower tests below $2.74530$. This ceiling constrains the method only.
* [The same-group switch](../pair/switch/README.md) gives $\omega_0\le9.345704$. The previous sufficient condition $\omega_0\le7.10$ concerns different pairs from the first bullet. Substitution of the far upper bound would be invalid.
* [A different signed score](profiles/README.md) isolates products with at least four factors. Under failure their signed interaction with primes would be below $-1.2878T^2/11$, and their distinct same-group pair sum would exceed $.4282T^2/11$ with the projected row. Either reverse inequality would suffice. This score differs from $F$. Its unrestricted version largely repeats the prime question.

## 3. A test comparing the same group with distant groups

Two sufficient alternatives are
\[
 R_0-.84\bar R\le .4204,\qquad R_0-\bar R\le .2045 .                 \tag{2}
\]
The second uses the existing same-group switch. At $\bar R=1$ the first would allow $R_0=1.2604$. There is no justification for setting $\bar R$ to one in the arithmetic. Neither inequality is proved for the forms. The first survives the signed comparison that exceeded 1.1938, even with dependent signs. A [separate constructed law](Tests.md) shows that the present numerical constraints allow both tests to fail.

### Mixed moments at every shift

Take exactly the [30-bin polynomial](../pair/projection/README.md) $G_g$ and retain the original unweighted bracket for the products
\[
 u_r=[P\sum_g f_gG_{g+r}],\quad v_r=[P\sum_g C_gG_{g+r}],\quad
 n_r=[\sum_g G_gG_{g+r}].
\]
Use $u_0\ge1.5760T,\ v_0\ge.8860T,\ n_0\le2.2406T,\ [P\sum_g G_g]\le eT$ with $e=10^{-5}$. For any fixed nonzero $r$, each of $|u_r|,|v_r|,|n_r|$ is at most $eT$ on the same paper inputs. Here is the extension required for these shifts. All $k^2/11$ pairs are distinct. The moving roots stay distinct and unit as in [the ordinary and marked transfers](../direct/projection/README.md). For the first two expressions an unmarked long slot cannot match a short one. For the last expression the long slots belong to different labels and neither can match. Thus all complete reference terms vanish. The enlarged errors of sections 2 and 3 of the 30-bin proof are bounded per pair by $2\cdot10^{-8}d^2$ times $3.19\cdot2.445$, $3.19$ and $3.19^2$ respectively. The transfer exponents are unchanged. Multiplication by $k^2/11$ costs $T^2/11$ in place of $d^2$. The logarithm removal costs below $10^{-8}T$ by the same quadratic inequality with the groups permuted. The exponentially small distribution errors still fit the stated bound. This uses only one complete marked factorization at a time.

### The quadratic inequality

Let $A$ be symmetric circulant with diagonal one, entries $-2z$ at distances $\pm3$, entries $-z$ at $\pm5$ and zero elsewhere. Its row sum $a=1-6z$ is positive. Thus $A$ is positive definite by diagonal dominance and $B=A^{-1}$ has nonnegative entries by the geometric series. Denote the first row of $B$ by $B_j$. Use either row of parameters below.

| $z$ | $a$ | $h$ | $s$ | $d'$ | $b$ | Forced lower bound on $\omega_0-(1-a)\bar\omega$ |
|---:|---:|---:|---:|---:|---:|---:|
| .14 | .16 | .8813 | .703 | .348 | 25.3 | 2.5113 |
| .143 | .142 | .8054 | .703 | .318 | 25.8 | 2.3757 |

Set $p=2/h-B_0$. The [exact inverse and minors](tests/geometry.txt) give $p-B_2>0$ and $p(p-B_2)>2B_1^2$. On three consecutive indices the restriction of $(2/h)I-B$ is positive definite. The antisymmetric direction has eigenvalue $p+B_2$ and the symmetric block has positive determinant and diagonal. By confinement we have $C^tBC\le(2/h)C^tC$ at every argument, irrespective of the start of its containing triple.

Let $S=sI+d'B$, with $I$ the identity matrix here. Take the bracket of the $A$ quadratic form on
\[
       P(f-b\mathbf1)+hPBC-SG.
\]
Use $AB=I$, $AS=sA+d'I$ and $SAS=s^2A+2sd'I+d'^2B$. The cross term of the first two vectors uses $U-bH$ and the square of the second costs at most $2hJ$. Hence
\[
 D_F+W_0-(1-a)\bar W
 \ \ge\ 2abM_F-11ab^2m+2h(b-14.17254)H+\Gamma T ,
\]
where the lower bound for the net contribution of $G$ is
\[
\begin{split}
 \Gamma={}&2\big((s+d')1.5760-s(1-a)e
 +h((s+d'B_0).8860-d'(1/a-B_0)e)-b(sa+d')e\big)\\
 &-(s^2+2sd'+d'^2B_0)2.2406
 -(s^2(1-a)+d'^2(1/a-B_0))e .
\end{split}
\]
Indeed the off-diagonal absolute row sums of $A$ and $B$ are $1-a$ and $1/a-B_0$. No division by the short polynomial is needed. Insert the bounds in Population and multiply by $11/T^2$. The [rational check](tests/geometry.py) gives the last column with strict inequalities. Since $M_F/T<2.44406$ the first row contradicts the first condition in (2). In the second row subtract $.142\omega_0\le .142\cdot9.345704$ and divide by $.858$. The result is $\omega_0-\bar\omega>1.2221$, contradicting the second condition in (2). The earlier $J/H$ projection floor is unnecessary for this calculation.

## Verification and decision

[The model checks](Tests.md) distinguish which assumptions suffice in comparisons and which leave room for confinement. The [Lean build](formal/checked.txt) verifies the conditional implication through (1) and the other clipped test. The frequency calculation, shift bounds, matrix argument, model constructions and signed profile estimates are paper arguments with exact numerical checks. They still need independent mathematical review and formalization.

Run `bash g41/joint/check.sh` from the research root with the two pinned workers available. [The RW record](rw/README.md) includes the failed rounding check. The [research index](../G41b.md) gives the decision and the remaining mathematical question.
