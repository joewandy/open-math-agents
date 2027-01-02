# What a short square pays on the original progression

**Conditional paper estimate.** Given the scale and harmonic bounds and the filtered prime discrepancy estimate in [the one-prime argument](../alternate/reserve/Removal.md), the sieve keeping labels with no prime divisor through $X^{.34}$ pays at least **0.06917 per weighted prime hit**. This falls short of 0.086. The transfer below requires independent review and a Lean proof. It uses neither the old two-prime distribution theorem nor an independence assumption on shifted integers.

Use the progression, $X,V,W,W',P,I,J,T$ and $N_0$ of [G41](../Theorem.md) with the common reservation. Here $J$ is the harmonic sum called $J_1$ there. Write $\rho=\varphi(W)/W$, $\rho'=\varphi(W')/W'$, $d=J^2/(\rho VI)$, $T=kd$, $[f]=\sum_n f(n)/(N_0 I^k)$ and $\langle f\rangle=[P^2 f]$. All labels use the same $n$.

Let $C_g$ count the primes in group $g$ and $L_g$ count labels passing the .34 sieve. Put $H=\langle\sum_g C_g\rangle$ and $K=\langle\sum_g C_g L_g\rangle$. A prime passes. A product of three primes fails since $1.02>1.000001$. For the prime indicator $I_i$ and sieve indicator $B_j$, we show
\[
    [P^2 I_i B_j]\ \le\ 4.22d^2\qquad (i\ne j).                 \tag{1}
\]
Keeping ordered pairs within the eleven equal groups gives $K\le H+4.22T^2/11$. This also bounds the weighted sum of $C_g^2$.

## A square on the partner

Let $R=.237$. Sum over squarefree $m\le X^R$ coprime to $W'$ and define
\[
  S=\sum_m 1/m,\quad
  A_l(p)=1/p-1_{p\mid T_l(n)},\qquad
  Z_j=\sum_m\prod_{p\mid m} A_j(p).
\]
In $P$ set the divisibility indicators at $i,j$ to zero, calling the result $P_{ij}$. If both tests hold then $P=P_{ij}$ and $Z_j=S$, since row primes are at most $X^{10^{-14}}$. By nonnegativity and $T_i(n)\ge X$,
\[
  P^2 I_i B_j \le I_i\,\frac{\log T_i(n)}{V}\,\frac{P_{ij}^2 Z_j^2}{S^2}.
                                                               \tag{2}
\]

The harmonic sum through $X^R$ before imposing squarefreeness differs from $\rho'RV$ by at most $k^4$ by [the harmonic argument](../../g39/Price.md). The relative loss from square factors is at most $\sum_{a>Z}a^{-2}$ by removing a square, where $Z$ is the wheel cutoff. The bounds on $\rho'/\rho$, $k^4/(\rho' V)$ and $Z$ give $S\ge(1-10^{-8})R\rho V$.

## Transfer with a single prime

Use the [compatible-mark calculation](Family.md) on the right side of (2). After expanding $P_{ij}^2 Z_j^2/S^2$ every selected product is squarefree with exponent at most $.025+2R=.499$ and coprime to $W'$. A selected prime cannot be assigned two different roots. Compatible assignments on labels other than $i$ each give one unit class for $T_i$ modulo $F_i q$, $F_i=(D/c_i)W$. The entire modulus fits the level $x^{.4995}$ of (3) in Removal at either endpoint $x$. For each product $q$ the sum of absolute coefficients over assignments is at most
\[
  (1+V)^{2k+2}\tau(q)^{2k+8}.
\]
Indeed assign the selected primes to nonempty subsets of the four rows at cost at most $16^{\omega(q)}$, and to at most $k$ coordinates per short row and prime. Unselected primes contribute reciprocal factors, at most a harmonic sum per coordinate after dropping restrictions. Also $S\ge1$. This is within the $16k$ allowance in Family. After dividing by $N_0 I^k V$, the endpoint errors for one pair are bounded by $10^4 DW\exp(-.3 V^{.1})<10^{-8}d^2$, using $I\ge1$, $d\ge35/k$ and the scale bounds of Removal.

The main term for (2) is
\[
 \frac{\mathbb E_i (P_{ij}^2 Z_j^2)}{I^k\rho V S^2}.
\]
Here $\mathbb E_i$ is a finite product calculation. At a selected prime $p$, each root except $i$ has probability $1/(p-1)$, with different roots disjoint. Distinct primes use independent residues. This reproduces $1/\varphi(q)$ after expansion. It is used only for the main term supplied by the discrepancy estimate.

## Overlap in the square

One must allow primes shared by $Z_j$ and the unmarked coordinates of $P_{ij}$. Write $u$ for a row on the $k-2$ ordinary coordinates. Summing out the two omitted coordinates gives a nonnegative coefficient at most $J^2\prod_l y(u_l)$. Thus $P_{ij}Z_j$ has rows $(u,m)$ with the same bound. At each prime the states are
\[
 1,\qquad A_l\ (l\ne i),\qquad A_l A_j\ (l\ne i,j).
\]
The last state is an overlap. States at all primes specify the row uniquely. Let $G$ be the matrix of expectations of products of two local states. Its absolute row sums are bounded respectively by
\[
  1+100k/p^2,\qquad (1+100k/p)/p,\qquad 100k/p^2 .
\]
Indeed $\mathbb E_i A_l=-1/(p(p-1))$, $\mathbb E_i A_l^2=1/p^2+(1-2/p)/(p-1)\le 1/p$ and for $l\ne t$,
$A_l A_t=(A_l+A_t)/p-1/p^2$. The absolute mean of a cross product is at most $3/p^2$. The absolute expectation of a cross state times any state is at most $6/p^2$ by summing separately the two roots and their complement. There are fewer than $2k$ states.

Tensor the matrices and use $2|ab|\le a^2+b^2$ on coefficient products. This bounds the expectation by the sum of squared coefficients times the absolute row sums. Use $(1+100k/p)/p$ when a prime occurs once and $100k/p^2$ when it occurs twice. All inactive factors together cost at most $\exp(100k\sum_{a>Z}a^{-2})$. Fix $m$ and extract $\prod_{p\mid m}(1+100k/p)/p$. On ordinary selections dividing $m$ the extra factor over $1/p$ is bounded by $100k$. All other ordinary selections have factor $1+100k/p$. Dropping cuts and collisions for an upper bound, their combined cost over the $k-2$ coordinates is at most
\[
 I^{k-2}\exp\left(100k^2\sum_{a>Z} a^{-2}\right)
 \prod_{p\mid m}(1+100k^2/p).
\]
Expand each surcharge and remove the selected primes from their ordinary coordinates. Monotonicity of $y$ bounds the remaining sums by $I$ and there are at most $k$ choices of owner per surcharge. Finally remove surcharge primes from $m$ as well. The reciprocal sum over $m$ including both factors is bounded by $S\exp(300 k^2\sum_{a>Z}a^{-2})$. Thus
\[
 \mathbb E_i(P_{ij}^2 Z_j^2)\le(1+10^{-8})J^4 I^{k-2}S.
\]
The main term divided by $d^2$ is at most $(1+10^{-8})/((1-10^{-8})R)$. Adding $10^{-8}$ gives (1).

## Credit and what is still needed

For every positive integer $l$, $(l-14)(l-15)\ge0$, or $1/l\ge(29-l)/210$. Pay each hit $1/L_g$, with zero earned by an empty group. These payments respect capacity. The exact gain over the linear estimate is
\[
 210\left\langle\sum_{g:L_g>0}C_g/L_g\right\rangle
 =29H-K+\left\langle\sum_{g:L_g>0}
       C_g(L_g-14)(L_g-15)/L_g\right\rangle.
\]
By the single-prime estimate $H\ge.99999T$. The upper bound in [G41's harmonic calculation](../Theorem.md) is below $35.122$ by $\ell<2831$. Thus $K/H\le 1+4.22(35.122)/(11\cdot .99999)<14.47422$. The [exact arithmetic check](rw/floor.rw) yields the stated lower bound even on dropping the nonnegative last term.

For the best split, replace $L_g$ by $C_g$ and take 11 and 12. Write $J_C=\langle\sum_g C_g^2\rangle$ and $D_m=\langle\sum_{g:C_g>0}(C_g-m)(C_g-m-1)\rangle$. Then 0.086 is equivalent to $J_C-D_{11}\le 11.648 H$. Let $B$ be the total of the right sides of (2) over ordered, distinct same-group labels with brackets. The nonnegative difference $E=B-(J_C-H)$ counts the excess of this square over the actual prime pairs. It includes every composite partner passing the sieve and the unused part on excluded partners. A sufficient new target is
\[
                  E + D_{11}\ \ge\ 2.827 H.
\]
Indeed $B/H\le 4.22(35.122)/(11\cdot .99999)$ by the same proof, and $J_C-D_{11}=H+B-E-D_{11}$. The summands can overlap as functions of the sample. Their exact values add by this identity.

An alternative uses $J_C\le14.475H$ directly. With $m=14$ the desired inequality follows from $D_{14}\ge3.535H$. Each group with exactly one prime hit contributes 182 before weighting. Consequently it suffices to show that at least $101/5200$ of the weighted prime hits are the sole prime of their group at their argument. More generally a hit in a group of size $c$ contributes $(c-14)(c-15)/c$ to this test. Neither the single-prime input nor the square estimate proves the required gain.
