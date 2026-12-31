# From one successful distance to many disjoint pairs

This section gives an additional **paper deduction using the estimates inside Chen's proof**. It cannot be obtained by simply invoking the existence conclusion of Proposition 4.7 at a shorter interval. It is separate from the translate argument in [Spacing](Spacing.md).

Use the notation there and put $T=D^{1/4}=L^{1/80000000}$. For each allowed set of 63 points there is one positive distance $d$ and a collection of

```math
Q=\lfloor U/L^{1100}\rfloor
```

pairs with all sites and prime labels distinct in the collection. For every pair the same distance works and

```math
(1-2/T)U\le dz,\quad d(z+1)\le(1+5/T)U,\quad
        Kp,Kq>eU,\quad K\,K!<\min(p,q).                         \tag{1}
```

Here $p\mid z,\ q\mid z+1$ are primes and $K$ is one common cofactor bound for this collection. Since $5/T<10^{-5}$, (1) also gives (2) in Spacing with this value of $Q$.

## Placement to higher accuracy

Use the [G22 placement proof](../g22/windows/supply.md), §§1–3, with intervals $[Sx_i,Sx_i+S/T]$ and the original single translate $0<u\le CH^{1953}$. We check the change in its probability bound. With $S=L^{1/6000000}, H=65DS$, the lower bound $m=S/(2TC)$ for choices per coordinate gives

```math
\log m\ge(1/6000000-1/80000000)\ell-3000001\ge\ell/10^7,\quad
 \log(H/m^2)\le-\ell/40000000.
```

This uses $\ell\ge10^{14}$. The two small terms in the union bound are still below $10^{-15}$ each. The product bound $K=\operatorname{lcm} c_i<L^{.027}$ is unchanged. All differences divide the corresponding two entries. For the distance $d$ between any two labels, $|\Delta/S-d|\le1/T$.

Again take $X=SU/K,\ V=\log X,\ A_i=K/c_i,\ f_i(n)=A_i n+1$ and $W_0=\operatorname{lcm}(\operatorname{rad}K,H_0)$ with $H_0$ as in Spacing. Chen's (4.5) holds and $W_0<V^{.05}$. Our parameter interval is now

```math
X<n\le (1+\eta)X,\qquad W_0\mid n,\qquad \eta=1/T.
```

In particular $1/V<\eta<10^{-4}$ and $\log V\ge\ell-1$.

## Checking the shorter interval

Use [Chen v2, §4](https://aixiv.online/html/2612.03514v2), specifically Proposition 4.4, Lemmas 4.5–4.6, the weights (4.13)–(4.14) and the proof of Proposition 4.7. [The G22 source audit](../g22/windows/sieve.md) records the external analytic inputs and our treatment of the displayed numerical errors. The following checks state where the change of length enters.

1. Proposition 4.4 defines $E(q)$ by a supremum over **both endpoints** between $X$ and $Z_X$. The new prime interval $(A_iX+1,A_i(1+\eta)X+1]$ is inside the old one. The error sums (4.8) and (4.9) apply with no change or factor of $T$. For the prime main term (4.2) at the two ends gives absolute error at most $5A_iX/V^5$, at most $10^{-7}A_i\eta X$ since $\eta>1/V$. The logarithm of each form is still at most $(1+10^{-7})V$.
2. The weights, their support, the main quadratic forms and their estimates do not depend on the sampled length. Write $R=X^{.249}$. We use

```math
w_n=\Big(\sum_{\mathbf d:\ d_i\mid f_i(n)}\lambda_{\mathbf d}\Big)^2 .
```

The coefficients are real, $|\lambda_{\mathbf d}|\le V^{66}$. Their nonzero support has square-free product at most $R$, coprime to $W_0$. Step 2 of the cited proof bounds the absolute errors by $XV^{-100}$ for the total weight and $XV^{-100}/\phi(A_iW_0)$ for each logarithmic prime moment. The residue count has the new main length $\eta X$ and the same rounding bound of one. The weighted prime errors use precisely the uniform estimate in item 1.
3. Let $P$ be the excluded prime in that proof and use a factor of 1 in place of $1-1/P$ if none is excluded. Otherwise $P>10^{12}$. Put

```math
\widetilde L_R=.249V(1-1/P)\phi(W_0)/W_0\ge .2V^{.95},\qquad
 \mathcal N=\eta X\widetilde L_R^{63}/W_0.
```

The polynomial replay gives $I(F)>2^{-405}$ and $63J(F)/I(F)>4.02$. Hence $\mathcal N I(F)\ge .2^{63}2^{-405}X V^{58.8}$, so the absolute errors remain below $10^{-8}$ in the normalized estimates, even before the extra division by $V$ in the prime moments. With one allowance for **each** of 63 labels, the lower margin is still

```math
.249(1-10^{-12})(1-10^{-7})(4.02-63\cdot10^{-6})
 -63\cdot10^{-8}-(1+10^{-7})(1+10^{-6}+10^{-8})>.0009 .
```

Consequently

```math
\sum_n\left(\sum_{i:f_i(n)\ {\rm prime}}\log f_i(n)
                 -(1+10^{-7})V\right)w_n
       \ge .0009\,V\mathcal N I(F).
```

The summand is nonpositive unless at least two labels hit, and at most $64V w_n$ always. Thus the successful $n$ carry weight at least $X V^{58}$. Here the reserve in the exponent is $0.8$, more than enough at $\log V\ge10^{14}-1$.

## An elementary extraction bound

We adapt the short-support fourth-moment argument used in [Sloan's day 27 discussion](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md#L177-L201). Here every coefficient is bounded in absolute value and we keep the explicit dimension 63. No signed cancellation estimate is used.

On expanding $\sum_n w_n^2$, the joint least common multiple $h$ of a contributing quadruple is square-free and at most $R^4=X^{.996}$. Every prime dividing $h$ lies outside $W_0$. The roots of all 63 forms are distinct there, since $A_i-A_j=K/\operatorname{lcm}(c_i,c_j)\mid K$ for $i<j$. Each such prime chooses one coordinate and a nonempty subset of the four copies. Thus at most $945^{\omega(h)}$ compatible quadruples give $h$, where $\omega(h)$ counts prime divisors. They impose one residue class modulo $h$ apiece. Dropping the $W_0$ progression gives at most $2X/h$ integers. Therefore

```math
\sum_n w_n^2
          \le 2XV^{264}\prod_{p\le R}(1+945/p)
          \le 2XV^{264}(60V)^{945}\le XV^{1210}.
```

For the middle bound compare $\prod_{p\le R}(1-1/p)^{-1}$ to the Euler product at $1+1/\log R$. The log of the ratio to the truncated product at the latter argument is at most $\sum_{p\le R}\log p/((p-1)\log R)\le4$, by $\lfloor R/p\rfloor\ge R/(2p)$ in $\log(\lfloor R\rfloor!)$. Use $\zeta(1+1/\log R)\le1+\log R\le V$ and $e^4<60$. The final constant is absorbed since $\log V$ is so large.

Cauchy–Schwarz gives at least $X V^{-1094}$ successful integers. One common pair of labels accounts for at least a $1/1953$ share. Use the corresponding formulas in Spacing. Each prime label increases strictly with $n$, and the two labels differ for a given $n$. Greedily retaining disjoint primes loses at most a factor of three. There are at least $U/L^{1100}$ choices left since $X\ge U/L^{.027},\, V\le2L$, and $3\cdot1953\cdot2^{1094}<L$.

Finally $SU<Kn\le(1+1/T)SU,\ c_j\le K<SU/T$, and the relative error in the difference is at most $1/T$. These give the position bounds in (1). Also $Kp,Kq>SU>eU$, $K^2K!<U$, and both primes exceed $\sqrt{2U}$, so no sites coincide. This proves (1). The exponent 1100 is a convenient loss from explicit inequalities. No optimality is asserted for it.
