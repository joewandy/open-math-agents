# Composite scores forced by a prime in a distant group

**Conditional paper result on the common progression.** Let $I_i$ indicate a prime, let $F_i$ denote the two-or-three-prime score $F_{23}$ in [Coupled §2](../../direct/Coupled.md), and put $D_i=I_i+F_i$. Use its original brackets $\langle f\rangle=\sum_n P(n)^2f(n)/(N_0 I^k)$ and $d=J_1^2/(\rho VI)$. In this note $D_i$ is a score and $D_{\rm slope}$ is the integer appearing in the forms. For any two distinct labels write
\[
 q=\langle I_i I_j\rangle/d^2,\quad
 x=\langle I_i F_j\rangle/d^2,\quad
 y=\langle F_i I_j\rangle/d^2,\quad
 z=\langle F_i F_j\rangle/d^2.
\]
Then the one-label distribution and sieve inputs below imply
\[
\begin{aligned}
 2.73956 &\le x+q,\ y+q \le 4.130052,\\
 7.2305  &\le z+x,\ z+y \le 9.5914,\\
 10.8824 &\le z+x+y+q \le 12.8506,\\
 3.24040+.86285397 q &\le z\le 6.83760+.95946696 q.                 \tag{1}
\end{aligned}
\]
At a group difference of 3 through 8, **failure of prime separation gives $q=0$ exactly**. Thus every far partner of a prime has weighted $F_{23}$ score at least $2.73956d^2$ in the joint bracket. On the one-label bounds of [Pairs](../../direct/Pairs.md), $\langle I_i\rangle\le1.00001d$ and $\langle F_j\rangle\le2.444032\cdot1.00001d$. Dividing the joint bound by the first marginal yields more than 1.12 times the second marginal. This comparison uses the given bracket normalization, without a further division by $\langle1\rangle$.

The far-pair bound $z\le6.83760$ is below the $7.10$ in the [projected sufficient condition](../../pair/projection/README.md). That condition concerns **same-group** pairs, where $q$ can be positive. The estimates here leave separation open.

## 1. Using one full factorization in either direction

All single-label and distribution inputs are those of [Coupled §§1–4](../../direct/Coupled.md) and the [complete product switch §1](../../pair/switch/README.md). They require review and formal proof. We keep the [common reservation](../../alternate/reserve/Removal.md), the original eleven groups and both short rows throughout. The only distribution estimates used are for one prime or one full product in prescribed classes. No joint independence assumption, spectral estimate or generalized Riemann hypothesis enters the argument.

Use bins $(a/65,(a+1)/65]$ of $\log_X p$. A key $(a,b)$ has survival threshold $X^{a/65}$ and an ordered nondecreasing tuple of bin indices $b$. Its value $K_{a,b}$ is zero unless the integer is squarefree with every prime above that threshold. Otherwise take the product, over the bins, of the binomial counts selecting the indicated multiplicities. Write $B=\sum c_{a,b}K_{a,b}$. The certificates for (1) have $a=4$ or $5$, indices at least $a$, and
\[
                         a+\sum_{i\in b}(i+1)\le30.
\]
All powers in these mark selections are above the short row support and the possible reserved prime. The empty key at a given cut has value one on a prime.

For each cut use $U_a$ from [the switch verifier](../../pair/switch/verify.py), with $512$ subdivisions, grid 640 and the one-root recursion at 55 iterations. Put $U(B)=\sum_a U_a(B_a)$ by summing the cuts separately, and $L(B)=-U(-B)$. These prices include $2\cdot10^{-7}$ times the absolute volume and $10^{-8}$ per cut. Each cut is checked to have absolute volume below 100.

Here are the transfer details needed with **signed** $B$. For an anchor $A_i$ equal to $I_i$, $F_i$, or $D_i$, write $\mu_A$ for the unrestricted integral of its factorization in $J_i$, measured in units of $|J_i|/V$. The prime integral uses $1/\xi$ at $\xi=\log_X t$, within $10^{-30}$ of one. The two- and three-slot mass enclosures of [Coupled §4](../../direct/Coupled.md) and [the pair checker](../../direct/checks/pair.py) give $2.44073\le\mu_F\le2.444032$, with room for adding the prime endpoint error. Then $\langle A_i B_j\rangle/d^2$ lies between $\mu_A L(B)$ and $\mu_A U(B)$ up to the small allowances in (2) below. Specifically:

* In the original progression $c_iT_i-c_jT_j=h_i-h_j$. Divisibility $t\mid T_j$ away from $W'$ forces $T_i\equiv(h_i-h_j)c_i^{-1}\pmod t$. The class is a unit by the [form construction](../../../g39/Setup.md). The same statement holds for all ordinary roots different from $i$. Distinct roots at the same prime are incompatible. For each compatible selection the fixed progression and all these conditions give one reduced class for the full $T_i$ by the Chinese remainder theorem.
* First sieve survival omitting the reservation, using [Survival](../../bias/Survival.md) and [Coupled §3](../../direct/Coupled.md). Choose the upper or lower recursion according to the sign. The local mark factor is $1/(p-1)$ in the unit classes of the anchor. The support including the original rows, small blocks, selected marks, remaining sieve and fixed progression costs at most $.025+.00008197+.474+.00001<.4993$. The cut condition above gives a remaining sieve index at least 640. The reciprocal-product normalization at cut $a$ is the one at 4 scaled by $4/a$ with the endpoint allowance of the switch. The kernel bounds and cell convolution estimates apply separately at each cut. The proof for the first anchor is linear in its unrestricted mass. For signed terms keep that same mass until the signs have been combined, then substitute its lower or upper endpoint according to the sign of the resulting price.
* For a product at the anchor use [Short (2)](../../bias/Short.md) by the proof in the complete product switch. This also applies below to the switched excess with two through sixteen slots. Every slot exceeds $X^{4/65}$ and a split after one slot leaves another at least that large. The weights are constant on bin multisets. At most $16\cdot64^{16}$ ordered bin assignments, absolute weight at most $10^6$, two cuts, $216$ keys and $5!$ orderings fit the same saving. For a moving modulus the assignment factors for the short rows, blocks and marks are absorbed by $\tau^{16k}$ in Short. Thus after normalization the distribution error is below $\exp(-.1V^{.1})$ at the original cutoff. The unrestricted replacement, repeated-slot removal and nonunit estimate use the bounds in [Coupled §4](../../direct/Coupled.md) with this same fixed number of bins. In particular, for a nonnegative anchor one obtains the upper bound with its unrestricted **upper** integral times $U(B)$ when $U(B)>0$. When a lower bound is required use the other direction on the same complete count.
* Finally zero the sieved expression at repeated factors and at divisibility by the reserved prime. This is valid in either direction by the absolute correction in [the switch §1](../../pair/switch/README.md). A repetition away from the reserved prime on a surviving value uses a prime above $X^{4/65}$, and the pointwise bound on $P^2$ and the square tail suffice. At a reserved hit, bound the anchor by $10^6$ times survival through $X^{10^{-8}}$ and use the ordinary extra-root estimate there. At most $2\cdot2^{16}$ per cut times $10^6$ is harmless since $p_*>k^2$ and $d>35/k$. No prime estimate at a modulus containing the reservation is used.

## 2. Charging the excess at the other label

To prove a lower bound on $\langle A_i(\sigma F_j+c I_j)\rangle$, choose $\sigma=1$ or $-1$ and a signed test $B$ with $B(\text{prime})\le c$. On squarefree composites above the cut $4/65$ put $E=(B-\sigma F)_+$ and put zero elsewhere. Then
\[
                        \sigma F+c I_{\rm prime}\ge B-E.
\]
For $F_{\rm all}$ use the original signed score instead, which has zero positive excess after the squarefree and reserved-prime correction. The [checker](check.py) gives an upper integral $R_E$ for each excess by the vertex bound of [Coupled §4](../../direct/Coupled.md). It enumerates all 101,287 sorted profiles, including 21,580 upward boundary profiles, and checks the ordered multiplicities for each length and slice. The slice volume includes $65\cdot10^{-30}$ for upward endpoint movement. Lengths above sixteen cannot occur. The computed excess is below $10^6$ pointwise, including the boundary profiles.

For $A_i=I_i$ keep $E_j$ as the complete product and use the partner square of [Coupled §4](../../direct/Coupled.md) on $i$, costing $4.22(R_E+10^{-8})$. For $A_i=F_i$ or $D_i$ use a new cover $G_i$ on that side. Take the last polynomial of [joint.jsonl](joint.jsonl) with $10^{-6}$ added to the empty key at cut 4. On a prime $G\ge1$. On every enumerated composite $G-F\ge88\cdot10^{-8}$, and elsewhere $D=0$ and $G=0$. This gives
\[
                 0\le A_i E_j\le G_i E_j,\qquad U(G)<4.232.
\]
Apply §1 to the **full** $E_j$ with the sieved $G_i$, reversing the congruence of §1. The resulting lower bound is
\[
 \frac{\langle A_i(\sigma F_j+c I_j)\rangle}{d^2}
 \ge \mu_A L(B)-K_A(R_E+10^{-8})-\delta_A,                             \tag{2}
\]
where $(K_I,\delta_I)=(4.22,10^{-6})$ and $(K_F,\delta_F)=(K_D,\delta_D)=(4.232,10^{-5})$. In the first case replace $\mu_I$ by one and in the last replace $\mu_D$ by $1+\mu_F$. The extra $\delta_A$ covers those endpoint replacements, the additive errors of §1 in both applications and the switched estimate. After the volume allowances, the signed transfer terms of the complete product switch §1 are at most $10^{-12}$ per cut in addition to the $10^{-12}$ integral padding. For a prime the transfer allowances of Coupled already occur in $U_a$. Even with the two anchor parts and an absolute price of 400 per cut these additional changes fit $\delta_A$. This argument needs control of $E_j$ with the **short cover** at $i$. Multiplying unconditional means of $A_i$ and $E_j$ would skip the switched estimate.

## 3. Numerical constraints

Each entry of a coefficient file is $[a,b,10^8c_{a,b}]$, with a separate polynomial on each line. The [record](check.txt) lists preliminary signed prices, excess integrals and final lower bounds. Its last three numerical columns give (2) for anchors $I,F,D$ in that order. The following entries are rounded outward. All have the original divisor $d^2$.

| Test on $j$ | Anchor $I_i$ | Anchor $F_i$ | Anchor $D_i$ |
|---|---:|---:|---:|
| $F_j+I_j/11$ | $\ge .29025$ | $\ge .78308$ | $\ge 1.12527$ |
| $F_j+2I_j/11$ | $\ge .57958$ | $\ge 1.55570$ | $\ge 2.23342$ |
| $F_j+I_j$ | $\ge 2.73956$ | $\ge 7.2305$ | $\ge 10.8824$ |
| $F_j+I_j$ | $\le 4.130052$ | $\le 9.5914$ | $\le 12.8506$ |
| $F_{{\rm all},j}+I_j$ | $\ge 3.29814$ | $\ge 8.04988$ | $\ge 11.34803$ |

The three prime-anchor lower tests on $F$ come from [lower.jsonl](lower.jsonl). The prime-anchor upper test is [Coupled (1) and §§3–4](../../direct/Coupled.md) for a single ordered pair, using the upper costs $3.95103$ and $.179023$ before rounding the combined cost. The latter sum alone would give $4.130053$. Use the [unrounded costs](../../direct/checks/coupled.txt), which give $4.130051504362<4.130052$. The first four rows of [joint.jsonl](joint.jsonl) supply the two other lower tests and the negatives of the two upper tests in reverse order. For the last row of the table the signed score is taken directly from [marks.json](../../direct/checks/marks.json).

The two polynomials in [contrast.jsonl](contrast.jsonl) give
\[
 z+.86285397y\ge6.8040346717,\qquad
 z+.95946696y\le9.4661089187.
\]
Insert the upper bound on $y+q$ into the first and the lower bound into the second to obtain the last line of (1). Exchanging $i,j$ gives the same constraints with $x$ in place of $y$.

## 4. What can a free prime coefficient buy?

The lower test giving $2.73956$ was fitted allowing the value at a prime to vary freely. The chosen polynomial has value one there. Increasing the prime value also increases the cost of some semiprimes with two invisible factors. A finite certificate shows that **even an unrestricted prime value cannot give 3.35 by this method**.

Specifically allow all 515 keys with $4\le a\le30$, entries at least $a$ and $a+\sum_{i\in b}(i+1)\le30$. Allow arbitrary real coefficients and pay the same separate signed one-root prices as in §1, even dropping the additional transfer penalties. Price the excess by $4.22$ times the upper vertex integrals. This is a statement about that finite rule. It does not require claiming an arithmetic transfer for every enlarged key.

Write $l_k,u_k$ for the lower and upper price of key $k$, before additional penalties, and $\mu_s^+$ for the upper integral of profile $s$. The checker verifies a nonnegative vector $w_s$ on **composites alone** such that
\[
  w_s\le4.22\mu_s^+,\qquad
  l_k\le\sum_s w_s K_k(s)\le u_k,\qquad
  \sum_s w_s F(s)<2.74530 .
\]
For every $B$, the signed lower price is at most $\sum_s w_s B(s)$ by the key inequalities, and the charged excess is at least $\sum_s w_s(B(s)-F(s))_+$. Their difference is at most $\sum_s w_s F(s)$. This proves the ceiling even without a condition on $B(\text{prime})$.

The [certificate](cap.json) uses the 79,707 interior profiles in the checker's order and zero boundary weights. For the 13,026 set bits of its hexadecimal mask take $4.2$ times the Jensen mass of [the continuous grid (2)](../../direct/model/README.md), rounded down to $10^{-15}$. Another 173 weights are given as indexed integers in the same units. All key constraints have margin above $4.88\cdot10^{-8}$. The numerical search used linear programs for the moment intervals and profile caps. Only the fixed rational verification is used here. These weights have no claimed common argument or simultaneous arithmetic law. A different switching rule or more joint information could exceed this ceiling.

Reproduce the complete exact check from the checkout with

    bash g41/wide.sh - <g41/joint/shift/check.py | cmp - g41/joint/shift/check.txt
