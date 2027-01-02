# Averaging the G41 arithmetic samples

**The credit estimate is open.** The reduction below merges all legal intercepts and wheel classes at fixed shifts. A prime and any compatible short list of marked divisors have the same main term on every member. A shift-dependent choice of which divisors to mark needs a pointwise argument or more arithmetic information to improve the estimate.

The notation is from G41's Theorem.md and alternate/reserve/Removal.md. The scale bounds, the one-prime and total mass bounds, and the filtered estimate (3) in Removal are paper inputs here. All samples use the same omitted prime, if present.

## The entire intercept family

Fix a legal tuple of shifts and let
\[
 R=\prod_{p>2k,\ p\mid D}p,\qquad Q=D/R .
\]
At small primes the intercept is zero modulo $p^k$. At each $p\mid R$ exactly one edge $i,j$ has equal residues, with $p^a\parallel h_i-h_j$. The intercept must be $-h_i$ modulo $p^a$. These requirements specify one $u_0$ in $[1,Q]$. Among $u=u_0+Qt$ for $0\le t<R$ there are exactly two forbidden digits of $t$ modulo $p$, those giving $u\equiv-h_i,-h_j$ modulo $p^{a+1}$. Indeed $Q/p^a$ is a unit, the two forbidden values differ modulo $p^{a+1}$, and all other vertices are already units modulo $p$. The number of legal intercepts is $L=\prod_{p\mid R}(p-2)$. On every legal choice $c_i=\gcd(D,u+h_i)=\gcd(Q,u_0+h_i)$.

For each legal $u$ the number of wheel classes avoiding every root is
\[
 B=\prod_{p\mid D}p\prod_{p\mid W,\ p\nmid D}(p-k).
\]
At a prime dividing $D$ the original forms avoid zero automatically. Elsewhere in $W$ their roots are distinct.

For $n$ in a legal class make the change
\[
 r=Rn+t,\qquad V_i(r)=\frac{Qr+u_0+h_i}{c_i}=T_i(n).
\]
The disjoint union over all $(u,b)$, where $b$ is the wheel class, becomes exactly the integers
\[
 R(\lfloor2.997X\rfloor+1)\le r<R(\lfloor2.999X\rfloor+1),\qquad
 \gcd\left(W,\prod_i V_i(r)\right)=1.
\]
For the converse, divide by $R$ to recover $n,t$. At a prime dividing $R$, a forbidden digit gives zero at one of the two incident forms, so $t$ is legal. The class $b$ is then $n\bmod W$. The number of allowed classes of $r$ modulo $W$ is $LB/R$ since the two endpoint forms at each $p\mid R$ now have two distinct roots and all other forms there are units. The averaged weight is $P(r)^2/(LB N_0 I^k)$ with the original short polynomial evaluated on $V_i(r)$.

On the slice $V_i(r)=p$ prime,
\[
 p\equiv (u_0+h_i)/c_i\pmod{Q/c_i},\qquad
 V_j(r)=\frac{c_i p+h_j-h_i}{c_j}.
\]
Thus the intercept and wheel do not randomize a partner once the anchor and shifts are fixed. Uniform counting measure on the merged interval would drop the weight that gives the prime mass near 35.

## What short tests can price

Return to one original sample and put $F_i=(D/c_i)W$. Mark a squarefree product $d$ coprime to $W'$ by assigning each prime $q\mid d$ to a label $j\ne i$ and requiring $q\mid T_j(n)$. These conditions select exactly one unit class for the prime $T_i(n)$ modulo $F_i d$. Every added root is distinct from the anchor root. Conflicting assignments of a prime to different labels select nothing.

The length of the image interval is $N_0 F_i$ and $\varphi(F_i)=\rho F_i$. For the prime count weighted by $\log T_i$ the main term on compatible marks is therefore
\[
                      \frac{N_0}{\rho\,\varphi(d)} .
\]
There is no dependence on $u,b$ or on the chosen labels in this expression. The statement holds separately at each legal shift tuple with its own $N_0,X$. An average giving tuples equal weight must normalize each sample before mixing them.

Here is a quantitative version. Consider a signed score $D_i$ made from linear combinations of such marked indicators with product at most $X^{.474}$. For each product $m$ allow total absolute coefficient over its assignments at most $(1+V)^{10k}\tau(m)^{10k}$. Scores can depend on the fixed sample. Expand $P^2(D_i-.08601)$ on prime anchors and collect coefficients $\alpha_{i,d,\ell}$ with $\ell$ the compatible label assignment. The anchor has no selected short divisors. Dropping the restrictions on the unselected reciprocal factors in each $P$ costs at most $(1+V)^k$ by the harmonic bound. For each selected support there are at most $k^{\omega(d)}\le\tau(d)^k$ assignments in $P$. The three supports can each be chosen among divisors of $d$. Hence
\[
 d\le X^{.499},\qquad
 \sum_\ell|\alpha_{i,d,\ell}|\le(1+V)^{16k}\tau(d)^{16k}.
\]
This estimate also covers the extra constant on the empty support.

At either endpoint $x$, put $u_x=\log x$. All $F_i d$ avoid the reserved prime and are at most $x^{.4995}$. For the capped prime discrepancies $E'_x$ in Removal, equations (3) and (4) there give by Cauchy
\[
 \left(\sum_d\tau(d)^{16k}E'_x(F_i d)\right)^2
 \le 4u_x x^2 \exp(-.8 u_x^{.1})(1+u_x)^{2^{32k+1}} .
\]
Here the sum is only over allowed $d$, and $d\mapsto F_i d$ is injective. Since $\log V>2\cdot10^7 k^2$ and $V\le u_x\le 1.000001V$, multiplying the square root by $(1+V)^{16k}$ costs at most $x\exp(-.3 V^{.1})$ in total. Indeed the logarithm of all polynomial losses is bounded by $(2^{32k+1}+32k+10)(1+\log V)<.1 V^{.1}$. Summing both endpoints and all labels, then dividing by $N_0 I^k V$, costs at most
\[
             10^4 k DW\exp(-.3V^{.1})<10^{-6}
\]
using $I\ge1$ and the bounds on $\log(10D),\log W$ in Removal.

Write $\langle\cdot\rangle$ for the original normalized $P^2$ sum, $H$ for the prime mass and $C_g$ for the actual prime count in group $g$. A sufficient pair of conditions is
\[
 \begin{split}
 D_i(n)&\le 1/C_{g_i}(n)\quad\text{when }T_i(n)\text{ is prime},\\
 \sum_{i,d,\ell}\frac{\alpha_{i,d,\ell}}{\varphi(d)}&\ge0 .
 \end{split}
\]
In fact pay each prime $D_i(n)\log T_i(n)/(1.000001 V)$. This satisfies the group budget even when $D_i$ is negative. The mean total payment is at least
\[
 \frac{.08601 H-10^{-6}}{1.000001}\ge .086 H
\]
by $H\ge .99999(35)$ and $\log T_i\ge V$. The first condition could use the larger count of labels in the group with no prime factor through $X^{.34}$ in place of $C_g$. Every such value is prime or has exactly two prime factors counted with multiplicity, since $3(.34)>1.000001$. No score meeting both conditions is known. In particular the main term alone cannot justify the pointwise bound on actual values.

## Using the observed prime counts to improve a signed score bound

This is a separate route to separation. It uses an unconditional marginal for negative scores and the mixed moment of the count and the signed score. It does not assume that a triple chosen after seeing the data is independent of the short marks.

Let $S_i$ be any real score equal to one on primes. Write $Y_g=\sum_{i:g_i=g}S_i$, $N=\langle\sum_i(-S_i)_+\rangle$, $U=\langle\sum_i S_i\rangle$, $m=\langle1\rangle$. Use the vector $C=(C_g)_{g=0}^{10}$ of actual group counts. Let $A$ be the symmetric circulant matrix of the energy in alternate/score/Rule.md. Its first row is $(308,66,-11,-110,-55,-44,-44,-55,-110,-11,66)/308$. Write
\[
 V_Y=\langle Y^\top A Y\rangle,\qquad
 D_Y=\langle Y^\top A C\rangle,\qquad
 J_C=\left\langle\sum_g C_g^2\right\rangle .
\]
The matrix is positive semidefinite by the sum of squares in that source. These quantities refer to the same argument and weight throughout.

Suppose no separated pair occurs. Choose a triple $B$ containing every occupied group at each argument. The sum of scores on $B$ plus the negative part from all labels dominates the number of primes. For any $b\ge0$ apply the window inequality in Circle.lean to the vector $a(Y+bC)$ for $a>0$. The triple contains all of $C$, so subtracting $b\sum_g C_g$ from its sum is exact. Divide by $a$ and average to get
\[
 H\le\frac3{11}U+N-\frac8{11}bH
 +\frac{a}{16}\big(V_Y+2bD_Y+b^2\langle C^\top A C\rangle\big)
 +\frac{5.627m}{a}.
\]
For the three counts $x,y,z$ in the triple,
\[
 C^\top A C=x^2+y^2+z^2+\frac{3}{7}y(x+z)-\frac1{14}xz
 \le(1+3\sqrt{2}/14)(x^2+y^2+z^2).
\]
The last step uses $x+z\le\sqrt{2(x^2+z^2)}$ and the arithmetic-geometric mean inequality. Thus for any $Q\ge(1+3\sqrt2/14)J_C$, taking the infimum over $a$ gives
\[
 \boxed{H\le\frac3{11}U+N-\frac8{11}bH+
 \sqrt{\frac{5.627m}{4}\left(V_Y+2bD_Y+b^2Q\right)}.}
\]
This only needs one mixed moment beyond the usual signed score test and an upper bound on the within-group second moment. For short divisor scores of support $.474$, the energy $V_Y$ uses total exponent at most $.025+2(.474)=.973$ before the fixed modulus. The mixed term uses one prime and exponent at most $.499$. The negative part $N$ needs the unconditional full profile of a single label.

To optimize this test put $p=8H/11$ and $K=5.627m/4$. If $Q>0$, $KQ>p^2$ and
\[
 b_*=\frac{p}{Q}\sqrt{\frac{V_Y-D_Y^2/Q}{K-p^2/Q}}-\frac{D_Y}{Q}\ge0,
\]
the last two terms at $b_*$ equal
\[
 \frac{pD_Y}{Q}+\sqrt{(K-p^2/Q)(V_Y-D_Y^2/Q)}.
\]
This follows by completing the square in $b+D_Y/Q$. The radicands are nonnegative by Cauchy for the energy and the stated hypotheses. If $b_*<0$ use $b=0$. The boxed inequality itself needs none of these extra conditions. When working with upper bounds for $V_Y,D_Y,Q$ it suffices to substitute them at one chosen nonnegative $b$.

For a numerical check of the scale only, set $H=T=35$, $m=1$, $D_Y=T$, $V_Y=2.55T$ and $J_C=T+4.22T^2/11$. Then $657<Q<660$ for $Q=(1+3\sqrt2/14)J_C$. The last two terms divided by $T$ are between $.320$ and $.321$ at $b=0$, and between $.211$ and $.214$ at $b=1/2$. Even the improved test fails if the linear part $(3U/11+N)/T$ is $.976$. These values are illustrative inputs only. No separation or credit bound has been established from them.

There is also a quick rejection test for this family of inequalities. If $D_Y\ge0$, $V_Y\ge D_Y^2/Q$ and $KQ\ge p^2$ with $Q>0$, the square root is at least $p(b+D_Y/Q)$. Thus the optimized extra cost is at least $pD_Y/Q$ for **every** choice of $b\ge0$. Under the illustrative inputs this is greater than $.0385T$ even if the diagonal cost is reduced as far as Cauchy allows while retaining $D_Y$. A linear part of $.976T$ already rules out that pilot under those inputs. This is a rejection test for the inequality, with no implication that a different argument cannot prove separation.
