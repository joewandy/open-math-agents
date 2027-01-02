# One omitted prime for the G41 upper estimate

This is a paper argument. Its purpose is to supply the single-prime estimate of G41 and the three bounds in Grouped.Transfer in the alternative score proof. It leaves Grouped.Joint open. The analytic inputs here are effective classical character arguments. There is no full half-plane nonvanishing hypothesis, spectral input, uniform estimate over unrestricted moduli, or averaging over choices of the shifts. Section 6 supplies an independent rational enclosure of both integrals. All references to the sample, height and short polynomial use [the preserved G41](../../../g41/Theorem.md). References to Rule, Transfer, Interval, Composites and Complete below concern the companion alternative score proof.

## 1. Making a single reservation

Fix $M$ above the G41 cutoff, $B=\log M$, $k=11\cdot 2^{4079}$, and put $H=\exp(B^{.4})$. Choose the reservation **before choosing any positions**. [Thorner and Zaman, Lemmas 2.2–2.3, Corollary 2.5 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4#page=4) give at most one exceptional primitive character of conductor through $H$ in
\[
 |\Im s|\le H,\qquad \Re s\ge1-\frac1{20\log H}.
\]
Indeed $2(9.645908801)<20$. If present it is quadratic of conductor $r_*>400000$ with $1-\beta\ge100/(\sqrt{r_*}\log^2r_*)$. Consequently $r_*>B^{.7}$, since $B^{.05}>10\log^2 B$. The odd part of a primitive quadratic conductor is squarefree and its 2-part is at most 8. To see this, suppose the conductor is $n$ and $d\mid n$ with $d<n$. If $2a\equiv d\bmod n$ and $n\mid a^2$, every unit $1+dz$ in the reduction kernel is the square of $1+az$. A quadratic character is trivial there and factors through $d$, contradicting primitivity. For $n=p^2 j$ with $p$ odd take $d=pj$, $a=(p+1)pj/2$. For $n=16j$ use $d=8j$, $a=4j$. Thus $r_*\le8\prod_{p\mid r_*}p$. Were all prime factors at most $k^2$ we would have
\[
 \log r_* \le \log8+2k^2\log k < .7\log B
\]
by $\log k<2831$ and $\log B>2\cdot10^7 k^2$. Reserve one such factor $p_*>k^2$. In the absence of an exception set $v=1$, otherwise $v=p_*$. A condition of avoiding the reservation always means $v=1$ or $v\nmid m$.

Apply [the position construction](../../../g39/Setup.md) with the G41 parameters to this $v$. It requires only $p_*>2k$. This gives a genuine sample, $X=SM/D_{\rm slope}$, $V=\log X$, the wheel $W$ omitting $p_*$, $W'=\mathrm{lcm}(W,v)$, $\rho=\varphi(W)/W$, and $N_0=.002X/W$. The short rows and the sums $I,J$ use coprimality to **$W'$**. Keep $d=J^2/(\rho VI)$, $T=kd$, $35\le T\le36$. Write $\langle f\rangle=\sum P^2 f/(N_0 I^k)$ on the original progression. Each tested value runs in a reduced class modulo $F_0=(D_{\rm slope}/c_j)W$ over an interval $J_j$ of length $N_0 F_0$, endpoints in $[X,10D_{\rm slope}X]$. Every prime of $D_{\rm slope}$ divides $W$, so $\varphi(F_0)=\rho F_0$ and $p_*\nmid F_0$ if present.

Use $B/2<V\le B$, $\log V>2\cdot10^7 k^2$, $2828<\log k<2831$. In particular $p_*\le H<X^{10^{-12}}$, and $\log(10D_{\rm slope}),\log W,\log F_0<V^{.005}$. Write $a=V^{.1}$. For bookkeeping,
\[
 10^6(1+k+2^{4k+3})(1+\log V)^2 < V^{.005},\qquad
 10^6 V^{.005}<a,\qquad 10^6a<V^{.4}.
\]
These follow by taking logs at the lower endpoint for $\log V$ and monotonicity of $\exp(.005t)/(1+t)^2$ thereafter. In particular the large constant $W$ fits the error budget even though one cannot make the same comparison for $p_*$.

## 2. Prime estimates for the filtered set

The following details adapt the [G39 character argument](../../../g39/Characters.md). Write $r_0$ for the exceptional conductor or 1 when absent. In fact (3) below works on the larger set avoiding $r_0$, meaning $r_0=1$ or $r_0\nmid l$. It also works at all $x$ with $B/2\le u=\log x\le2B$, covering both endpoints because $17S<D_{\rm slope}$ and $\log(10D_{\rm slope})<V^{.005}$. Uniformly for $X^{.001}\le y\le M^2$ and $10^5\le l\le\exp(25a)$ avoiding $r_0$,
\[
 \frac{\varphi(l)}{y}\max_{b\in U(l)}
 \left|\psi(y;l,b)-\frac y{\varphi(l)}\right|< H^{-1/5}.                 \tag{1}
\]
Here $U(l)$ denotes the units modulo $l$. To check the larger range $25a$, use [Bennett, Martin, O'Bryant and Rechnitzer, Proposition 6.2 and (2.5)–(2.6)](https://arxiv.org/pdf/1802.00085v3#page=62) with smoothing order 4, height $H$ and parameter $H^{-1/4}<(y-2)/(4y)$. Each inducing primitive character occurs once. Reflection places each nontrivial zero up to height $H$ at distance at least $1/(20\log H)$ from 0, and $\log y/(20\log H)\ge V^{.6}/30000$. By the zero count of Thorner and Zaman, Lemma 2.8, there are at most $.64L^3\log L$ zeros through conductor and height $L\ge H$. Thus low zeros cost at most $50H^3\log^2H\exp(-V^{.6}/30000)$. Above $H$ the smoothing multiplier is below $100H$ and the denominator at least $|\Im s|^5$. Summing the same count on doubled intervals gives at most $10^4(\log H)/H$. Add $2H^{-1/4}$ and $\varphi(l)(\log l\log y/\log2+.2516l\log l)/y$. Their sum is below the asserted bound. This calculation uses the unconditional smoothing formula in Proposition 6.2.

For every primitive conductor $r\le \exp(15a)$ avoiding $r_0$, at least one of $l=2^{17}r,3^{11}r$ avoids $r_0$, since their gcd is $r$. Both lie in the size range of (1). Weight all reduced classes at the chosen $l$ by the character modulo $r$. The sum of the character on them is zero for a nonprincipal character by surjectivity on units. Restoring prime powers lost at primes of $l/r$ costs at most $10V^2$. Thus
\[
 |\psi(y,\chi)-1_{\chi\ {\rm principal}}y| \le y H^{-1/6}.             \tag{2}
\]
This includes $r=1$.

Let $E_x(l)$ be the maximum absolute discrepancy for $\psi(x)$ in (1) before normalization. Then
\[
 \sum_{\substack{l\le x^{.4995}\\ l\ {\rm avoids}\ r_0}} E_x(l)
       \le x\exp(-.8u^{.1}).                                           \tag{3}
\]
Expand in characters and pass to the inducing primitive character, losing at most $10u^2$ per modulus. Each primitive character modulo $r$ has total coefficient at most $(1+u)^2/\varphi(r)$, by $\varphi(rd)\ge\varphi(r)\varphi(d)$ and $\sum_{d\le x}1/\varphi(d)\le\sum_{d\le x}\tau(d)/d\le(1+u)^2$. Use (2) through $\exp(u^{.1})$, at cost $(1+u)^2\exp(u^{.1}) xH^{-1/6}$. On larger dyadic blocks $U<r\le2U$, [Akbary and Hambrook, Theorem 1.2](https://arxiv.org/pdf/1309.2730v2#page=2) gives, including the coefficient, a bound
\[
 \frac{49(1+u)^2u^{7/2}}{U}
 \big(4x+8\sqrt x U^2+6\cdot2^{3/2}x^{2/3}U^{3/2}+10x^{5/6}U\big).
\]
Use $\exp(u^{.1})\le U\le x^{.4995}$ and at most $2u$ blocks. The first saving is $\exp(-u^{.1})$, the other three each at least $x^{.0005}$ in the denominator. This proves (3) simultaneously at all needed endpoints. If the exception exists, the selected $v$ divides $r_0$. Every modulus avoiding $v$ then avoids $r_0$. Without an exception both conditions hold for all moduli. Hence (3) restricts to the set used in (5), and (2) applies to all primitive conductors needed in (6).

For any positive integer $Q$ and natural $b$,
\[
 \sum_{m\le Q}\frac{\tau(m)^b}{\varphi(m)}
 \le \sum_{m\le Q}\frac{\tau(m)^{b+1}}m
 \le (1+\log Q)^{2^{b+1}}.                                           \tag{4}
\]
Indeed $m=\sum_{d\mid m}\varphi(d)\le\tau(m)\varphi(m)$ and $\tau(de)\le\tau(d)\tau(e)$ by prime factorization. The sum with denominator $m$ at exponent zero is harmonic. To raise the exponent once, expand one $\tau(m)$, bound the other powers using submultiplicativity, and drop the product restriction, squaring the previous sum.

At a G41 endpoint remove prime powers of order at least two, costing $2\sqrt x\,u$ per modulus. Cap this new error by $2ux/\varphi(m)$, by counting all integers in a residue class and bounding $\log p$ by $u$. The sum of capped errors $E'_x(m)$ is at most $2x\exp(-.8u^{.1})$ by (3). Cauchy and (4) give
\[
 \left(\sum_m\tau(m)^{2k+1} E'_x(m)\right)^2
 \le 4u x^2 e^{-.8u^{.1}}(1+u)^{2^{4k+3}}
 \le x^2 e^{-.4u^{.1}}.                                               \tag{5}
\]
This is exactly the weighted estimate for G41's Marked.transfer on the actual filtered moduli at both endpoints. Restriction must occur **before** Cauchy. The effective argument establishes (3) only on the filtered set, and a pointwise loss of $x^{.00005}$ would exceed the available saving.

## 3. Products of two or three primes via the ordinary large sieve

Set $Q=X^{.4993}$, $Y=X^{10^{-8}}$, $L=.474$, $s=.012$, $w=.450$. Let $x=\sup J_j$. For $b=1,2$ let $f_b$ count ordered pairs or ordered triples of primes with product in $J_j$, divided by the corresponding factorial. Give the pair weight $(g(x_1)+g(x_2)-1)^b$ and the triple weight $(\sum g(x_i)-2)^b$. Here $x_i=\log_X p_i$, $g(t)=\max(0,\min(1,(t-s)/w))$. Require every triple pair product to exceed $X^L$. As in Rule the expressions before powering lie in $[0,1]$ on these regions. We restrict each prime to $p_i>X^s$ since the weight vanishes otherwise. For the triple with a size $\le s$, the pair conditions force both other sizes above $L-s$, making this assertion exact. Allow coincident primes here. The resulting total weight per integer is at most one by unique factorization.

Write $E_f(m)$ for the maximum over unit classes of the discrepancy between their sum and the sum over all units divided by $\varphi(m)$. Then
\[
 \sum_{\substack{m\le Q\\m\ {\rm avoids}\ v}} E_{f_b}(m)
                   \le xe^{-1.5a}.                                    \tag{6}
\]
We give the details because the small-modulus estimate (2) alone provides no justification for the mixed terms.

Partition $(X^s,x]$ into successive intervals of ratio $1+\delta$, shortening the last interval, with $\delta=e^{-2a}$. There are at most $5V/\delta$ intervals and fewer than $e^{7a}$ boxes of each dimension. Keep the boxes that meet the desired continuous product region. In each box the product of upper endpoints is at most $2x$. Begin with any separated weights from $1,g,g^2$, with no remaining product restriction inside that box.

For a fixed modulus $m$, character orthogonality bounds the discrepancy by the absolute nonprincipal character sums divided by $\varphi(m)$. Write $m=rd$ for the conductor and the remaining factor, using only primitive characters modulo $r>1$ and inserting $(p_i,d)=1$ in each coefficient. These restrictions are valid even when $r,d$ share a prime. For $r\le R=\exp(15a)$ use (2) for one prime factor of upper endpoint $A$. Removing higher powers and partial summation, including the monotone weight, give a bound $20A H^{-1/6}+20\sqrt A V^2$ before the restriction at $d$. At most $2V$ primes are lost to that restriction. Since $A>X^s$, this is below $AH^{-1/7}$ in total. Bound the other factors trivially. The contribution summed over $r,d$ is then at most $2xR(1+V)^2 H^{-1/7}$.

For $r>R$ split the box into its first variable and the product of the rest, with upper endpoints $A,C$ respectively. Both exceed $X^s$, $AC\le 2x$. Their coefficient sequences have squared norms at most $A$ and $4C$, since a product of two primes has at most two ordered representations. With $d$ fixed the coefficients are independent of the primitive conductor. On $U<r\le2U$, Cauchy and [the multiplicative large sieve, equation (6.1)](https://arxiv.org/pdf/1309.2730v2#page=16) give the upper bound
\[
 \frac{2\sqrt{AC(A+4U^2)(C+4U^2)}}{U\varphi(d)}
 \le \frac{20x}{\varphi(d)}
 \left(\frac1U+\frac1{\sqrt A}+\frac1{\sqrt C}+\frac U{\sqrt x}\right).
\]
In the last term use $\sqrt{AC}\le\sqrt{2x}$. With $R\le U\le Q$, summing over $d$ and the blocks shows that the discrepancy summed over all allowed moduli is below $xe^{-14a}$ **per box**. This estimate also applies with all weights one.

Use the at most 16 terms, with total absolute numerical coefficient at most 25, from expanding the powers on boxes contained in the product region. For boxes straddling a boundary, bound the nonnegative restricted count by the count on the full box with unit weights. Its discrepancy costs at most the full-box error plus twice the unrestricted box count divided by $\varphi(m)$. The union of such boxes lies within a factor $(1+\delta)^3$ either side of a total-product endpoint or a pair-product threshold. The first case contributes at most $200\delta x$ tuples, since each integer has at most six representations. For one pair threshold there are at most $20\delta X^L$ candidate pair products, each with at most two representations, and at most $4x/X^L$ choices for the last prime. These estimates include integer endpoints since $\delta X^L>10$. The boundary cost summed over moduli is therefore less than $10^4(1+V)^2\delta x$ in addition to the full-box errors. This proves (6) with room to spare and requires no uniform estimate for a single long progression.

Add the prime term on $J_j$. Apply (3) to each interior endpoint and remove higher powers as in (5), then use partial summation with $1/\log t$. The sum over moduli and the integral may be interchanged directly using the uniform bound on the sum at each $t\in J_j$. This gives discrepancy from $\int_{J_j}dt/\log t$ divided by $\varphi(m)$ at most $4x e^{-.8a}$ after summing over moduli. For the composite terms one can replace the sum over units by the unrestricted total. At most $2Vx/X^s$ integers are lost per modulus before division since a nonunit product has a prime factor of $m$ exceeding $X^s$. Thus for the combined score, writing $C_b$ for the unrestricted composite count plus the prime integral, one has
\[
 \sum_{\substack{m\le Q\\m\ {\rm avoids}\ v}}
 \max_{c\in U(m)}
 \left|\sum_{n\equiv c\bmod m}
    (f_b(n)+1_{J_j}(n)1_{\rm prime}(n))-\frac{C_b}{\varphi(m)}\right|
              <xe^{-.7a}.                                             \tag{7}
\]
Each discrepancy here is also at most $5x/\varphi(m)$ by counting integers. Applying (4) and Cauchy as in (5), the sum in (7) weighted by $\tau(m)^{2k+1}$ is below $xe^{-.3a}$.

## 4. Transfer on the actual reserved sample

Here are the definitions needed for the alternative score. For an integer $t$ write $x_p=\log_X p$. Call it eligible if it is squarefree with every prime $>Y$. For $X\le t\le10D_{\rm slope}X$, set $F(t)=1$ on primes and give eligible pairs and triples the weights of §3 at $b=1$, zero outside those cases. Put
\[
 D(t)=\sum_{\substack{d\mid t,\ d\le X^L\\ d\ {\rm squarefree}\\
                    p\mid d\Rightarrow p>Y}}
 (-1)^{\omega(d)}\left(1-\sum_{p\mid d}g(x_p)\right).
\]
On eligible inputs with at least four factors, all $\le X^{.526001}$, put $R(t)=-D(t)$, and otherwise put $R(t)=0$. Then $F=1_{\rm eligible}D+R$. Indeed, whenever the product excluding the largest prime is at most $X^L$, that largest prime exceeds $X^L$ and the other subsets are unrestricted. The alternating affine sum gives 1, $g$ of the smaller prime, or zero according as the number of free primes is zero, one or greater. This includes every eligible input with a factor above $X^{.526001}$, since the total log size is below $1.000001$. In the only other three-factor case the terms are the empty subset and three singletons, giving $\sum g-2$. Writing the sizes $u_1\le u_2\le u_3$, if $u_3\ge L-s$ then $g(u_3)=1$ and $g(u_1)+g(u_2)\ge1$ by $u_1+u_2>L$. Otherwise all three are in the linear segment and their sum of weights is at least $(1-3s)/w>2$. This also verifies the positive part in the companion score definition.

Form the block polynomial $B_i$ of Transfer §1 on $(Z,Y]$ **omitting $p_*$**, with block $j$ given by $\eta/2^{j+1}<\log_X p\le \eta/2^j$ and $\eta=10^{-8}$. For $s_j$ hits in that block use $\sum_{r=0}^{4096+2j}(-1)^r\binom{s_j}{r}$ and multiply over blocks. The divisor support exponent is at most $\eta\sum_{j\ge0}(4096+2j)2^{-j}=.00008196$. Write $S_i$ for no hits in those blocks. All row primes of $P$ belong to these blocks. Let $L_i=B_i D(T_i)$ with the divisor sum $D$ from Rule, whose primes are above $Y$. Let $F_i,R_i$ be exactly the original scores of Rule. No change to their definitions is needed. This is important when $p_*\le Z$, since the wheel then leaves an unsieved prime below $Z$.

The needed reciprocal prime estimates have elementary proofs. Write $\vartheta(t)=\sum_{p\le t}\log p$ and $A(t)=\sum_{p\le t}(\log p)/p$. The primes in $(m,2m]$ divide $\binom{2m}{m}\le4^m$. Summing on intervals between powers of 2 through the first power above $t$ gives $\vartheta(t)\le4t$. For integral $n\ge2$,
\[
 nA(n)-\vartheta(n)\ \le\ \log(n!)\
 \le nA(n)+n\sum_{j\ge2}\frac{\log j}{j(j-1)}.
\]
Both bounds follow by expanding the factorial in prime powers. The extra sum is at most 4 by $\log j\le\sqrt j$ and $\sum_{j\ge2} j^{-3/2}\le 2$. From $n\log n-n\le\log(n!)\le n\log n$ and flooring, $|A(t)-\log t|\le6$ for $t\ge2$. Partial summation now gives
\[
 \left|\sum_{t<p\le u}\frac1p-\log\frac{\log u}{\log t}\right|
 \le \frac{12}{\log t}.
\]
Changing to $1/(p-2)$ costs at most $6/(t-1)$ for $t\ge4$. Hence every small block has $\sum1/(p-2)<1$ (its lower limit is at least $\sqrt Z$), and $(Y,X^L]$ has $\sum1/p<19$. Finally the finite Euler product through $Y$ with reciprocal factors contains $\sum_{n\le Y}1/n\ge\log Y$. These bounds suffice without any asymptotic prime-product estimate.

For a complete cycle, choose the node residue independently at each active prime outside $W'$. At each prime the $k$ roots are distinct. Condition on the exact sets of block hits at $b=1$ or $2$ labels, totaling $s_0$ primes. Then
\[
 E(P^2\mid\text{these sets})\le 1.00001\,9^{s_0} J^{2b} I^{k-b}.
\]
Here is the conditioning argument with $W'$. Remove the forced primes from each short row. Each prime costs at most $2+(k-1)/p\le3$ including absence, and stripping it increases or preserves the decreasing coefficient. Primes left on the $b$ selected labels supply only reciprocal factors. Sum those coordinates absolutely at cost $J^b$ per row. All remaining divisors are still coprime to $W'$. Every remaining prime has a local vector of 1 and $1/p-1_{p\mid T_i}$ over the other labels. Each such root has probability $1/(p-b)$ with mutual exclusion. Thus the absolute Gram row sums are at most $1+4k/p^2$ at the constant and $(1+12k/p)/p$ at an active label. In fact the absolute mean is $b/(p(p-b))$ and the distinct-label product mean has magnitude $(p+b)/(p^2(p-b))$. Tensor over the primes and bound each cross term by half the sum of the two squares. The active factors on one coordinate cost at most $I\prod_{p>Z}(1+12k/p^2)$ by expanding over divisors $d$ and using $\sum_{d\mid m}y(m)^2/m\le I/d$ on allowed multiples. The total correction is at most $\exp(16k^2/(Z-1))<1.00001$. This proves the claim.
 The single-label no-hit probability is at most $2/(\rho\eta V)$ for $\eta=10^{-8}$, since removing a prime in $(Z,Y]$ costs at most $(1-1/p_*)^{-1}<1+2/k^2$ and the same factor covers the wheel omission below $Z$. The two-label probability is at most its square. In particular, denoting complete-cycle expectation by $E$,
\[
 A_j=E(P^2\mid S_j),\quad H_{ij}=E(P^2L_i\mid S_j),\qquad
 \frac{A_j}{I^k\rho V}\le1.00001d,\quad
 \frac{|H_{ij}|}{I^k\rho V}\le e^{200}d^2 \quad(i\ne j).
\]
The last estimate uses the two removed coordinates, a no-hit cost $\le 2/(\rho\eta V)$ for the additional label since its conditional hit probabilities are $1/(p-1)$, and $\prod_{Y<p\le X^L}(1+3/p)\le e^{57}$. The prime $p_*$ has no role in the conditioning. By label symmetry each quantity is constant on its indicated indices.

First record estimates with $\|f\|^2=\langle f^2\rangle$. Define $E_i=1_{p_*\mid T_i}L_i$ if there is a reservation, otherwise $E_i=0$. Then
\[
 \|L_i\|^2\le e^{810}d,\qquad
 \|F_i-R_i-L_i+E_i\|^2\le e^{-8500}d,\qquad
 \|E_i\|^2\le e^{810}d/p_*\quad\text{when present}.                   \tag{8}
\]
For clarity, the norm majorant uses $r$ distinct hits above $Y$ through $X^L$ and $|D|^2\le 16^r\le 256\sum_{a\mid T_i,\ a\le X^{.76}}41^{\omega(a)}$ over squarefree products of these primes, by taking the smallest $\lfloor 3r/4\rfloor$. The complete cost of the sum is at most $e^{779}$. Multiply by the fourth power of the block polynomial and $P^2$. To bound the block truncation error, use $(B_i-1_{S_i})^2\le B_i^4-1_{S_i}$, majorized by the sum over one offending block of its even fourth power minus its next odd truncation, times the other even fourth powers, as in Interval §1. Relative to no hits, each offending block costs at most $4\cdot10^{-4096-2j}$ by the factorial tail with conditional factor $9^r$ for $r$ small hits. Thus before interval rounding the norm multiplier on $d$ is at most $256\cdot3e^{779}/\eta$, and the squared truncation multiplier gains $\sum_{j\ge0}4\cdot10^{-4096-2j}$. The largest support exponent is $.025+.76+4(.00008196)<.79$. For a fixed squarefree modulus $q$, the sum of absolute coefficients of the expanded majorant is at most $10^6(1+V)^{2k+2}(10^9 k)^{\omega(q)}$ by assigning each prime to one label and a subset of at most seven rows, with an extra factor 41 for the divisor row and at most $2V$ offending blocks. The shortest active prime exceeds $Z\ge k^{902k}$, so $(10^9k)^{\omega(q)}\le q^{1/(10k)}$. Each congruence count costs at most one in rounding. Summing to $X^{.79}$ and dividing by $N_0I^k$ costs less than $X^{-.20}$. For $E_i$ **only**, impose one extra congruence modulo $p_*$. This multiplies the complete majorant by exactly $1/p_*$ as the new prime divides none of the other moduli and has one root there. The rounding estimate is unchanged, and $p_*<X^{10^{-12}}$ absorbs it into the stated bound.

When $p_*\mid T_i$ the exact scores $F_i,R_i$ both vanish, giving zero in the middle norm of (8) on that event. Elsewhere the exact roughness condition is $S_i$. The only further discrepancy comes from repeated primes above $Y$ on $S_i$. Their count is at most $2N_0/(Y-1)+X^{.51}$ by direct congruence counting. On $S_i$ use $B_i=1$, $r\le10^8+1$, and $P^2\le X^{10^{-40}}$. For this last assertion, at most $2kV/\log Z$ distinct row primes can divide the product of all tested values. Each subset has at most one possible label assignment and its coefficient in $P$ costs at most $J^k$. Thus $|P|\le J^k 2^{2kV/\log Z}$ suffices. Their squared contribution is below $X^{-10^{-9}}$ in normalized units. This proves (8), with slack for adding the two errors.

Expand $P^2$ or $P^2L_i$ to test $F_j^b$ for $b=1,2$ or $L_i F_j$ for $i\ne j$. Temporarily include repeated-prime tuples as in (7). On the actual sample the discrepancy from doing so costs less than $X^{-10^{-9}}$ even with $L_i$, by Cauchy, (8), and the preceding repeat count with threshold $X^s$. This disposes of repetitions **before** expanding the signed coefficients.

Each compatible assignment has squarefree modulus $q\le X^{.025+.474+.00008196}$ coprime to $W'$ and selects at most one label per prime. Assignments hitting $j$ vanish, since all primes of $P$ are smaller than $X^s$ and the only other label tested is $i\ne j$. At all remaining assignments $T_j$ occupies one unit class modulo $m=F_0q\le X^{.4993}$ avoiding $v$. The root fact used here is [G41Roots.transformed](../../../g41/formal/rows/G41Roots.lean). For each $q$, the sum of absolute coefficients is at most
\[
 100(1+V)^{2k}(10^9 k)^{\omega(q)}
       \le 100(1+V)^{2k}\tau(F_0q)^{2k+1}.
\]
Indeed a prescribed selection from one short row costs at most $J^k$ after stripping selected factors, each prime has at most $k$ owners and at most 16 membership patterns in the four rows, and the divisor row costs at most $2^{\omega(q)}$. Thus (7) and its weighted version replace all counts by $C_b/\varphi(F_0q)$ with total error after normalization below $e^{-.2a}$, since $x/N_0\le5000D_{\rm slope}W$, $I\ge1$.

Write $q=q_s q_b$ for the parts through and above $Y$. Replace $1/\varphi(q_b)$ by $1/q_b$. The relative error is at most $\omega(q)/Y$. By (4) the total absolute cost of this replacement in normalized units is below $X^{-10^{-9}}$. Recombining the coefficients with multiplier $1/(\varphi(q_s)q_b)$ now gives exactly $A_j$ or $H_{ij}$, by the conditional law of roots. Thus the actual main terms are $C_b A_j/(N_0 I^k\rho F_0)$ and $C_1 H_{ij}/(N_0 I^k\rho F_0)$.

For the value of $C_b$ replace primes one coordinate at a time by $dt/\log t$. With the others fixed the restrictions give a single interval, and each separated weight has bounded variation. By (2) with $r=1$, removal of prime powers and partial summation, each replacement costs at most $100(x/c)H^{-1/7}$ for fixed remaining product $c$. The remaining reciprocal sums or integrals cost at most $(1+2V)^2$. Changing variables to log sizes therefore gives the same integrals $M_b$ as Transfer §2. More explicitly the density at size $\xi=\log_X t$ is $M_b(\xi)/V$ with prime term $1/\xi$. Scaling to total size 1 changes this factor by at most $|\xi-1|$, each $g$ by at most $3|\xi-1|$ and the pair boundaries by at most $2|\xi-1|$. All contributing normalized sizes exceed $.011$. Bounding the integrands on these strips gives $|M_b(\xi)-M_b(1)|<10^{10}|\xi-1|$. Since $0\le\xi-1\le\log(10D_{\rm slope})/V<k^{-100}$, this proves
\[
 \left|\langle F_j^b\rangle-\frac{A_j M_b}{I^k\rho V}\right|< k^{-5},
 \qquad
 \left|\langle L_i F_j\rangle-\frac{H_{ij} M_1}{I^k\rho V}\right|<k^{-5}.
\]
With the bounds below $M_1<2.4903$, $M_2<1.8746$, this gives the two diagonal Transfer bounds and $\|F_i\|^2\le 2d$. For distinct $i,j$ the common approximation $E(P^2 L_iL_j)/I^k$ differs from $\langle L_iL_j\rangle$ by at most $X^{-.02}$ by elementary counting, as $.025+2(.474+.00008196)<.974$. Its magnitude is below $e^{200}d^2$ by the two-coordinate conditioning, two no-hit costs and $\prod_{Y<p\le X^L}(1+6/p)\le e^{114}$.

## 5. Paying for the omitted prime just once

Use the cyclic kernel of the score argument. For labels $i,j$ its entry is $A_{g_j-g_i}$, where
\[
 308A=(308,66,-11,-110,-55,-44,-44,-55,-110,-11,66).
\]
Its diagonal is 1, all entries have magnitude at most one, and each row sums to zero over the eleven groups. Put $\mathcal B(f,g)=\langle\sum_{i\ne j} A_{g_j-g_i} f_i g_j\rangle$ and $\mathrm{Off}(f)=\mathcal B(f,f)$. This uses ordered pairs of distinct labels, including labels in the same group.

Write $U_i=F_i-L_i$ and $\Delta_i=F_i-R_i-L_i+E_i$, so $R_i=U_i+E_i-\Delta_i$. Put $N(f)=\|\sum_i |f_i|\|$. For the ordered off-diagonal bilinear form $\mathcal B$ of Rule, $|\mathcal B(f,g)|\le N(f)N(g)$ by $|A_r|\le1$ and Cauchy. Directly from (8) one has $N(U)\le 2e^{405}\sqrt{kT}$ and $N(\Delta)\le e^{-4250}\sqrt{kT}$. For $E$ use [G41Roots.separate](../../../g41/formal/rows/G41Roots.lean). **At most one label can be hit at $p_*$ on any node**. Thus
\[
  N(E)^2=\sum_i\|E_i\|^2\le e^{810} T/p_* \le e^{810} T/k^2 .
\]
The last bound also holds in the absence of a reservation. In particular $|\mathrm{Off}(R)-\mathrm{Off}(U)|$ is bounded by
\[
 2N(U)(N(E)+N(\Delta))+(N(E)+N(\Delta))^2 < 10^{-10}T ,
\]
using $2828<\log k<2831$. Applying Cauchy separately to all $k^2$ pairs would lose the saving here.

Finally $\mathrm{Off}(F)-\mathrm{Off}(U)$ is the sum of the two mixed terms minus $\mathrm{Off}(L)$. Each common coefficient multiplies $-k$ by balance and the zero kernel row sum. The total absolute cost is at most $10k e^{200}d^2 + 3k^2(k^{-5}+X^{-.02})$. Adding the preceding estimate proves
\[
 \langle\sum_j F_j\rangle \le 2.491T,\qquad
 \langle\sum_j F_j^2\rangle\le1.875T,\qquad
 |\mathrm{Off}(F)-\mathrm{Off}(R)|\le .0001T .
\]
The remaining signed target $\mathrm{Off}(R)\le .680 T$ concerns these same nodes and the actual reservation. The [pair partition](../method/PairSplit.lean) gives one sufficient split into budgets $.354T$, $.001T$ and $.325T$ for the specified four-factor, many-factor and central regions. This note does not establish any of these three bounds. An argument proving it only when $v=1$ would leave the exceptional case open. The proof above gives no bound on that target and no occupation result without it.

## 6. Exact interval and triangle calculation

[IntegralCheck.py](IntegralCheck.py) computes both constants separately from the companion quadrature. The integrals are taken at total log size 1. Use the ordered interval $s\le t_1\le .5$, $t_2=1-t_1$ for pairs, and the ordered triangle $s\le t_1\le t_2\le t_3$, $t_3=1-t_1-t_2\le .526$ for triples. The integrand in dimension $d=1,2$ is
\[
 \frac{\left(\sum_{j=1}^{d+1}g(t_j)-d\right)^b}{\prod_{j=1}^{d+1} t_j}.
\]
Add the prime term 1. Equality at the excluded pair boundary has measure zero. The script partitions at the saturation point $.462$, so each score is affine on every piece. The triangle has $t_2\ge.237$ and $t_3\ge1/3$. The clipped pieces have total area $.964^2/12-.450^2/4$, from the translated simplex with the cap $t_3>.526$ removed. The script checks this area and the interval length exactly.

On each interval or triangle and each coordinate set $A=\max t_j$ over the vertices of that piece for the specified coordinate. The partition gives $0\le1-t_j/A\le 1/3$. Replace $1/t_j$ by $A^{-1}\sum_{i=0}^{11}(1-t_j/A)^i$. This multiplies the integrand by a factor between $(1-3^{-12})^{d+1}$ and 1. Multiply the resulting integer polynomials in scaled coordinates, expand in the standard simplex variables and integrate each monomial exactly. The integral of $u^i v^j$ is $i!j!/(i+j+2)!$ on the standard triangle, or $1/(i+1)$ for a power $u^i$ on the unit interval. The [independent check](integral.log) gives
\[
 2.4900889581\le M_1\le2.4900947553,\qquad
 1.8744428076\le M_2\le1.8744461207 .
\]
These calculations use exact integers and fractions. Their proof status is computational, with a paper justification of the approximation.

## Scope

At paper level (3) is supplied by the effective estimates cited above. The Lean reduction in this directory treats the restricted mean as an explicit hypothesis. Its stronger entry point uses the numerical consequences of the exceptional-zero theorem and (3) over the complete conductor filter, including the no-exception case. See the validation notes for checked declarations. The zero-free analysis, smoothing, large-sieve estimates, composite transfer and quadrature require their own formal proofs before an unconditional Lean submission.
