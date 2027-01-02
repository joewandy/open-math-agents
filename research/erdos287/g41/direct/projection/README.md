# Projection on the reserved progression

**The three extra moments in [Switch §6](../../bias/Switch.md) follow from the same filtered prime estimate as the one-prime argument.** The formal interface already includes them. The filtered discrepancy remains a paper input, and the signed sum on the simultaneous integers remains to be bounded.

## Exact dependencies

Take $M\ge 2^{2^{10000\cdot4083k^2}}$, $k=11\cdot2^{4079}$. Use the exceptional conductor and the filtered prime estimate (3) in [Removal §§1–2](../../alternate/reserve/Removal.md). The following existing local Lean results apply.

1. In [ReserveChoice](../../alternate/reserve/ReserveChoice.lean), `choosePrime` selects $v=1$ if there is no exception, otherwise a prime $v=p_*>k^2$ dividing the exceptional conductor, **before** constructing the forms. The lemma `toEndpoint` restricts the conductor filter to this choice at each endpoint.
2. For this construction, [Reservation.single](../../alternate/reserve/ReserveEndpoints.lean) takes the two families of filtered endpoint means and produces [Main.Single](../../formal/moment/G41Return.lean). Its fields include the untested cross term, long square and marked mixed term, besides the short mass and prime estimate.
3. Combine these fields with `Main.logBound` to form [Moment.Local](../../formal/moment/G41Moment.lean). Its consequences `cross`, `longCost` and `markLong` give the three projection bounds in [G41 (14)](../../Theorem.md) at $35\le T\le36$. This uses the individual lemmas directly. The pair-price input to the later combined gap theorem is unnecessary here.

See the [existing source build script](../../alternate/method/source.sh) for the reserved path under its stated hypotheses. This note traces the declarations and checks the margins separately. The sharper numbers below are paper and exact-arithmetic consequences. No spectral distribution estimate or generalized Riemann hypothesis enters the implication.

## Scale and harmonic checks

Use the [G41 forms and weights](../../Theorem.md), with $B=\log M$, $X=SM/D$, $V=\log X$, $Z=2^{k^{3/2}}$, $W=\prod_{p\le Z,\ p\ne v}p$, $W'=[W,v]$, $w=\varphi(W)/W$, $w'=\varphi(W')/W'$. The exponents for $P$ and the long coordinate of $Q_l$ are $\delta=.0125$ and $\lambda=.474$. Write $Y_0=10^{-14}V$, $\ell=\log k$, $h=.01249V/[k(\ell-19)]$ and $y(m)=1_{\log m\le Y_0}/(1+\log(m)/h)$. Put
\[
 I=\sum_{(m,W')=1}y(m)^2/m,\quad J_1=\sum_{(m,W')=1}y(m)/m,\quad
 d=\frac{J_1^2}{wVI},\quad T=kd,\quad \kappa=\frac{J_1}{wV},\quad Q=\kappa\sum_l Q_l.
\]
Use $[f]=\sum_n f(n)/(N_0 I^k)$ on precisely one class $n\bmod W$ with $2.997X<n\le2.999X$ and $N_0=.002X/W$. The normalization $I^k$ stays exact. Write $H=[P^2 C]$ for the mass of **all** prime hits, $m=[P^2]$, and $C=\sum_g C_g$ for the total over eleven groups.

By the [form bounds](../../../g39/Setup.md) with [eleven groups](../../../g39/marks/Return.md), $D>S$, $\log D<1000k^3\ell$ and all primes of $D$ divide $W$. Every large one divides an edge smaller than $k^{902k}<Z$, and every edge avoids $v$ when it is prime. Thus $B/2<V\le B$ and $t=\log V>t_0=2\cdot10^7 k^2$. At label $i$ the endpoints are $x=(D/c_i)cX+(u+h_i)/c_i$, $c=2.997,2.999$, so $X\le x\le10DX$, $B/2\le\log x\le2B$. The fixed modulus $F_i=(D/c_i)W$ avoids the reservation and $\varphi(F_i)=w F_i$. From $\log W\le Z\log Z$, $\log(10D)<t_0^2$, both $\log(10D)$ and $\log F_i$ are below $V^{.005}$. The potentially larger $p_*$ never multiplies $F_i$. The estimate
\[
 10^6(1+k+2^{4k+3})(1+t)^2 < V^{.005}, \qquad
 10^6 V^{.005}< V^{.1}
\]
follows at $t_0$ by the [rational checks](check.py) and thereafter by monotonicity.

Here is an elementary version of the [harmonic estimate](../../formal/wheel/G41Harmonic.lean). For $A=\sum_{a\mid W'}1/a$, the mean logarithm under weights $1/(Aa)$ is at most $\sum_{p\mid W'}\log(p)/p\le 2\log Z+1$. Use $\lfloor Z/p\rfloor\ge Z/(2p)$ in $\log(\lfloor Z\rfloor!)$ and allow one extra prime. Less than half this mass lies above $Z^5$, so $A\le2(1+5\log Z)$, $1/w'\le 2A\le24\log Z$ by $\sum n^{-2}<2$. Inclusion-exclusion in the ordinary harmonic sum through $e^s$, $s\ge0$, gives error at most $\sum_{a\mid W'}(1+\log a)/a<k^4$ around $w's$. Integrating against the decreasing weights gives the same absolute error for $I$ and $J_1$ around $w'hY_0/(Y_0+h)$ and $w'h\log(1+Y_0/h)$.

Take $\epsilon=10^{-16}$. Both $h/Y_0$ and $k^4/(w'h)$ are below $\epsilon/4$, already using $V>t_0^5$. Consequently $I/(w'h)$ is within $\epsilon$ of 1 and $J_1/(w'h)$ is within $\epsilon$ of
\[
 \ell+\log\left(\frac1k+\frac{10^{-14}(\ell-19)}{.01249}\right).
\]
Also $1-\epsilon<w'/w\le1$. Inserting these bounds separately in
\[
 T=\frac{.01249}{\ell-19}\frac{w'}w
     \frac{(J_1/(w'h))^2}{I/(w'h)}
\]
gives **$35.083426062525<T<35.083426062526$**, uniformly at and above the cutoff. The script scales each logarithm argument by a power of two into $[1,2]$ and encloses the odd series in $(x-1)/(x+1)$ after 36 terms by the geometric tail. It uses outward rational rounding.

## Ordinary and marked transfers

The [two-row calculation](../../../g22/adversarial/shared.md#a-second-polynomial) applies with the following details. Every row has squarefree product coprime to $W'$. In $Q_l$ the **whole** coordinate $m_l$ satisfies $e^{Y_0}<m_l\le X^\lambda$ while only the remaining coordinates obey the ordinary product cutoff. Individual primes of $m_l$ may be below $e^{Y_0}$.

Under one marked prime $T_i$, erase that root in both rows. This is exact because every row prime is below $X$. At each prime $p$ the other indicators have probability $1/(p-1)$ in the main term, or $1/p$ without a mark. Different roots are disjoint. The reference matches ordinary assignments at the same coordinate with factor $1/p$ and pays every marked occurrence $1/p$. It gives zero to unmatched ordinary assignments. For $L=\sum_{m\le X^\lambda,(m,W')=1}1/m$, $|L/(wV)-\lambda|<2\epsilon$. The comparisons before the factor $\kappa$, marked density and normalization are

| Product | Mark | Reference | Enlarged bound |
|---|---|---|---|
| $P^2$ | none | main | $I^k$ |
| $P^2$ | $i$ | main | $J_1^2 I^{k-1}$ |
| $P Q_l$ | none | zero | $J_1 I^{k-1}$ |
| $Q_l^2$ | none | main | $L I^{k-1}$ |
| $Q_lQ_j,\ l\ne j$ | none | zero | $J_1^2 I^{k-2}$ |
| $P Q_i$ | $i$ | main | $J_1 L I^{k-1}$ |
| $P Q_l,\ l\ne i$ | $i$ | zero | $J_1^3 I^{k-2}$ |

The zeros follow from an ordinary long integer being unable to equal an ordinary short one. In each local entry the discrepancy from the reference is at most $10/p^2$, by expanding the two factors $1/p-1_{\rm hit}$. Delete assignments at the error primes and drop the long lower cutoff on those error terms. The remaining ordinary factors can only increase. Summing as in [Price](../../../g39/Price.md) costs at most $\prod_{p>Z}(1+10(k+1)^2/p^2)-1<10^{-9}$ times the enlarged bound.

For the main entries, use independent positive harmonic sums on the integer slots before imposing squarefreeness and cuts. A repetition costs at most $(k+3)^2/(Z-1)<10^{-12}$ by monotonicity of the slot weights on allowed multiples. The mean log sum over ordinary matched slots is at most $khJ_1/I$ and the variance at most $kh^2(w'Y_0+k^4)/I\le1.01khY_0$. Chebyshev after reserving $4Y_0$ for short marked slots costs less than $2.28\cdot10^{-10}$. A long slot at or below $e^{Y_0}$ costs at most $(w'Y_0+k^4)/L<3\cdot10^{-14}$. The total error including the local comparison fits $10^{-8}$ of the enlarged bound. These auxiliary sums make no independence assumption on actual shifted primes.

For each pair of row types expand the hits at a squarefree moving modulus $q$. All selected assignments together have absolute coefficient at most
\[
 (1+V)^{2k}(3k)^{\omega(q)}
 \le (1+V)^{2k}\tau(F_i q)^{2k+1}.
\]
There are at most $k$ owners and three nonempty subsets of the two rows for each selected prime. Sum the remaining reciprocal factors by the harmonic bound in each coordinate. For unmarked terms bound the absolute sum over all choices by $X^{2(\delta+\lambda)}(1+V)^{4k}$. In each row insert $X^r/\prod m_i$ with $r=\delta$ or $\delta+\lambda$ and sum the divisor counts with reciprocal weights over the coordinates. The exponent is at most $.973$, so progression rounding, even after $k^2$ summations with $\kappa<1$, costs less than $X^{.98}$ before normalization.

For a prime test only $P^2$ and $P Q_l$ occur. The moving part has exponent at most $.025+.474=.499$. Since $(q,W')=1$, $F_i q$ avoids the reservation and lies below $X^{.4991}\le x^{.4995}$ at both endpoints. Compatible assignments give a single unit class by the [shift relation](../../formal/rows/G41Roots.lean) and the Chinese remainder theorem. Apply [Removal (5)](../../alternate/reserve/Removal.md) to the **complete** moduli and the prime logarithm at the two endpoints. After restricting (3) to the required filter, removing higher prime powers costs at most $2\sqrt{x}\log x$ per modulus. Cap the resulting discrepancy by $2x\log x/\varphi(m')$ at modulus $m'$ and use Cauchy with the divisor moment (4), whose logarithmic exponent is $2^{4k+3}$.

The interval length $N_0 F_i$ gives the density $N_0/(wV)$ times $1/\varphi(q)$, exactly the marked main term for the weight $\log T_i/V$. There is no extra wheel factor. Using $x/N_0\le5000DW$, $I\ge1$ and the displayed scale bounds, the aggregate discrepancy is at most $10^4 k^2 DW(1+V)^{2k} \exp(-.2 V^{.1})<\exp(-.1V^{.1})$. Both it and the normalized rounding cost less than $10^{-12}d^2$.

With the scalar $\kappa$ and the appropriate density the enlarged cross, long diagonal and marked diagonal totals become $T$, $TL/(wV)$ and $TL/(wV)$. The two enlarged off-diagonal totals are at most $T^2$ each. To remove the logarithmic weight at primes, the sum of indicator differences lies between 0 and $k\log(10D)/V<10^{-6}$. For the signed mixed moment the error therefore costs at most $5\cdot10^{-7}([P^2]+[Q^2])<10^{-6}T$ by the first two unmarked square estimates. This gives the required bounds, with $e=10^{-5}$,
\[
 m\le 1+e,\qquad (1-e)T\le H\le(1+e)T,\qquad
 [PQ]\le eT,\qquad [Q^2]\le(\lambda+e)T+eT^2,\qquad
 [PQC]\ge(\lambda-e)T-eT^2.
\]

## Separation with the exact correction

Write $J_C=[P^2\sum_g C_g^2]$, $O=[P^2\sum_g1_{C_g>0}]$, $D_{11}=[P^2\sum_{g:C_g>0}(C_g-11)(C_g-12)]$. The [exact identity](../../credit/formal/Occupancy.lean) is $132O=23H-J_C+D_{11}$. In the absence of a separated pair at any common argument, at most three groups are occupied at each point. Pad the counts with zeros to give three numbers $c_1,c_2,c_3$. Then
\[
 E=[P^2\sum_{a=1}^3(c_a-C/3)^2]=J_C-[P^2 C^2]/3
   =D_{11}+132(3m-O)-[P^2(C-34.5)^2]/3+.75m\ \ge 0 .
\]
The middle expression defines $E$ also without the padding. Put $L_Q=[(PC-TP-Q)^2]\ge0$. Expanding the square and using (14),
\[
 3(J_C-E) \ \ge\ L_Q+2TH-(1+6e)T^2+(\lambda-3e)T .
\]
The last two terms combined are negative. Keeping $2TH$ intact and using $H\ge(1-e)T$ on that negative part gives
\[
 \frac{J_C-E-L_Q/3}{H}\ge R(T)=
 \frac{(1-8e)T+\lambda-3e}{3(1-e)}>11.851648312629 .
\]
Consequently an upper bound for $J_C-E-L_Q/3$ strictly below this threshold times $H$ under no separation yields a contradiction. Both gains may be dropped under no separation. Subtracting $D_{11}$ again would count the same correction twice. Without projection the direct test is $J_C-D_{11}<23H-396m$, and the payment test is $J_C-D_{11}\le 11.648H$.

Use [Switch §6](../../bias/Switch.md) with its own paper hypotheses and retain its dependence on $T$. The upper charge before the residual on 4 through 106 factors is
\[
 A(T)=1+10^{-6}+\frac{T}{11(1-e)}
 (1.000001\cdot 2.491+5.221\cdot .0000245)
 <8.945297670555 .
\]
The second term inside the parentheses pays for 107 or more factors. If the four-factor part with largest log size at least $.462$ is also charged using that paper estimate, add
\[
 \frac{T}{11(1-e)}(3.221\cdot .04468+1.0002\cdot .00524)
\]
for a total below $9.421018784286$. In the table only, $B$ denotes the remaining *normalized* part of $\mathcal B$ for the column in question. Each entry is a sufficient upper bound for the indicated expression using the charges just specified.

| Expression | Keep all 4 through 106 | Exclude the charged four-factor part |
|---|---:|---:|
| $B-(E+L_Q/3)/H$ under no separation | 2.90635 | 2.43062 |
| $B-D_{11}/H$ for direct separation | 2.76709 | 2.29137 |
| $B-D_{11}/H$ for payment | 2.70270 | 2.22698 |

These are **allowances**. The actual residual remains unknown. The [rational check](check.txt) verifies the arithmetic also at the original coarse margins. Regenerate from the research root in the pinned non-root worker using

    bash g41/wide.sh - <g41/direct/projection/check.py | cmp - g41/direct/projection/check.txt

An initial development assertion used an unnecessarily small power of two for an intermediate multiplier. The script now compares $1+k$ and $2^{4k+3}$ before multiplying their sum by $10^6$, as needed for the displayed scale bound.
