# What the estimates say at other attainable maxima

The leading term in [Optimal](Optimal.md) can be zero. This note makes three distinctions.

1. **All attainable maxima.** Using Sloan's lower estimate, the explicitly defined optimization $d_H$ of [Repair](Repair.md) is a relative asymptotic for $G$. It does not require testing equality of mass on any list.
2. **The latest first denominator.** A further paper input on reciprocal subset sums gives an estimate within $O(N/\log N)$ of a formula involving only the endpoint and the entropy of the initial segment.
3. **Away from a binding endpoint.** The global minimum is within $O_\delta(N\ell/L^2)$ of a count of adjacent prime multiples after the latest available start. We give an additive bound, since no relative lower bound of that order for those prime correlations is used.

All estimates are as $N\to\infty$, $L=\log N,\ \ell=\log L$. These refinements use additional literature or paper inputs indicated below. The formal family and spacing proofs in [Endpoints](Endpoints.md) are independent of them.

## An asymptotic optimization with no exact-mass test

Sloan's [fixed logarithmic loss](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md#from-a-subpower-loss-to-a-fixed-logarithmic-loss) bounds missed pairs **plus** failed prime congruences below by a constant times $N/(\log N)^E$ for a fixed $E$ and all sufficiently large admissible spans. On an exact list each prime test holds, since clearing the sum gives the common denominator. The full span has mass at least one. Thus

$$
                    G(N)\gg N/L^E .
$$

This step uses the cited result as an input. The new error in [Repair, (3)](Repair.md#the-bound) now gives

$$
    G(N)=d_{\sqrt N}(1+O(L^{E+4}/\sqrt N)),\qquad
    G(N)\sim d_{\exp(\ell^2)}.                                      \tag{1}
$$

For the first equivalence one can even use the [weaker subpower estimate](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md#a-lower-bound-for-the-number-of-simultaneous-failures) to get $G\sim d_{\sqrt N}$. For the second, $\exp(\ell^2)$ eventually lies between $5\cdot10^{11}L\ell^6$ and $\sqrt N$ and the additive error is $o(N/L^A)$ for each fixed $A$. Dividing the errors by the lower bound proves both estimates, since $d_H/G\to1$.

In the second optimization only $O(N\ell^2/L)$ sites require arithmetic masks. Indeed sum $\pi(N/j)$ over $j\le\exp(\ell^2)$ and allow $L^2N^{.75}+\sqrt N$ more sites for proper powers and the endpoint. Even $H=L^{E+3}$ suffices for a relative error tending to zero since $UV=O(L\ell^4)$ in [Repair](Repair.md). That version uses $O_E(N\ell/L)$ sites for arithmetic. The path constraints still extend through the entire span. Enumerating all the joint masks may be prohibitively expensive. Equation (1) gives no effective onset for the relative error in either unresolved interval.

## Using the threshold of the rational count

Use $T=T_0(L)$ in [Reach, (1)](Reach.md#a-thinner-possible-transition), put $H_0=5\cdot10^{11}L\ell^6$, and define

$$
             Z_T=\{jp\le N:p>N/T\text{ prime},\ j\ge1\}.
$$

This set is a proxy. Some individual sites may be selectable. We use the following two inputs from the [G23 threshold proof](background/threshold/README.md#statement), as paper estimates. We need only the corresponding exclusion and full-coverage bounds, and have slack in the constants. All primes in this discussion exceed $N/H_0$, and all window sizes are at most $L^7$.

* For $N/p\le T/2$, the full row has no nonempty legal mask with at most $N^{1/2+o(1)}$ exceptional primes.
* For $4T\le x\le L^7$, the inverses on $(.37x,x]$ give every residue, with a common exceptional set of $o(N/L^A)$ primes for every fixed $A$. Indeed $1.96 T_{.37}(L)<4T$ by the comparison in [Reach](Reach.md).

Every exceptional row together costs $o(N/L^A)$ sites for every fixed $A$, counting full rows of length at most $H_0$ and applying the prime bounds with larger exponents. The ordinary rows with $T/2\le N/p\le8T$ have $O(N/L)$ sites altogether. This last estimate follows from $8T\pi(2N/T)=O(N/L)$. We have $\log T=\ell+O(\log\ell)$.

On an ordinary, nonexceptional, nonterminal row with $8T\le k=N/p< H_0$, choose a power of two $\lambda\ge2$ giving $4T\le k/\lambda<8T$. Reserve

$$
           J'_p=\{p\lambda r:.37k/\lambda<r\le k/\lambda\}.
$$

The cofactor sums give all residues since the common dilation is invertible modulo $p$. All these sites are even, above $.37N$, and no row contains more than $8T$ of them. Thus $|J'|=O(N/L)$ for the union over these primes by $\pi(N/(8T))$. This use of small sets of adjustable sites on many rows is important. Omitting these rows completely could cost more.

As in [Optimal, (4)](Optimal.md#3-two-estimates-uniform-in-the-maximum), the mass in $[a,N]$ of all sites divisible by a prime above $N/(sT)$ for fixed $s>0$ is

$$
                h(\log T+O_s(1))/L,\qquad h=\log(N/a),             \tag{2}
$$

for $a/N$ bounded away from zero and one. The error $O(\ell^2/L^2)$ in the prime sums is $o(1/L)$. This bound is uniform in that range of $a/N$.

## A sharper first denominator and parity estimate

We obtain, uniformly on attainable $N$,

$$
 \begin{split}
  m_*(N)&=\min\{\Phi,(N/\mathrm e)(1-\log T/L)\}+O(N/L),\\
  G(N)&=P_T(N)+O(N/L).                                              \tag{3}
 \end{split}
$$

Here $P_T$ is the [parity minimum](Parity.md#a-formula-without-any-unknown-exact-list) using $Z_T$ in place of $Z$, omitting $N$ itself if present.

For the upper bound on $m_*$, use the first threshold input with $s=1/2$ in (2). The exceptional sites have negligible mass in any proportional tail. For the lower bound take a maximizing seed and

$$
 a_0=\lceil (N/\mathrm e)\exp(-(\log T+C)/L)\rceil
$$

for a sufficiently large fixed $C$. The proof of [Optimal, §1](Optimal.md#1-an-endpoint-test-with-an-attainable-bound) now keeps empty all other short ordinary rows with $k<8T$ or exceptional prime, and uses $J'$ to correct the remainder with $k<H_0$. Also keep the same ordinary rectangles at $k\ge H_0$ and the final grid reserve. For sufficiently large $N$, $a_0<.37N$. The final full tail loses at most $h(\log T+O(1))/L+O(1/L)$ by (2), the new reserve size and the negligible cost of proper powers and the endpoint row. Thus $C$ can be chosen to give a positive margin at the crossing. Initially the seed plus the reserves has mass $o(1)$. Every individual correction still costs $O(1/\sqrt N)$ since all the adjustable sites exceed $.37N$. This proves the first line of (3).

For the lower bound on $G$ use the actual compulsory set at $k\le T/2$ after deleting the exceptional rows. Relative to $Z_T$ at most $O(N/L)$ positions changed. Inserting or deleting a single zero changes at most three consecutive intervals. Extending unchanged signs by any legal signs on the changed intervals changes the objective in either direction by at most six. The strip count and adjacent-pair errors in [Parity](Parity.md#lower-bound-for-any-one-list) remain $O(N\ell^2/L^2)$, by the same estimates with cofactor cap $T\le L^7$.

For the upper bound build the parity word with $Z_T$ and replace $\eta$ in [the construction](Parity.md#constructing-an-almost-optimal-exact-list) by $C'/L$ for a sufficiently large constant $C'$. Use the new masks and reserves as in the first-denominator argument. Relative to the parity word, the overridden sites cost $O(N/L)$ positions and the increase of mass costs $O(1/L)$. Indeed only the exceptional primes, the transition band, the reserves and the seed and proper powers need changes before filling. In particular the new masks do not require a predetermined zero from a long ordinary row to stay fixed. The signed parity error in the harmonic calculation is $O(\ell^2/L^2)=o(1/L)$. The correct initial and final margins follow. The final deletion cost is $O(N/L)$, proving the second line.

## When the endpoint allows a later start

Fix $\delta>0$ and suppose $\Phi\ge(c+\delta)N$, where $c=\exp(-2)$. Set $b=\min(\Phi,N/\mathrm e)$. Let $P_b(Z_T)$ count the starts of adjacent pairs in $Z_T\cap[b,N]$. Then

$$
                    G(N)=P_b(Z_T)+O_\delta(N\ell/L^2).              \tag{4}
$$

Thus $G(N)=O_\delta(N\ell^2/L^2)$. These formulas apply, for example, when $N\mid Q$, and when $N=Kp^e$ has an anchored mask with first cofactor at least $K/3$. The second assertion in that example uses the descent in [Optimal, §2](Optimal.md#2-computing-the-part-of-the-endpoint-bound-relevant-to-coverage) for $K<p$ and its two-cofactor construction for $K>p$ with the full power above the square root.

For the lower bound, $m\le b+1$. Count the pairs of compulsory zeros at $k\le T/2$ in $[b,N]$. The exceptional primes cost $o(N/L^2)$ sites. Changing $T/2$ to $T$ costs only $O(N\ell/L^2)$ pairs. In fact the [two-form estimate](background/defect/contacts.md#two-elementary-bounds) gives this for any change by a fixed factor. For a site above $.13N$ in the difference, its cofactor is restricted to $[c_1 T,c_2 T]$ for fixed positive constants. Its harmonic weight with the sieve factor $R_0(j)=j/\varphi(j)$ is bounded by a constant, whereas the unrestricted cofactor sum through $8T$ is $O(\ell)$. Both signs are allowed.

For the upper bound let $a=\min(\Phi,a_0)$. Then $b-a=O(N\ell/L)$, allowing integer rounding, and $\log(N/a)\le2-\epsilon_\delta$ for some $\epsilon_\delta>0$. Take the same permanent masks as in the proof of the first line of (3). Choose an initial parity, fill the free neighbours of permanent omissions, and include all reserves and the free neighbours of both kinds of prime reserve. This costs at most half the full tail mass plus $O(\ell/L)$, strictly below one for large $N$. The final full mass still has the required margin. For $a<a_0$ use the same upper loss bound $h(\log T+O(1))/L+O(1/L)$, with $h\ge\log(N/a_0)$. The seed is kept intact, including its zeros. Use the crossing argument and charge misses as in [Return, §3](d/Return.md#3-one-path-to-exact-mass).

Proper powers, the endpoint row, exceptional primes and the final grid correction together affect $o(N/L^2)$ pairs. The original rectangular reserve costs $O(N/L^2)$ contacts against short rows. For the extra reserve $J'$, each possible cofactor is $j=\lambda r$ with $.37\cdot4T<r<8T$ or an allowed upper endpoint. The power-of-two restriction gives

$$
 \sum_{j\ {\rm possible}} R_0(j)/j
    \le\sum_{\lambda=2,4,8,\ldots}\frac{2}{\lambda}
          \sum_{1.48 T\le r\le8T}R_0(r)/r=O(1).
$$

Restrict $j\le H_0$ before applying the same two-form estimate. Thus contacts against the permanent short sites cost $O(N\ell/L^2)$. Deletions from the two prime reserves cannot touch each other since both are even. Other free neighbours were filled.

It remains to compare the permanent pairs at cofactor bound $8T$ and start $a$ with $P_b(Z_T)$. The fixed-factor change costs $O(N\ell/L^2)$ as above. In the strip of width $O(N\ell/L)$ use the same two-form upper sieve, with its count of points in an arithmetic progression bounded by the strip width divided by the modulus plus one. The main term scales with the width and the remainder per cofactor pair is still $O(N^{.94}L^2)$. All cofactors are below $L^7$, so after summing the strip costs $O(N\ell^3/L^3)+o(N/L^2)$. This proves (4).

Formula (4) gives an additive estimate for actual correlated pairs of large prime multiples. It does not replace those correlations by an independence assumption. Equation (1) is a relative result with a more complicated finite input. Neither formula gives a zero-error criterion for a counterexample in the unresolved ranges.
