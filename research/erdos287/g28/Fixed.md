# The cost of prescribing the first denominator

What did the return to an exact sum starting at 2 in [G27](proof/G27Inverse.lean) cost? With both endpoints $2,N$ held fixed, the fewest missed pairs are asymptotic to $N/\mathrm e$ at **every** attainable maximum. On the two example families, allowing the first denominator to vary instead gives $(\mathrm e^{-2}-1/8)N+o(N)$. This is a property of the endpoints. Even the best possible construction starting at 2 pays that cost.

The lower estimate below is formal. The matching construction is a corollary of the same paper argument as [Parity](Parity.md). It even allows one to keep the same complete patterns on the proper prime powers. This gives the cost of each alternative in the endpoint examples.

## Charging a specified subset

Use $R,g$ from [Optimal](Optimal.md). If $F\subsetneq S$ is any specified part of a unit sum with endpoints $m,N$, then

$$
            N+1\le \exp(2(1-R(F))) (m+g(S)+2|F|).                 \tag{1}
$$

Indeed within the **original** interval, charging selected sites and their successors covers every position except the right endpoints of missed pairs. Deleting $F$ uncovers at most $2|F|$ more positions, including the possibility of losing $m$ itself. The remaining mass can pay at most $2(1-R(F))$ in harmonic weight. Use the minimum weight for that many covered positions as in [Endpoints](Endpoints.md). [Lean](proof/G28Pinned.lean) proves (1) and in particular

$$
        g(S)\ge c_m(N+1)-m-2,\qquad c_m=\exp(-2+2/m),
        \qquad g(S)\ge (N+1)/\mathrm e-4\quad\text{if } m=2 .       \tag{2}
$$

## Keeping both endpoints and specified rows

Let $L=\log N\ge4800,\ \ell=\log L,\ B=\lfloor\sqrt N\rfloor,\ Q=\operatorname{lcm}(1,\ldots,B)$.
Fix $2\le m\le .36N$. In addition to both endpoints, one may specify arbitrary bits on sites divisible by a **proper** prime power above $B$, and on the multiples of up to $\lfloor L\ell^2\rfloor$ ordinary primes above $B$. Work in $[m,N]$. For each affected base, including those at the endpoints, take its **least** power above $B$ and require a whole extending mask on that row with mass in $Q^{-1}\mathbb Z$. An endpoint dividing $Q$ is free. These are simultaneous tests on all demands within each row. Call the data $\mathcal D$.

These conditions are necessary and sufficient. In fact one may fix each complete extending mask in advance. When the conditions hold let $G_{\mathcal D}(m,N)$ be the smallest number of misses on an exact list with all those requirements. Uniformly as $N\to\infty$,

$$
      G_{\mathcal D}(m,N)=(c_m N-m)_++O(N\ell/L).                   \tag{3}
$$

For the more precise expression use the signed minimum of [Parity](Parity.md#a-formula-without-any-unknown-exact-list) with **both** changes $c\mapsto c_m$, $\Phi\mapsto m$. Thus use zeros $Z$ starting at $c_mN$, signs on successive zeros at odd distance, weights $w_i=c_m N/i$, and the objective

$$
    P_m=\min_\sigma\left(\#\{\sigma_x=-1\}
                +\big(c_mN-m+\sum_x\sigma_x w_x\big)_+\right).
$$

Then

$$
       G_{\mathcal D}(m,N)=P_m+O(N\log\ell/L).                     \tag{4}
$$

In particular for $m\le(c_m-\delta)N$, fixed $\delta>0$, the first correction to $c_mN-m$ is positive and of order $N\ell/L$, with the G23 ten-layer input. The estimates are independent of the choice of compatible masks within the stated class. They give no license to combine two incompatible prescriptions.

### Cost of fixing the masks

Complete the required rows on the grid and leave all other proper-power rows empty. Necessity follows by separating the terms at the least power as in [Optimal, §1](Optimal.md#1-an-endpoint-test-with-an-attainable-bound). Distinct bases have disjoint rows. In particular the grid masks cannot select any member of $Z$. Indeed the prime in the definition of $Z$ does not divide $Q$, so the proof for a unit sum works for a grid mass as well.

By [Return](d/Return.md#3-one-path-to-exact-mass) the proper-power sites through $N$ number at most $L^2N^{.75}$. Their total mass even down to 2 is at most $(1+L)L^2N^{-.25}$, using the same sum of $N/d$ over powers $d>B$ and the bound $(1+L)/d$ per power. The extra ordinary rows, including at most two for the endpoints, cost at most $(L\ell^2+2)\sqrt N$ sites and $(L\ell^2+2)(1+L)/\sqrt N$ in mass. Thus the fixed mass is bounded by $1/m+o(L^{-A})$ for every fixed $A$, and the number of fixed sites is $o(N/L^A)$.

The proof of sufficiency in [Optimal, §1](Optimal.md#1-an-endpoint-test-with-an-attainable-bound) applies unchanged with these masks. Skip the fixed ordinary rows when building the prime reserves. The displayed bounds above cost less than $1/L^3$ beyond the first endpoint for $L\ge4800$. The final grid reserve avoids the whole rows and both endpoints. Thus the starting mass remains below one, the full tail from $\lceil .36N\rceil$ still has more than $1+w$ after corrections, and crossing gives an exact list.

### Lower bound with the first term already spent

For the finer estimate remove $m$ from $S$ but keep the span. Write $b_i$ for the remaining bits. Let $U,V$ be starts of 00 and 11. Then $|U|\le g(S)+1$ and

$$
 2(1-1/m)\ \ge\ \sum_{i=m}^{N-1}\frac{b_i+b_{i+1}}{i+1}
 =\sum_{j=m+1}^N\frac1j+\sum_{i\in V}\frac1{i+1}-\sum_{i\in U}\frac1{i+1}.
$$

Charge every remaining selected bit at most twice, always with weight at most its own reciprocal. Restrict $U,V$ to starts at least $c_m N$, obtaining $U',V'$. Removing the other $|U|-|U'|$ harmonic terms costs at most deleting the earliest ones. Exponentiation as in [Parity, (5)](Parity.md#lower-bound-for-any-one-list) yields

$$
    g\ge |U'|-1,\qquad
    g\ge c_m N-m-2+\sum_{i\in V'}w_{i+1}+
                        \sum_{i\in U'}(1-w_{i+1}).                 \tag{5}
$$

Use one equal edge per odd interval between forced zeros. The total error from charging a positive sign at the right end instead of the left is at most one by telescoping. A negative sign costs at least $1-w_x$ in the second inequality. This gives $g\ge P_m-3$ when $m\le c_mN$. If $m>c_mN$ and the difference is at most $|Z|$, the strip estimate in [Parity](Parity.md) loses only $O(N\ell^2/L^2)$ signs. For a larger difference the positive part vanishes and the adjacent forced pairs themselves number at most $O(N\ell^2/L^2)$ by the G23 two-form bound. All estimates are uniform since $\mathrm e^{-2}\le c_m\le\mathrm e^{-1}<.37$.

The ten-layer intervals in $(.37N,.99N]$ are always inside the actual span. Every equal edge there costs at least $\min(\mathrm e^{-2},1-1/(.37\mathrm e))>.005$ in (5). This proves the positive order assertion together with (3).

### Matching construction

Write $s=\sum\sigma_x w_x$ for minimizing signs, $\eta=\log\ell/L$, and let

$$
             a_0=\lceil c_m N\exp(s/(c_m N)+\eta)\rceil,\qquad
             a=\max(a_0,m).
$$

Make the alternating word on $[a_0,N]$ as in [Parity](Parity.md#constructing-an-almost-optimal-exact-list), with the chosen equal edges. Its mass is $1-1/m-\eta/2+O(\ell^2/L^2)$ by the same identity, since $-\log c_m=2-2/m$. If $a_0<m$, truncate it on the left. This only reduces mass and cannot add misses inside the remaining tail. Impose the fixed masks, including their zeros. Preserve the required sites below the tail and the first endpoint. Omit all other short ordinary rows as in the proof there. The changes to the word still cost $O(N\eta)$ sites. Apart from the cost $1/m$, the upward change in mass from the masks, endpoints and two reserves is $o(\eta)$.

For large $N$ the tail starts below $.37N$. When $m\ge3$, $c_m\le\mathrm e^{-4/3}<.27$, so $a\le .36N$ eventually. The final full tail has the required surplus. For $m=2$ the full tail has mass $1+o(1)$ and the additional first term gives a surplus tending to $1/2$ after corrections. The same single-site path and grid correction therefore produce an exact list with at most

$$
          \#\{\sigma_x=-1\}+(a_0-m)_+ + O(N\eta)
$$

misses. Use $a_0=c_mN+s+O(N\eta)$ to get (4). This also proves (3) since $|Z|=O(N\ell/L)$.

## Each joint alternative has a price

Take either example in [Endpoints](Endpoints.md), fix a complete allowed mask $J$ at $t=p^e$, and put $j=\min J$. By [the digit descent](proof/G28Start.lean), it extends to the full grid row with all additions at least $N/2$. The demand $m=jt$ is feasible. In any list realizing $J$, $m\le jt$. Use the original [mass inequality](proof/G28Mass.lean) for the lower bound even when $m$ varies, and (3) at $m=jt$ for the upper bound. Thus even if one specifies only the selected **low subset**, its smallest index determines the limiting minimum as a fraction of $N$.

| Family | Smallest selected low index | Minimum missed pairs divided by $N$, in the limit |
|---|---:|---:|
| $16\cdot1181^e$ | 1 | $\mathrm e^{-2}-1/16$ |
| $16\cdot1181^e$ | 2 | $\mathrm e^{-2}-1/8$ |
| $24\cdot20107^e$ | 1 | $\mathrm e^{-2}-1/24$ |
| $24\cdot20107^e$ | 2 | $\mathrm e^{-2}-1/12$ |
| $24\cdot20107^e$ | 3 | $\mathrm e^{-2}-1/8$ |

Each nonempty low subset occurs. Prescribing $m=2$ instead gives the **same** limiting fraction $1/\mathrm e$ for all these masks. For arbitrary attainable $N$, a seed already supplies the endpoint mask and 2 divides $Q$, proving the opening assertion. In particular the gap between the two limiting costs at the example maxima arises before any conjecture about rare prime pairs.
