# Replacing equality of mass by a two-sided test

**Paper theorem for review.** There is a quantitative way to keep one list through the arithmetic and coverage tests. Retain whole rows, a word of bits and two inequalities. This gives a lower bound for the optimal number of missed pairs. We prove that any such word gives a list of mass exactly one with few additional misses. The cost can be reduced to order $\sqrt N(\log N)^4$. This is a count of sites, so even that error does not distinguish zero from one.

The endpoints, seed $F$, $L,\ell,B,Q,R,m_*,G$ are as in [Optimal](Optimal.md), with $L\ge4800$. Unless stated otherwise only $N$ is fixed. A row in this note starts at the **least** power of a prime greater than $B$ and includes all its multiples through $N$. Ignore empty rows. Distinct rows are disjoint. The remaining sites divide $Q$. A legal selection in a row has mass in $Q^{-1}\mathbb Z$. This includes all the higher digits at that prime. The row containing $N$ is called the endpoint row, when it exists.

## A finite problem that permits every exact list

Let $H_0=5\cdot10^{11}L\ell^6,\ H_0\le H\le\sqrt N$. Retain

* all rows starting at a proper power,
* ordinary prime rows with prime $p>N/H$, and
* the endpoint row, even when longer.

All other sites are called free for the test. For $m\ge2$ let $E_m$ be the free sites in $[m,N]$. Use one word $W\subseteq[2,N]$ containing $N$, with $m=\min W$. Require

$$
 \text{legal masks on all retained rows},\qquad
               R(W)\le1\le R(W\cup E_m).                            \tag{1}
$$

In particular the selected and omitted sites on each retained row are identical on the two sides. Let $d_H$ be the minimum of $g(W)$ and $b_H$ the maximum of $m$ among such words. These extrema need not use the same word. One can condition both problems on a specific seed by keeping the exact endpoint row. With $N\mid Q$ keep $N$ itself.

The minimization can be done in principle by iterating over $m$ and legal masks. For fixed masks the upper mass is determined. Scan the interval, storing the least possible rational mass for each last bit and exact number of misses, adding $1/i$ for bit one and charging a miss exactly at a transition 00. Require both end bits. Test the least mass against one. No assumption that every intermediate mass occurs is built into this calculation.

## The bound

With $U=10^7L\ell^3,\ V=128\ell$, set

$$
 D=10^{12}\sqrt N L^3+
    \begin{cases}
      6UVN/(HL),& H<\sqrt N,\\
      0,&H=\sqrt N,
    \end{cases}
 \qquad \Delta=\lceil40LD\rceil .
$$

For **each** word passing (1) there exists an exact list $S$ ending at $N$, preserving the seed, satisfying

$$
       \min S\ge m-\Delta,\qquad |W\setminus S|\le4D,\qquad
       g(S)\le g(W)+\Delta+8D.                                     \tag{2}
$$

There is no limit on the number of *additions* above $m$. Some nonterminal masks can change. Conversely any exact list passes (1) with its actual bits, by the valuation argument in [Optimal](Optimal.md#1-an-endpoint-test-with-an-attainable-bound). Thus the problems are empty simultaneously. Otherwise

$$
           0\le G-d_H\le\Delta+8D,\qquad
           0\le b_H-m_*\le\Delta.                                  \tag{3}
$$

This works separately for each fixed seed as well. At $H=\sqrt N$ the advertised square-root order follows. There all nondivisors of $Q$ are retained. Using fewer rows can increase the error. The coarse choice $H=H_0$ is useful for the direct constructions [elsewhere](Optimal.md), while the strongest error in (3) uses a much larger input.

For the latest start there is an even simpler computation. Below $.36N$ a seed starting at least at the desired threshold suffices by (1) of [Optimal](Optimal.md). Above $.36N$ and through $1+N/\mathrm e$, maximize the selected mass on **each retained row independently** above the threshold, including $N$ if required there. Put in $N$ if free. These choices alone have mass below one by the large-prime bound in §2 below with $a>.36N$. Test the upper mass with every free position added. If it reaches one, (1) is feasible with a start at or above the threshold. In fact include the earliest free position as well when one exists, costing at most $1/a$. The resulting first selected site precedes or equals every free site in the interval. Conversely any feasible word supplies the upper mass test. This yields $b_H$ by monotonicity and (3) controls its possible overestimate. There is no corresponding independence among rows for minimizing missed pairs.

## 1. A smaller final reserve

We need $C\subset(.5N,.83N]$ of divisors of $Q$ with

$$
 \sqrt N L^2\le |C|\le 10^{12}\sqrt N L^3,\quad w=R(C),\quad
 [w/3,2w/3]\cap Q^{-1}\mathbb Z\subseteq\{R(A):A\subseteq C\}.         \tag{4}
$$

Use exactly the [G23 blocks](background/defect/reserve.md#construction), with **$\lceil10^9 L^3\rceil$** blocks per highest power $q=p^{v_p(Q)}$ in place of $\lceil N^{.4}\rceil$. Each block consists of $q u v t$ for distinct primes $p,u,v,t$. Choose $u<v$ in $(Z_q,1.05 Z_q]$, $Z_q=\sqrt{.5N/(qH_1)}$, $H_1=64L$. Use every prime $H_1<t\le1.5H_1$ other than $p$. The same ranges and eligibility bounds apply. Each site belongs to at most **12** blocks since its four prime divisors leave at most that many ordered choices for $p,t$, and then $q,u,v$ are determined. There are between $\sqrt N/L$ and $3\sqrt N/L$ choices of $q$ by the prime bounds in [Return](d/Return.md#2-two-reserves-that-avoid-the-pins). Each block has between 1 and $96L$ sites. This proves the stated size bounds.

Here are the changes in the [Fourier argument](background/defect/reserve.md#fourier-argument), to make the quantitative dependence explicit. For a grid target $x\in[w/3,2w/3]$ take independent bits of mean $x/w$ on $C$. After centering, the product characteristic function at frequency $z$ is the product of $f(z/n)$, where $f(t)=\mathbb E\exp(2\pi i t(\xi-x/w))$. We have $|f(t)|\le \exp(-\|t\|^2)$. The probability at $x$ is $1/Q$ times the sum of the real parts over centred residues $z\bmod Q$. Congruence modulo one suffices since $w<1$.

* For $|z|\le N^{.8}$, the sum of the absolute arguments of the factors is at most $800|C| N^{-.6}<1$. Use the centred cubic remainder and the real-part bound $1/2$ from G23. These real parts of the products are nonnegative. At zero the product is one.
* For $N^{.8}<|z|\le .18N$, the total cost is below $N\exp(-N^{.1})<.01$ using $n>.5N$ and $|C|\ge\sqrt N$.
* For larger $|z|$ take an open interval centred at $z$ of length $V_0=N/(4H_1)$. A site is bad if it has no multiple in it. A power fails if each block there has a bad site. In a block with none bad, all the multiples coincide since $quv>V_0$. Across such blocks they agree since the product of shared $t$-primes exceeds $N$, by the theta difference on the $t$-interval after removing at most two primes. At least one power must fail, since otherwise the common multiple of $Q$ would be too close to the centred $z$. With $s$ failures there are at least $s\,10^9 L^3/12$ bad sites. Each costs at least $1/(64H_1^2)$ in the squared distance sum. Hence the modulus is at most $N^{-10s}$. For fixed failing powers, the product of the good powers divides an integer within $V_0/2$ of $z$. When there are no good powers use $z$. The number of possibilities modulo $Q$ for the integer is at most $N^s$, with at most $2N$ offsets. There are at most $N^s$ failing sets. Summing costs less than $.01$.

Thus the probability is positive and (4) follows. This argument needs no particular ordering of the elements of $C$. It does not require their exterior neighbours to be selected.

## 2. Enough free mass when moving the start

Integration of the explicit theta estimate of [Return](d/Return.md) against $1/(x\log x)$ gives

$$
             \sum_{\sqrt N<p\le N}1/p\le\log2+1/L<.695.
$$

Indeed the endpoint errors sum to $5/(2L^2)$, and the integral of the error is bounded by $\int_{L/2}^L(u+1)/(2u^3)\,du$. On $[a,N]$, with $a\ge N/100$ and $h=\log(N/a)$, each ordinary row has mass at most $h/p+1/a$ by the integral test. The proper-power rows have at most $L^2N^{.75}$ sites altogether. Thus the mass of **all** nondivisors of $Q$ in that interval is at most

$$
             .695h+ 1.25506 N/(La)+ L^2 N^{.75}/a .
$$

In particular the divisors of $Q$ in $[\lceil N/100\rceil,N]$ have mass greater than $1.3$.

A much shorter interval will also be useful. If $m\le1+N/\mathrm e$ and $m-\Delta\ge N/100$, there are at least $.3\Delta/L$ divisors of $Q$ in $[m-\Delta,m)$. Use primes $r\in(.65\sqrt N,.99\sqrt N]$. The theta estimate at those ends gives more than $.6\sqrt N/L$ primes. For each $r$ the interval contains at least $\Delta/(2\sqrt N)$ multiples. Their cofactors are below $r$, since $r^2>.37N$, and they therefore divide $Q$. No multiple is counted twice because a product of two such primes exceeds the right end. Their total mass is at least $12D/N$.

## 3. The repair

On each unretained ordinary row take the [rectangular set](d/Return.md#2-two-reserves-that-avoid-the-pins) $J_p$, with no erasures. Put $J=\bigcup J_p$. There are none if $H=\sqrt N$. Otherwise

$$
        |J|\le2UV\pi(N/H)<6UV N/(HL)
$$

since $\log(N/H)\ge L/2$. Consequently $|J|+|C|\le D$ and their total mass is at most $2D/N$. They are disjoint from one another and the seed. Uniformly $D/N<10^{-6}$ by $H\ge H_0$. The inequality in (1) gives $m\le1+N/\mathrm e$ by integration.

Start from $W\cup C\cup J$. If its mass exceeds one, remove groups until it is at most one. Never remove the seed or the reserves. A group is either one selected free site or the entire selected part of a nonterminal retained row. This procedure terminates because the protected mass is at most $(1+L)/\sqrt N+2D/N<1$. Each changed retained row is now empty and legal.

Before the last removal the total mass removed is below $2D/N$, costing at most $2D$ sites. The last group costs at most $\sqrt N$ sites. **Only the rows removed** cost anything at the fully filled end of the path. Their total mass removed is at most $2D/N+(1+L)/\sqrt N\le3D/N$, even if the last free singleton had high mass.

Set $a=\max(\lceil N/100\rceil,m-\Delta)$. From this low word insert every still absent free site in $[a,N]$ one at a time. Keep any remaining earlier selected sites. At each step, including the initial one, recompute deletion subsets within $J_p$ independently by row to enforce the ordinary congruences, as in [Return](d/Return.md#3-one-path-to-exact-mass). The current mass is now on the $Q$-grid. The initial corrected mass is at most one. At the end, if $a=\lceil N/100\rceil$, the divisors alone give more than $1.3$. Otherwise the upper inequality in (1), the gain in the new strip, the loss of rows and the prime corrections give at least

$$
               1+12D/N-3D/N-2D/N>1+w.
$$

At most one $J_p$ changes at any step. An upward jump costs at most $100/N+2/\sqrt N<w/6$ by (4). Cross $1+w/2$ and remove the exact excess from $C$.

The only losses from $W$ are among the removed groups and the two final deletion sets, together at most $2D+\sqrt N+D\le4D$ sites. A lost site can add at most two missed pairs in the old span. Extending to the left adds at most $\Delta$ possible starts, and moving the minimum right does not create any. This gives (2).

[The finite Lean argument](proof/G28Repair.lean) combines [the G23 crossing](proof/Crossing.lean) with preservation of a protected subset, exclusion outside the upper set, a bound on deletions and the resulting charge for missed pairs. It takes as hypotheses the positive reserve and its coverage, the corrected path with the stated grid, span, endpoints, deletion budget and jump bounds, and the two bracketing masses. The existence of these ingredients here is proved on paper.

## What the estimate retains

For a particular word one can avoid removing any groups when $R(W)+2D/N\le1$. If also $R(W\cup E_m)\ge1+4D/N$ and $m\ge N/100$, there is no need to extend the span. Both endpoints and **all** retained masks then survive, with possible new misses only at the reserve deletions. The upper margin suffices since $w\le2D/N$, and only $w/2$ of excess is needed for the crossing.

The input (1) is necessary without any slack, the maximum can be arbitrary and the word can have any number of missed pairs. In return (2) controls the number and location of the extra misses, without ensuring zero. Even a perfect solution of the finite relaxation with $d_H=0$ would require further work on that last issue.
