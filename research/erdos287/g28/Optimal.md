# How late can the list start, and how many pairs must it miss?

**Paper theorems for review.** Here the last term $N$ is fixed and the first term is part of the problem. There is no initial witness. The [Lean result](Endpoints.md) proves the forward bound and realizes all permitted patterns starting at 2. We now construct lists starting at the best possible site in the cases which cause the obstruction. We also obtain an asymptotic formula for the fewest missed pairs at **every** attainable maximum. The construction and analytic estimates below are additional to the Lean result.

Let $L=\log N\ge4800,\ \ell=\log L,\ c=\exp(-2)$, $B=\lfloor\sqrt N\rfloor$, $Q=\operatorname{lcm}(1,\ldots,B)$. Use $R(S)=\sum_{n\in S}1/n$. A list is a subset of $[2,N]$ with $N$ selected and $R=1$. Define

$$
 m_*(N)=\max_S\min S,\qquad G(N)=\min_S g(S),\qquad
 g(S)=\#\{i:\min S\le i<N,\ i,i+1\notin S\}.
$$

The two optima can use different lists. Tests on simultaneous conditions always use a single list.

## 1. An endpoint test with an attainable bound

If $N\mid Q$, take the sole seed $F=\{N\}$. Otherwise there is a unique prime $p$ with a power greater than $B$ dividing $N$. Let $q$ be the **least** power of $p$ greater than $B$. A seed is a subset $F$ of all the multiples of $q$ through $N$, containing $N$, with $QR(F)$ integral. Equivalently $q\nmid\operatorname{den}R(F)$. The other prime factors cause no restriction since cofactors of $q$ are at most $B$. Whole masks include their zeros.

There is a list **if and only if** there is a seed. In the affirmative case put

$$
                         \Phi=\max_F\min F .
$$

We have

$$
           \boxed{\min(\Phi,\lceil .36N\rceil)\le m_*(N)\le\Phi .}    \tag{1}
$$

In fact every seed can be realized with no other denominator below $\lceil .36N\rceil$. The same argument tests *both* prescribed endpoints for any $2\le m\le .36N$. Require, on each least-above-$B$ row containing either endpoint, a single grid mask supported in $[m,N]$ containing all endpoints on it. An endpoint dividing $Q$ is free of these tests. The conditions are necessary and sufficient.

**Proof.** No site through $N$ belongs to two such rows at different primes. Off the row at $q=p^i$, all denominators have valuation below $i$, and so does their sum's denominator. This proves necessity. For sufficiency use the chosen masks and any required endpoints dividing $Q$. Their union $F'$ has mass on the grid $Q^{-1}\mathbb Z$. Each whole row costs at most $(1+L)/\sqrt N$. Even allowing $1/m$ for a free first endpoint gives $R(F')<.501$.

Use the [two reserves and crossing](d/Return.md) in the tail $[a,N]$, $a=\lceil .36N\rceil$. The same construction works at $a=\lceil N/3\rceil$. Keep the whole chosen rows, including their zeros. Omit every other site carrying a proper prime power $>B$ or an ordinary prime $>N/H$, where $H=5\cdot10^{11}L\ell^6$. Call these two types of sites $X,Y$, respectively. Sites outside the tail are used only when in $F'$. Keep $N$ even when it divides $Q$.

Start with $F'$, the small grid reserve $C$ of mass $w$, and the prime reserves $J_p$ for all remaining ordinary rows $B<p\le N/H$. Skip any fixed row, including a long one. There is no intersection with the fixed ends or the chosen rows. Both reserves lie above $.5N$ and below $N$. Add the other free sites of the tail one at a time. At each step delete a freshly determined subset of each $J_p$ to make that row integral on the grid. Only one row can change per step. The corrected initial mass is below one, since $R(J)<.02/(L\ell^2)$ for their union $J$. At the end it is at least

$$
 h-.012h-R(J)-1/L^3>1+w,\qquad h=\log(N/a)>1.02 .
$$

Indeed the missing mass in $Y$ is at most $.012h$ by the same partial summation as [Return, §3](d/Return.md#3-one-path-to-exact-mass), valid for $h\ge1.02$. The sites in $X$ and at most two fixed rows cost less than $1/L^3$ in this tail. The bounds for the reserves depend on $N$, not on the lower endpoint. Each upward jump is less than $w/6$, so at the first crossing of $1+w/2$ delete a subset of $C$ of the exact excess. This gives all the sufficiency assertions, including the prescribed first endpoint when required. Taking an optimal seed proves (1).

## 2. Computing the part of the endpoint bound relevant to coverage

Suppose $N=Kp^e,\ K<p,\ t=p^e,\ e\ge1$. Define

$$
 f=\max\{\min A:K\in A\subseteq[1,K],\ \sum_{j\in A} j^{-1}=0\bmod p\}.
$$

If there is no mask, there is no list. Otherwise

$$
            \min(ft,\lceil .36N\rceil)\le m_*(N)\le ft.             \tag{2}
$$

In particular if $f/K\le.36$, then **$m_*(N)=ft$**, even for arbitrarily long rows.

Indeed $t>B$. The upper bound follows from the actual top row. For the reverse take the whole maximizing mask at $t$. There is no mask for $K=1$. For $d=p^{e-1},p^{e-2},\ldots,q$, set $k=N/d$, an integer at least $2p$. After the previous cancellation, multiplying the higher sum by $d$ gives a rational number integral at $p$. To cancel its residue choose no term if it is zero. Otherwise insert $jd$ with $k-p\le j<k$ and the required inverse modulo $p$. This interval contains all residues, $p\nmid j$, and $jd\ge N/2$. The step reduces the valuation still to be cleared. These sites have different exact valuations, and all their other prime powers divide $Q$. We have constructed a seed with no extra term below $N/2$. Apply (1). This also proves the assertion for any specified allowed mask with its own minimum in place of $f$.

For completeness suppose $N\nmid Q$, $t=p^{v_p(N)}>B$ and now $K=N/t>p$. There is always a seed with minimum at least $N/3$. Select $K$ and the largest positive $j<K$ congruent to $-K\bmod p$ on the row at $t$, with no higher multiples of $p$ selected. For $K\ge2p$, $j\ge K-p$. For $K=p+r<2p$, use $p-r$ when $2r\le p$ and $2p-r$ otherwise. In either case $j\ge K/3$. Both cofactors are units. Apply the same descent. The equality $K=p$ is impossible by the definition of $t$. Together with $N\mid Q$ this covers every other maximum.

Thus the obstruction that **every** list must start at or below $13533N/100000$ at an attainable maximum is characterized exactly by a top row $K<p$ with $f/K\le13533/100000$. There is no extra obstruction to that start test hidden in the lower powers or in equality of mass. This characterizes one source of failure of coverage. Other sources can apply even when this test passes.

In particular for each of the [7,997 pairs](a/checked.txt) the latest possible start is exactly $fp^e$ throughout the stated size range. For the two examples $f=2$ at $(16,1181)$ and $f=3$ at $(24,20107)$, so both give $m_*=N/8$. The upper bounds use just the [formal row test](proof/G28Rows.lean). [High](proof/G28High.lean) and [Seed](proof/G28Seed.lean) prove the digit descent and construction on the square-root grid in Lean. [Start](proof/G28Start.lean) gives both sharp grid examples, the unconditional impossibility of any later exact start there, and a general equivalence for lower cutoffs $ap^e$ with $3a\le K$ assuming `Tail`. This hypothesis says every grid seed extends to an exact list using only new sites at least $N/3$ outside its row. It is supplied by the paper construction of §1, which actually works at $.36N$. The analytic extension itself has no Lean proof here.

## 3. Two estimates uniform in the maximum

As $N\to\infty$ through attainable maxima, uniformly,

$$
 \begin{split}
 m_*(N)&=\min\{\Phi,(N/\mathrm e)(1-\ell/L)\}
                       +O(N\log\ell/L),\\
 G(N)&=(cN-\Phi)_+ + O(N\ell/L).
 \end{split}                                                         \tag{3}
$$

Here $x_+=\max(0,x)$. In [Parity](Parity.md) we identify the first correction to the second line from the ordered changes in parity of the compulsory omissions. In [Repair](Repair.md) a different finite optimization, retaining whole rows at every prime, approximates both optima to within $O(\sqrt N\,L^4)$. The error there requires more information.

To prove the first line let

$$
   Z=\{j p\le N:p>1.47N/L\ {\rm prime},\ j\ge1\}.
$$

These sites are all forbidden in an exact sum. For $k=\lfloor N/p\rfloor$, a selected nonempty row would give a positive multiple of $p$ bounded above by $k4^k<p$, on clearing by the least common multiple through $k$. See the [elementary proof](background/alternate/README.md#why-we-can-use-the-same-prime-several-times). For $a\asymp N$ with $a/N$ bounded away from one, $h=\log(N/a)$, the theta bound in [Return](d/Return.md) gives

$$
 R(Z\cap[a,N])=h\ell/L+O(1/L),\qquad
 R(Y\cap[a,N])=h\ell/L+O(\log\ell/L) .                                \tag{4}
$$

In detail, for cutoff $N/K_0$ take $K_0=L/1.47$ or $H$. Sum prime reciprocals on $[(a/j),N/j]$, with weight $1/j$, first over $j<aK_0/N$ and then bounding the remaining $j\le K_0$ above by the unrestricted range. Their total harmonic weight in the latter part is $O(1)$. On all ranges the logs are $L+O(\ell)$, and partial summation against $\vartheta$ gives $h/L+O(\ell/L^2)$ per unrestricted range before the weight. Endpoint roundings cost $O(K_0/N)$ overall. Use $\log H=\ell+6\log\ell+O(1)$. Distinct rows here do not meet each other.

By (1) it suffices for the upper bound to consider $m_*\ge .36N$. Integrating the full harmonic tail gives $m_*\le 1+N/\mathrm e$. Subtract the compulsory mass from (4), obtaining $1\le h(1-\ell/L)+O(1/L)$. For the lower bound repeat the tail construction with

$$
           a=\left\lceil (N/\mathrm e)
                   \exp(-(\ell+10\log\ell)/L)\right\rceil .
$$

The more precise estimate for $Y$ in the preceding calculation is $h(\ell+6\log\ell+O(1))/L$. Thus the last mass exceeds $1+w$ for sufficiently large $N$. The first selected site is at least $\min(\Phi,a)$. This proves the first estimate in (3). The second follows from [the parity formula](Parity.md).

For either highlighted family the result is

$$
       \lim_{e\to\infty}\frac{G(Kp^e)}{Kp^e}
         =\mathrm e^{-2}-1/8=0.01033528\ldots .
$$

The deficit is of order $N$ even though individual alternatives at the same endpoints can be realized. The limit is taken along the whole family. No finite-window convergence or exclusion at intervening maxima is inferred.
