# C · Can joint weights make the local comparison cheaper?

**Reject the comparison against the labels certified in A, for both proposed weights.** There are real differences between the divisibility patterns. They cannot give enough combined precision against that lower bound once we charge the sizes of the coefficients. A stronger value of the full table remains an open possibility. The conclusion covers all spans whenever the indicated restriction exists.

## Data and two choices of coefficients

Take the indicator of the exact endpoint-preserving covers. In one layout the three indices are the selections in the three residue classes modulo three. In the [A layout](A.md) the indices are the two sets of choices on the pairs and the outside selection. Use three distinct sites at the vertices of a unit equilateral triangle. In **either** layout each entry determines the whole selection, so attach
$$
 u_i=\sum_{s\in S,\ s\equiv i\bmod 3} L/s,\quad L=\operatorname{lcm}(1,\ldots,M),\quad
 g_i=\gcd(L,u_i),\quad g=\gcd(g_0,g_1,g_2),\quad h_{ij}=\gcd(L,u_i-u_j).
$$
Exactness is $\sum_i u_i=L$. Coverage specifies the pattern of allowed entries in addition to that equality. The unweighted value of each allowed entry is 1. In the residue layout, multiplying separately by nonzero functions of each index, for instance by the three $g_i$, is invertible at each site over the rationals. Such rescaling leaves the global price unchanged. Its inverse may have denominators at p. There is no assumption that the change preserves the local price.

Try $g$, then $d=\prod_{i<j}h_{ij}$. For each tensor, assuming nonempty support, divide all its nonzero coefficients by their **common** positive gcd. This leaves integers, preserves the global price and charges only the remaining Euclidean norm. A common scalar c contributes $\log c$ to the log norm and exactly $\sum_p v_p(c)\log p=\log c$ to the available divisibility. An entry-dependent divisor has no such cancellation as a common scalar.

### Local effects before common scaling

At $p^e\Vert L$, the exponent in g is the largest $j\le e$ for which all three weights are zero modulo $p^j$. The exponent in d adds the three corresponding pairwise agreement depths. In particular p divides d exactly when two weights agree modulo p. At 2 every triple has a repeated residue. At 3 the full power divides both $u_1,u_2$ by construction and $u_0$ by exactness, hence $3^e\mid g$ and $3^{3e}\mid d$ when $3^e\Vert L$. These forced factors must be removed. At 5, the triples $(1,1,3)$ and $(0,1,4)$ both sum to zero modulo 5. Only the first loses its d coefficient. Both retain g. These are residue examples, with no assertion of realisability by a cover.

On an exact list the remaining variation is constrained. In the notation of the [arithmetic proof and controls](Controls.md),
$$
 X=\prod_i(g_i/g),\qquad Y=d/g^3,\qquad
 X\mid L/g,\quad Y\mid L/g,\quad \gcd(X,Y)\mid 2,\quad XY\mid 2L/g .
$$
Two zero weights force a third. Two zero differences force all weights equal, hence zero away from 3 by the sum. The full power at 3 was already handled. This proves pairwise coprimality within each triple of reduced divisors. A power dividing both X and Y leaves one zero weight and two equal units after reducing by g, so it divides 2. This establishes the displayed constraints. In particular the factor $g^3$ in d is generally **entry dependent**. It cannot simply be discarded over the whole support. No bounded nonzero local rank follows just from a count of divisible entries.

## A quantitative test including all colliding labels

This paper argument extends [E](E.md) under exactly its price hypotheses. It needs no formula for the missing part of the full tensor. Apply it to either primitive integral tensor T above, or to any other nonzero integer weighting on the same support.

In the residue layout, a coordinate diagonal of size r gives precisely inequality (1) of E. In the paired layout retain **one fixed completion per distinct value** in A and **all** patterns realising that value. The resulting array has entries $a_{tj}\ne0$ at $((t,j),(t,j),t)$, $1\le j\le m_t$, and zero elsewhere. The index t denotes a partial sum and j a pattern. This construction uses coverage to forbid mismatched patterns and exactness to separate the completion classes. The estimate below is unconditional as a statement about any tensor having this restriction. Its application to counterexamples via A depends on G23.

Write w for the width of the three sites and D for the distance between the first two. Put
$$
 \alpha=D/w\in(0,1],\quad Z=\sum_t m_t^\alpha,\quad
 G=w\log Z,\quad \pi_{tj}=m_t^{\alpha-1}/Z .
$$
The width is monotone under inclusion. Each class in the restriction is a weighted copy of the identity matrix between the first two sites, accompanied by a single third index. Global rescaling on the first site removes all its weights. The direct sum over t therefore has price G. The probabilities $\pi_{tj}$ sum to one.

Suppose for each p in a finite set a rational approximation to $T^{\otimes n}$ agrees modulo $p^{b_p}$ and has global price at most $n(G-\delta)$ for some fixed $\delta>0$. For any $n\ge1$ we have
$$
\boxed{ (1-e^{-n\delta/w})\frac{\sum_p b_p\log p}{n}
 \le \sum_{t,j}\pi_{tj}\log|a_{tj}|
 \le \log\|T\|_2-\tfrac12\mathcal H(\pi) },\qquad
 \mathcal H(\pi)=-\sum_{t,j}\pi_{tj}\log\pi_{tj}. \tag{2}
$$
This gives a strict limiting deficit whenever more than one pattern is present.

**Proof.** Fix p. For a word of classes $\tau=(t_1,\ldots,t_n)$, put $M_\tau=\prod_i m_{t_i}$. Retain the $k_\tau$ words of patterns in that class whose coefficient product has valuation below $b_p$. Restrict the first two sites to the retained patterns and the third to their classes. Divide on the first site by the corresponding coefficient products. As in E the result for the approximation is locally integral and congruent to the retained unit block modulo p, even off its support. Its price is bounded below using local continuity at fixed n and arbitrarily large local parameter. The unit block has exponentiated price $\sum_\tau k_\tau^\alpha$ by the same direct sum rule as in A. Hence
$$
 \Pr_{\pi^{\otimes n}}(\text{retained})
 =Z^{-n}\sum_\tau M_\tau^\alpha k_\tau/M_\tau
 \le Z^{-n}\sum_\tau k_\tau^\alpha
 \le e^{-n\delta/w}.
$$
The first inequality uses $x\le x^\alpha$ for $0\le x\le1$. An empty retained set satisfies this directly. The expected valuation is $n\sum\pi_{tj}v_p(a_{tj})$, at least $b_p$ times the excluded probability. Multiply by $\log p$ and sum over p for the first inequality of (2). For the second use concavity of log on the numbers $|a_{tj}|^2/\pi_{tj}$ with probabilities $\pi_{tj}$. Their mean is the sum of the squared restricted entries, at most $\|T\|_2^2$. This proves (2).

For a direct comparison, the local price of the restricted tensor at parameter $\lambda>0$ is
$$
 w\log\sum_t\left(\sum_j |a_{tj}|_p^{\lambda/D}\right)^\alpha .
$$
Use the arithmetic-geometric mean inequality inside each class, then the weighted version over the classes with probabilities $m_t^\alpha/Z$. The result is at least $G-\lambda\sum\pi_{tj}v_p(a_{tj})\log p$. Thus the same ceiling on total positive losses relative to G holds after dividing by $\lambda$.

**Scope and reopening.** These estimates concern the same input, restriction and functional throughout. The full weighted table with many completions per class could have higher global value. No estimate here bounds losses measured from that unknown higher value. To reopen, exhibit a source of extra value and a local approximation with a net gain against the norm for that same table. Further divisibility counts cannot supply that missing comparison. The scalar and uniform word estimates in E have Lean checks. The distributional extension (2) is a paper proof, with [synthetic tests](stress.py) for the counting step only.
