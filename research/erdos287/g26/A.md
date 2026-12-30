# A · More labels do not create a saving on the paired restriction

**Reject the proposed comparison on this restriction.** Conditional on the G23 projection hypothesis below we can extract a growing number of shared labels. Even retaining all collisions and combining many completions linearly, the whole guarded block has the same geometric value at every finite place as over the rationals. A larger table could have additional value outside this block. This is a limitation of this way of estimating it.

## Audit of the conditional input

Use $N=M$, natural $\ell=\log N\ge4800$ and $1.04\le h=\log(M/m)\le1.92$. There is no minimum-width assumption. These size conditions allow, for example, the *parameters* $M=5^{24}2^{16945}+1$, $m=\lfloor M/4\rfloor$ in the first interval of the older G24 analysis. No example of a counterexample is known.

Start with a hypothetical exact cover. Its reciprocal sum lies on G23's initial grid. The assumed preparation has to preserve both endpoint ones and all required edges. It needs a common multiplier, a supply of disjoint even correction sites, neighbours selected at fixed nondivisors next to the pools, and subset sums covering the indicated residues and grid interval. These are prior paper inputs. They do not follow just from the number of solutions. The projection domain avoids the nondivisors and correction sets and their neighbours. It can depend on the starting cover but must precede all assignments.

The final transfer checks out conditional on those inputs. Writing $H$ for nondivisors and $G$ for correction sites, fixing the $H$ bits and filling adjacent movable sites leaves no misses for this input. Forcing $G$, its neighbours and the outside neighbours of the prescribed sites preserves those bits. The bounds for the two masses are
$$
(.5+.501\cdot .0371)h+3/m+24(201/\ell^{14}+102/\ell^{11}+.0001)<.999,
\qquad
(1-.0371)h-8(201/\ell^{14}+.0001)>1.0006 .
$$
The first increases with h at fixed scale using $m=M e^{-h}$, the second is smallest at 1.04. The grid correction on the long rows loses at most $8/\ell^{11}$, and a single addition changes at most one pool. The corrected jumps are below one sixth of the mass of the last reserve. Crossing one plus half that reserve leaves an excess between one third and two thirds of it. Its removal is supported on guarded even sites. This uses the representability assertion of the reserve. This calculation assumes the projection and preparation hypotheses. No proof of those inputs is included here. The analytic preparation has not been formally established by this review.

## A family with controlled collisions

Write $K=\lfloor N/10000\rfloor$. Split the interval into consecutive blocks of four and keep those entirely in the common domain. There are at least $\lfloor |I|/4\rfloor-.112N$ such blocks since one bad site spoils at most one. This exceeds $K$ using $|I|>.618N$. Take $k=\lfloor K/4\rfloor-1$ blocks and reserve one further block. Prescribe 1111 on the reserved block for the original comparison. In each used block force the two outer sites to be selected. The middle pair is $(a_i,a_i+1)$ in increasing order. Select its left member for $i\in J$, the right member otherwise, with $|J|=h_0=\lfloor k/2\rfloor$. The projection produces a completion for every J. We prescribe the guards explicitly so they are fixed even if the other completion bits vary.

Take three legs at distinct points of an equilateral triangle of side one. The first records left selections J, the third all choices outside the pairs. The second index is an $h_0$-subset $K'$ and its selected sites are indexed by $[k]\setminus K'$. If $J\ne K'$, some index in $K'\setminus J$ is missed. When $J=K'$, the internal mass is a constant plus
$$
t(J)=\sum_{i\in J} 1/(a_i(a_i+1)).
$$
Each fixed value t has a nonempty class of completions $C_t$. They work for every J of that value since the guards isolate the pairs. Different values have disjoint completion sets by exactness. A chain of subsets moving one selected index right by one into an empty place runs from the leftmost to rightmost subset in $h_0(k-h_0)$ steps. Each strictly decreases t. Thus the number r of classes obeys
$$
h_0(k-h_0)+1\le r\le {k\choose h_0}.
$$
Taking one representative and one completion per class yields a unit diagonal. Grouping the first two legs against the third gives matrix rank exactly r, by disjoint supports. This also bounds the number of jointly recoverable diagonal labels by any linear point maps, including after powers, where the bound becomes $r^n$.

## The one redesign and its cost

Retain **all** patterns and combine completions linearly. After dropping zero coordinates the block is
$$
\bigoplus_t \left( \sum_{J:t(J)=t}e_J\otimes e_J\right)\otimes {\bf1}_{C_t}
$$
where each completion vector is in its own third-leg subspace. The sum is a direct sum on all three sites. A local operation can replace a vector of ones by a single unit and the inverse construction can duplicate it. Both use integral entries. The alternative compression sending every completion in a class to the same unit with summed coefficients produces weight $|C_t|$. Its real Euclidean operator norm is $\sqrt{\max_t |C_t|}$. Divisibility of that count is introduced by the summation. Selecting one completion still works on the input.

Let $w>0$ be the width of all sites and $d$ the distance of the first two. With $m_t$ patterns in class t, the wire law, single-site normalisation and direct-sum rule give exactly
$$
 H(T_*)= P_{p,\lambda}(T_*)=w\log\sum_t m_t^{d/w}.
$$
Here $T_*$ is the guarded block. The formula includes all collisions and uses only [Eto, Definition 5.12 and Lemma 5.14](https://arxiv.org/html/2612.39031v1). Equivalently one may extract a wire of dimension $\binom{k}{h_0}$ by sending one completion per class to 1 and all others to 0. Even a bound linear in k on log scale is compatible with every prime. By the continuity argument in [E](E.md), any approximation of a power agreeing modulo p on this block must retain at least n times the displayed value in global price. This applies to a restriction of the full indicator too. Any claim using a strictly higher value of the full table needs a separate proof.

**Single-defect falsification.** Prescribe 1001 instead of 1111 in the additional four-site block. This stays within K prescriptions. The same G23 statement gives exactly one missed pair there. In the comparison table allowing precisely that miss, the t classes and their multiplicities are unchanged. The completions can change, but the formula is identical. The argument cannot distinguish these two outcomes by the extracted value. This comparison needs a common starting cover and is conditional. It does not construct a list with a single defect unconditionally at these sizes.

**Reopen only for** a lower bound sensitive to a coverage constraint outside this block, with a separately justified local loss. The result does not exclude other layouts or other objects.
