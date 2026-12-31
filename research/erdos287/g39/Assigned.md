# Return to the two assigned maxima

> This account describes the situation at G39. The [G41 comparison](../g41/compare/README.md) subsequently settled the sign at $a=8200$ on its analytic inputs. The $a=434$ case remains open here.

Let $r=2^{2^a}$ and $M_a=42\cdot30^r$ for $a=8200$ or $434$. Both admit exact lists starting at least at $\lceil.36M_a\rceil$, by [G28 (1)](../g28/Optimal.md). Indeed the largest prime powers in $M_a$ are $2^{r+1},3^{r+1},5^r,7$, all below $\sqrt{M_a}$. The single seed $M_a$ works. This is an application of the earlier **paper construction** of exact sums. It does not construct a counterexample.

Since $r<\log_2 M_a<8r$, compare the exact cutoffs after taking two binary logarithms.

| Choice | Four groups, common pair above .332 | Eleven groups, common pair above .37 |
|---|---|---|
| $a=8200$ | Above the cutoff. All starts through $.332M_a$ are covered. | Below the cutoff. |
| $a=434$ | Below the cutoff. | Below the cutoff. |

The same argument works for any cap above the first cutoff when the list ends at that cap and its first entry is early enough. For the larger example a pair actually returned near $.333M_a$ **could** lie wholly below a permitted start. The lower bound alone does not show what any particular pair is. The smaller example cannot be included by reinterpreting a logarithm.

## Rebuild the comparison at the assigned scale

Grant the ideal short square comparison of [G23](../g23/labels/README.md#two-bounds-on-the-off-diagonal-terms), even where no arithmetic transfer is available. At any $k$ admitted by the same onset formula we need $10000J k^2<2^a+3$, so $k<2^{a/2}$. The common short polynomial with total length $.019/2$ has ideal rate

```math
T\le .0095\, k\log(k)/(k-1).
```

This is increasing for $k>1$, by $\log k<k-1$. It follows directly by applying weighted Cauchy to the marginals on the simplex, as in the cited proof with $k$ coordinates. Hence $T<27.01$ or $T<1.43$, respectively. Even without arithmetic errors the comparison with price $R=3.4141$ and projection .48 requires
$(1-3R/11)T>2.52$, hence $T>36.5$. The bound $2/.535$ at the wider unmarked support of Challenge already exceeds 3.72. Combining that support with the signed price would require a new marked distribution argument.

## One redesign allowing nonuniform groups

Allow arbitrary masses $t_i\ge0$ with total $T$, locations, score multipliers and positive costs for different groups in the same Cauchy comparison. This tests whether it is the choice of eleven equal groups that causes the failure. For this test require incompatible group pairs to be justified by separation in $[1,e]$, the normalized distances sufficient at **all** starts. We use a representative position for each group. Give a common score with counts $C_i$ the ideal upper moments $t_i+Rt_i^2$ and the projected lower moment

```math
\left(\sum a_i t_i\right)^2+\lambda\sum a_i^2 t_i,\qquad\lambda=.5
```

for the square of $\sum a_i C_i$. This even grants the extra .02. At a sample with independent occupied set use weights $u_i$ whose sum on such sets is at most one, obtaining the upper bound $\sum a_i^2 C_i^2/u_i$. Omit zero weights and zero masses. Optimizing over the $a_i$ by Cauchy, a strict win requires

```math
\sum_i \frac{u_i t_i}{1+Rt_i-\lambda u_i}>1.              \tag{A}
```

Project the positions to the circle of circumference $L=3.72$. Every half-open arc of length one lifts to compatible positions, since each distance is less than one or greater than $2.72$. Retain just these constraints on $u$. There are finitely many different subsets cut out by arcs. For fixed $t_i$ the left side of (A) is convex in $0\le u_i\le1$. It suffices to test vertices of this bounded polytope.

Here is a direct description on the positive support of a nonzero vertex. If the support has size $n$, the restricted tight arc rows have rank $n$. Otherwise moving a little in either direction in their common nullspace contradicts extremality. The distinct tight rows are nonempty cyclic intervals on the sorted support, and none strictly contains another by positivity. If one row covers the circle's entire support, only $n=1$ is possible. Otherwise, at most one distinct tight interval can start at each index. All $n$ starts must therefore occur. On unrolling the indices the final index of an interval must strictly increase with its start, or the earlier interval contains the later. Over a full revolution the final index increases by exactly $n$, so all lengths equal some $m$. The constant vector $1/m$ solves all the tight rows, and rank gives uniqueness. Coincident positions cause no difficulty since the rows always include or exclude them together.

Averaging the arc condition gives $n/m\le3.72$. At constant $u_i=1/m$ the summand in (A) is concave in $t_i$. Equal masses maximize the sum, which also increases with the mass on the support. Thus the same test needs

```math
(1-R/(n/m))T>m-\lambda .
```

For $m=1,2,3$ use $n\le3,7,11$ respectively. For $m\ge4$ use $n/m\le3.72$ and $m-\lambda\ge3.5$. The [exact checks](assigned.txt) fail the necessary inequality in all four cases at both scales. They also check the cutoff ordering and the price at wider unmarked support. See the [reproduction guide](../g41/REPRODUCE.md).

This is a stopping test on a specified upper and lower comparison. It imposes no lower bound on the cost of all possible shift constructions or prime estimates. It does not exclude arguments that use the list itself to relax the geometric requirement. The [single-list trial](Lists.md) supplied no such restriction here. The simultaneous construction in Setup pays for up to $k-1$ incident differences per label, each of logarithmic size $O(k\log k)$. Treating the differences as freely divisible at a much lower cost would need a compatible translation at **every** shared prime. For instance differences from the edges $(0,5),(1,6)$ would demand both $u=0$ and $u=-1\bmod 5$. No construction reducing that growth and retaining the required locations was obtained. Neither G37 maximum has been ruled out for all starts. No new general endpoint is claimed.
