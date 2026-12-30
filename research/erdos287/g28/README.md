# G28 · One maximum can force many missed pairs

[Reproduce the results](Verification.md) · [Formal statements](proof/G28Audit.lean) · [The proof in words](Endpoints.md)

For every integer $X\ge 2^{17000}$, there is a largest denominator $N$ between $X$ and $1181X$, including the left endpoint and excluding the right, with two properties.

1. A sum of distinct unit fractions with denominators greater than one can equal one and end at $N$.
2. **Every** such sum ending at $N$ misses more than $0.01033N$ adjacent pairs of integers between its first and last denominators.

This is a [Lean theorem](proof/G28Audit.lean). There are also at least **7,997** distinct attainable maxima in $[X,65536X)$ with more than $0.00489N$ missed pairs each. The factor 1181 is optimal for this family of tests at cofactors 16 through 24, even allowing every prime base. Neither conclusion extends G27's continuous exclusion range. Erdős 287 asks for a gap of at least three in every such list. The theorem here identifies some maxima on every scale and leaves the general question open.

## What the count means

For a list starting at $m$ and ending at $N$, count a pair when **neither** $i$ nor $i+1$ is selected, $m\le i<N$. A gap from 10 to 14 misses the pairs $(11,12)$ and $(12,13)$, so it costs two. A gap of two costs zero. The original question asks whether this count must be positive. All percentages below divide by $N$.

Take a positive integer $k$ and put $t=1181^k$, $N=16t$. In an exact sum, the selected multiples of $t$ must pass a divisibility test together. They include $16t$. When $N\ge 2^{17000}$, the first two multiples can occur in three ways. An exact sum can include just $t$, just $2t$, or both. It is impossible to omit both. Every list therefore starts at or before $2t=N/8$. The whole list along with the immediate successors of its entries has harmonic mass at most two. This forces many missed pairs when the first term is that low. At $N=24\cdot20107^k$ the same reasoning needs **three** alternatives. Even checking every two of them separately loses the contradiction.

[The formal theorem](proof/G28Audit.lean) proves the quantitative lower bounds and the attainability of each permitted pattern starting at 2. The next table includes **written proofs** of matching asymptotic costs, via [the short proof](Leading.md) and the fuller arguments in [Optimal](Optimal.md) and [Fixed](Fixed.md). The exponent tends to infinity. The decimals give the limiting proportions.

| What the exact list must keep | Limiting minimum of missed pairs divided by $N$ |
|---|---:|
| Either example maximum with first denominator free | $\mathrm e^{-2}-1/8$, about 1.03353% |
| $16\cdot1181^k$ with $1181^k$ required | $\mathrm e^{-2}-1/16$, about 7.28353% |
| Either example maximum with first denominator 2 | $1/\mathrm e$, about 36.78794% |

The [G27 construction](proof/G27LongMask.lean) realizes a prescribed row in an exact sum starting at 2. Fixing that first denominator already incurs the cost in the last line. To minimize the loss with the first denominator free, the written construction has to preserve both endpoints.

## How far this goes

* [Scale, spacing and location](Endpoints.md) explain why the result holds throughout whole families, and locate examples in **both** strict ranges left by G27. A separate integer calculation counts 260,502 maxima in the first and 8,870,129 in a slice of the second. These are counts in historical G27 windows. They can overlap the G29 intervals and earlier exclusions.
* [Prescribed rows and neighbours](d/Return.md) give a joint exact-completion criterion in a central interval. A [boundary example](d/Boundary.md) shows why two successful separate checks can still give the wrong answer.
* [The latest start and least loss](Optimal.md), [the first correction](Parity.md) and [fixed endpoints](Fixed.md) describe how the answer changes with the specified bits. [Repair](Repair.md) uses the **same word** for both bounds on mass, then proves an explicit error when recovering an exact list. [Refinements](Refinements.md) gives an asymptotic comparison even when the linear term vanishes, using additional assumptions stated there.
* [Frequency and the remaining gaps](Reach.md) prove on paper that the endpoint obstruction has density zero even with growing cofactors. [Comparison](Comparison.md) distinguishes the results from Allen's attainable maxima and Sloan's estimates for missed pairs.

## Which parts can be checked?

[Verification](Verification.md) separates the Lean statements from the finite computations and the written arguments. The [first-denominator iteration](b/Propagation.md) and [composite contacts](c/Supply.md) illustrate why the available constraints leave other maxima unresolved.

For the later application to late starts, read [Optimal, sections 1 and 2](Optimal.md#1-an-endpoint-test-with-an-attainable-bound), [Return](d/Return.md#statement) and [the effective count](Reach.md#effective-proof). The [background notes](background/README.md) include the earlier reserve and Fourier arguments needed for this construction.

## Sources and credit

[Allen's Theorem 3](https://hexagonmath.org/pdf/2612.02249v1#page=2) already gives eventual attainability in the two example families given a modular witness. [Sloan's day 27 report](https://github.com/sloan111/open-math-agents/blob/7fbeb53179d1302af6659661c4100a7bb89911c4/research/erdos287/day27/report.md) supplies broader asymptotic bounds used where specified in [Refinements](Refinements.md). See [Comparison](Comparison.md) for the precise differences in scope. The analytic arguments cite the prime estimates of [Rosser and Schoenfeld](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7). [Chen](https://hexagonmath.org/pdf/2611.01291v1#page=5) and Allen inform the additional threshold estimates. These written inputs are separate from the Lean proof.

This package uses Lean and Mathlib and includes earlier proof modules and arithmetic routines from this project. It was developed with OpenAI Codex. The [Apache 2.0 licence](LICENSE) covers the code. Linked third-party material remains with its authors.
