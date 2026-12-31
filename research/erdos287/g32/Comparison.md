# What the new comparison establishes

The question and bar for progress concern **all starts** in a finite, very large band. The baseline compares the outside reports. Here is a further check against the closest in-project results, with their stated, effective hypotheses. Take $A$ and $M$ to be the first and last denominator. Logarithms are natural.

| Earlier result | What it leaves in the target band |
|---|---|
| [G22 windows](../g22/windows/README.md) | A pointwise start condition $62.1A\le M$ is already impossible for a gap-free unit sum by harmonic mass. Restrictions on clusters of failures still allow an isolated maximum. |
| G22 classical weighted theorem and [G23 propagation](../g23/propagate/README.md) | The first tabulated row has six groups and a sufficient triple logarithm of 413. Even the underlying condition $\log\log U\ge10^{12} k^3\log k$ with $k=6\cdot 2^{180}$ requires a third logarithm above 400. The adjoining interval in that argument has log width $\log\log U/(10^5k^2)$, far too small to reach back to the band. The later rows cost more. |
| [G23 weighted theorem](../g23/weighted/README.md) | The proposed all-start threshold exceeds a triple logarithm of 8340. It also has different analytic inputs. |
| [G28](../g28/Optimal.md), equations (2) and (3) | At $7\cdot131^r$ the largest permissible start is $M/7$ by its written realization theorem. There is overlap with $A>M/e^2$. Its leading lower bound on the number of misses is zero here. The [G28 Lean row criterion](../g28/proof/G28Rows.lean) already excludes the two specific cofactor-eight examples $8\cdot269^r$ and $8\cdot761^r$, using the mask checks. |
| [G30](../g30/Sharp.md) and G31 | A large collection of successful maxima can skip an isolated maximum. Equality with another minimum that may be zero supplies no strict positive lower bound. |

In the second row, if $s=\log\log U$, the smallest $\log M$ in that window is $e^s-s/(10^5k^2)>e^s/2$. So moving the window cannot bridge the difference in the onsets. For G28 use $K=7,\ p=131,\ f=1$. The earlier exact powers of 131 with smaller exponent in the same large-prime row need no new assumption for the upper bound on the start, which follows directly from the top row.

**What changed.** G32 uses ingredients already present in G22, including the geometry of divisible shifts, a centered square and an upper sieve. G32 makes an intermediate bound on the first entry useful for a family for which it had left room. Working with that wider interval permits all six crossing distances, fewer labels than in G22's first tabulated row, and a direct proof for this band. The conclusion for the family is the gain. The individual analytic ingredients are not claimed as new. The independently interesting construction realizing the maximum would by itself say nothing about gaps in other lists.

The written theorem also applies beyond the band. It overlaps stronger tail results there. Within the band it proves a uniform statement for a class previously untreated by these criteria. It supplies no count of members previously missed by every other method, no positive-density conclusion and no claim of priority.
