# Two common omissions and a prescribed largest denominator

Let $k=2^{2402}$, $J=2403$ and $M_0=2^{2^{10000Jk^2}}$.

**Common omissions.** For each integer $M\ge M_0$ there exists an integer $z$ with $.332M<z<z+1\le M$ such that **every** subset of $\{1,\ldots,M\}$ whose reciprocals sum to one omits both $z$ and $z+1$. The pair can depend on the cap. It is independent of the subset.

**Consequence for Erdős 287.** For every integer $r\ge1$ for which $M=10\cdot3181^r\ge M_0$, there is an exact sum ending at $M$. Every such sum in increasing order has successive denominators differing by at least three somewhere. In particular this settles the assigned $r=2^{2^{8200}}$. This result on its own allows a list with a different maximum to start above the pair.

## Proof and verification status

This is a paper proof from [named external results](Sources.md). See the [verification limits](Evidence.md). The [direct sieve proof](Sieve.md) replaces reliance on a numerical table. The argument uses no hypothesis about all Dirichlet zeros. The [later G41 result](../g41/README.md) uses a different placement and cutoff.

1. [Setup](Setup.md) constructs the four groups of tests and returns to the original exact sum. Its top-row calculation and telescoping family are independent of the prime estimate.
2. [Characters](Characters.md) reserves a single possible exception before the test forms. The products used in (4) and (5) are at most $2x$, as in the reduction.
3. [Preparation](Preparation.md) states the uniform estimate (6), separates label and level restrictions and proves the placements. [Smooth](Smooth.md) handles a free smooth variable. [Columns](Columns.md) restores the progression mean and [OffDiagonal](OffDiagonal.md) controls the surviving frequencies. [Spectral](Spectral.md) uses the signed classical square before the later threshold in the public formalisation.
4. [Price](Price.md) applies (6) to obtain the three sample bounds. Both sieve ranges omit the reserved prime when present. The weighted mass of ordered hits in distinct groups is at least .06. The hits at one argument give consecutive sites forbidden by the full prime rows. For the stated family a selected denominator is at most $.3M$ and the maximum is selected, so the sites are between selected denominators.
5. The [.540 calculation](lean/G39Costs.lean) and [finite implication](lean/G39One.lean) have Lean checks. The prime estimate comes from steps 2–3. Only one pair is needed.

The secondary unmarked estimates, the limit on one real packing argument and the G35 application have distinct scopes. The reviewer did not receive all of the G35 data. Those issues are assessed separately.
