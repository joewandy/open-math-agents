# Lean certificates for G41

See the [combined Lean replay](../LEAN.md) and [reproduction guide](../REPRODUCE.md).

## Completion at one shift

[G41Pack](G41Pack.lean) proves the tail step of [the reversed packing](../reverse/Packing.md). At the lower endpoint $w$ put

```math
X=w-s,\quad Y=u-d,\quad Z=A-2w-f,\quad G=b-w-r.
```

A feasible prefix has some shift $0\le x\le\eta$ for which $X+x,Y,Z-2x,G-x$ are nonnegative. Assume $Y+Z=2G+\tau$, $\tau\ge0$. Each remaining slot $p$ must be nonnegative and at most $2\eta+\tau$. The sum of earlier tail slots plus $2p$ must be at most $X+G$. These doubled tests suffice even without ordering the tail.

**completion** finds one $W=w+x$ feasible for the prefix and every subsequent placement. A shared slot subtracts $p$ from the first capacity. An unshared slot subtracts $p$ from the last capacity and places two copies of $p$ in the middle capacities as DD, DF or FF. **fixed** proves that a shift can be kept as soon as $X+x$, $Y$ or $Z-2x$ is at most $\tau$, even without the individual slot ceiling. Otherwise both endpoints are feasible. The proof uses one endpoint to certify that a choice is possible and retains the full set of shifts consistent with that choice for the induction.

## From six inequalities to a gap

[G41Score](G41Score.lean) adapts the [G35 comparison](../../g35/lean/G35Score.lean). **separated** obtains two occupied groups at one sample point, with index difference from three through eight. It assumes nonnegative weights and six moment inequalities for $T\ge35$, price $3.398$, long fraction $0.474$ and error $10^{-5}$. **margin** verifies the positive surplus for this whole range. Separately, **rate** proves

```math
\mu+3.511\nu+e<3.398
 \quad\text{if}\quad
 \mu\le3.273362,\quad \nu\le0.035254,\quad e\le0.00050.
```

[G41Main](G41Main.lean) uses the same sample and occupied groups for the arithmetic geometry. **crossPair** applies [G32 exclusion](../../g32/lean/G32Core.lean) to obtain a common omitted pair $z,z+1$ with $1000N\le2718z$ and $z+1\le N$. **uniform** then applies [G33 saved](../../g33/lean/G33Count.lean) to conclude that every strictly increasing unit sum with first denominator greater than one and maximum $N$ has a successive gap of at least three.

The prefix coverage, construction of the sample and geometric data, numerical integrations, distribution estimates, six moment bounds and effective onset remain outside these certificates. The packing result and scalar price calculation are separate from the conditional gap implication.
