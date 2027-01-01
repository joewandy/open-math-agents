# G41 · A gap for every starting point above an explicit cutoff

> **1 January 2027 update.** The [original G41 Lean development](../original/README.md) includes the subsequent proofs of the upper estimates and the lower interval certificates. This page records the earlier stage of 31 December.

[Collection](../README.md) · [Corrected proof](Theorem.md) · [Corrections](Review.md) · [Reproduce the calculations](REPRODUCE.md) · [Lean coverage](LEAN.md)

**The result is conditional on the stated analytic estimates.** It reduces the upper end of the range we still need to understand. Erdős 287 remains open here.

Let $1<n_1<\cdots<n_s=M$ be integers with $\sum_i1/n_i=1$. The question is whether some successive difference is at least three. For instance, the list $(2,3,6)$ misses both 4 and 5 in the jump from 3 to 6.

For the following values of $k,J,R$ the [written proof](Theorem.md) gives such a jump for **every integer maximum** $M\ge M_0$.

```math
k=11 \cdot 2^{4079},\qquad J=4083,\qquad R=10000Jk^2,\qquad M_0=2^{2^R}.
```

## Why the position of a missing pair matters

A pair that everybody omits might sit to the left of the entire list. The old argument allowed this at our large test case. Even an exact list starting at 36% of its maximum is possible there, by a [separate construction](../g40/Assigned.md).

| Position as a fraction of $M$ | Role at the larger test case |
|---:|---|
| 0.332 | [G39](../g39/Assigned.md) placed two compulsory omissions above this point. |
| 0.360 | An exact list can start here. |
| $1/e\approx0.367879$ | The logarithmic estimate for the mass of the whole remaining tail reaches one here. |
| $2.997/8.0001\approx0.374620$ | G41 places the first of two compulsory omissions **above** this point. |

Call the missing integers $z,z+1$. Even taking every denominator after them gives

```math
\sum_{j=z+2}^M\frac1j\le\int_{z+1}^M\frac{dt}{t}=\log\!\left(\frac M{z+1}\right)<1.
```

So a list summing to one needs an entry before the pair. It ends at $M$ and omits both sites, so it also has an entry after the pair. The jump across them is at least three. The hard part is proving that a pair **that far to the right** exists at every covered maximum.

## How much changes?

| Sufficient cutoff for every starting point | $\log\log\log M_0$ | First covered index in the test family |
|---|---:|---:|
| [G35](../g35/Theorem.md) and [G39](../g39/marks/Return.md) | 7,875.64 | 11,363 |
| [G41](Theorem.md) | 5,676.65 | 8,191 |

These are three successive natural logarithms of the cutoffs. The comparison is internal to this project. The cutoffs are far too large for decimal expansion.

For $N_a=42\cdot30^{2^{2^a}}$, the two sufficient conditions differ on exactly **3,172 integer indices**, from 8,191 to 11,362 inclusive. Every member can occur as the largest denominator of a unit sum. [The construction and comparison](family/README.md) use integer arithmetic. At $a=8200$ the stronger argument also [separates the two G40 bounds](compare/README.md) by more than $0.0065N_a$.

The smaller test case $a=434$ remains outside the result. [The obstruction](Decision.md#stopping-decision-at-the-other-scale) concerns the current eleven-group method. It gives no evidence for a counterexample. The finite lower exclusion is unchanged.

## Guide for checking the proof

1. [Start with the statement and the list argument](Theorem.md). Read the [three corrections](Review.md) with it. They concern the sieve expectation, the zero determinant exponent and the sizes in the Fourier argument.
2. [G39](../g39/README.md) supplies the arithmetic setup. G41 [splits the auxiliary divisor](assign/Moving.md), [counts the products at the reduced level](assign/Reduced.md) and [bounds the resulting terms](spectral/Costs.md). The two copies of a factor can be assigned differently. Both prime hits must still occur at one sample point.
3. Check [direct placement](assign/Packing.md), [reversed placement](reverse/Packing.md) and [the second integration](second/README.md). Both integrations use the same coefficient table and sequence of levels. The proof uses the common, conservatively rounded bound $3.397638794<3.398$.
4. [The finite arithmetic proofs](Additional.md) and [the Lean coverage guide](LEAN.md) identify what is machine checked. In particular [`uniform`](lean/G41Main.lean#L70-L83) needs the geometry and six inequalities as hypotheses. The analytic argument supplying them remains open to independent mathematical review.
5. The [counting corollary](many/Proof.md) gives more than $M^{0.999}$ disjoint missed pairs common to every exact sum at each covered maximum, under the same paper inputs. One jump can contain many of these pairs.

[Earlier results from G30 through G40](HISTORY.md) · [Unsuccessful approaches](Challenge.md) · [Analytic sources](../g39/Sources.md) · [Credits](../CREDITS.md)
