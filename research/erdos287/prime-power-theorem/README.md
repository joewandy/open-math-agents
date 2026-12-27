# A necessary condition involving prime powers

[Overview](../README.md) · [Lean statement](../lean/DirectChoice.lean#L58-L69) · [Verification](../reproduction/README.md)

One way to force a gap is to find neighbouring integers with prime factors large enough to rule out both denominators. The result here runs in the other direction. **If Erdős's conjecture holds, certain neighbouring integers with large prime powers must exist.** The sizes and locations in the two arguments differ.

## The alternative

Let $N\ge 3$ be an integer with $\log\log\log N\ge300$, using natural logarithms. Set

$$
I=[\lfloor97N/300\rfloor,N]\cap\mathbb{N},\qquad B=2\cdot 10^{35}\log N\log\log N\log\log\log N.
$$

[`Direct.either`](../lean/DirectChoice.lean#L58) proves at least one of the following.

1. There are at least $2^{\lfloor N/100\rfloor}$ different subsets $S$ of $I$ with $\sum_{s\in S}1/s=1$ that meet every adjacent pair in $I$.
2. There are $n,n+1\in I$ with $n=p^i c$ and $n+1=r^j d$, for distinct primes $p,r$, positive exponents $i,j$ and positive integers $c,d<B$, with $p^i,r^j>N/B$.

A set in the first case cannot skip two consecutive integers. Sorting it gives an exact counterexample whose maximum is $N-1$ or $N$. Each set yields a different list. Therefore a failure of the second condition at even one eligible scale would refute the conjecture.

**Both alternatives could hold at once.** The second condition is necessary for the conjecture. Its existence alone gives no proof of the desired gap. The number 300 marks the domain of this implication. The upper proof has a separate threshold.

## Proof guide

* [Sequence287](../lean/Sequence287.lean#L45) sorts a covering set and converts the rational sum to a real sum. [DirectMass](../lean/DirectMass.lean) connects this to the construction.
* [DirectPair](../lean/DirectPair.lean) identifies when two consecutive positions force large prime powers. [DirectLimit](../lean/DirectLimit.lean#L14-L50) makes the bounds explicit. Read `near_log` for the necessary condition and `absence` for the implication in case of failure.
* [DirectChoice](../lean/DirectChoice.lean) counts distinct exact sets. In the absence of the required pair the short constraints admit a choice that can be extended to many exact sums while retaining coverage.
* [Sequence287.refute](../lean/Sequence287.lean#L94) spells out the relation to the universal gap bound.

The statement in [Sequence287](../lean/Sequence287.lean) uses the text of the pinned Formal Conjectures definition. It does not import an assumed solution.
