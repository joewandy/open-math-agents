# The remaining interval

[Overview](../README.md) · [Statement in full](../lean/Inspect.lean#L17-L23) · [Proof](../lean/Conclusion.lean#L37-L55)

Suppose an increasing list of distinct integer denominators above one sums reciprocally to one and has every gap at most two. Its largest denominator $M$ must satisfy

$$
U<M<T.
$$

The lower endpoint comes from the [last finite interval](../lean/LocalBand.lean#L379). The upper endpoint is the threshold in the [upper theorem](../lean/PriorUpper.lean#L27409). Both are covered. This identifies what remains **in this proof**. Other work may exclude additional parts of the interval.

## Two possible targets

1. **Original question.** Show that every actual list with its maximum in the interval has a gap of at least three. [`original_iff`](../lean/Conclusion.lean#L37) proves equivalence to the full conjecture.
2. **Independent prime choices.** For each prime, allow a separate selection of multiples satisfying its divisibility test. Show that every such collection must miss an adjacent pair in the required sense. The [precise remaining statement](../lean/LocalTarget.lean) quantifies over both ends of each admissible interval.

An actual list supplies a legal selection at every prime, using its own multiples. [`middle_of_independent`](../lean/Assemble.lean#L85) proves that the second target suffices for the first. A successful direct proof may use the fact that all the multiples must come from one common list whose reciprocal sum is exactly one.

A failure of this independent test by itself would give no counterexample to Erdős. The [prime-power theorem](../prime-power-theorem/README.md) gives a separate sufficient condition for constructing actual counterexamples, at scales where that theorem applies.
